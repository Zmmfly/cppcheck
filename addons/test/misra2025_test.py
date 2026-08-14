import os
import re
import sys
from types import SimpleNamespace

import pytest

from .util import dump_create, dump_remove
from addons.misra2025 import (
    MISRA_C_2025_CATEGORY,
    MisraChecker,
    MisraSettings,
    getAddonRules,
    getCppcheckRules,
    get_args_parser,
)


class FakeToken(object):
    def __init__(self, s, tid, file='test.c', line=1, column=1, **kwargs):
        self.str = s
        self.Id = tid
        self.file = file
        self.linenr = line
        self.column = column
        self.next = None
        self.previous = None
        self.link = None
        self.isExpandedMacro = False
        self.macroName = None
        self.macroArgs = None
        self.isAssignmentOp = False
        self.isName = False
        self.astParent = None
        self.astOperand1 = None
        self.astOperand2 = None
        self.valueType = None
        self.variable = None
        self.function = None
        for key, value in kwargs.items():
            setattr(self, key, value)


class FakeAssociation(object):
    def __init__(self, isDefault=False, typeStart=None, typeEnd=None, valueType=None):
        self.isDefault = isDefault
        self.typeStart = typeStart
        self.typeEnd = typeEnd
        self.resultStart = None
        self.resultEnd = None
        self.valueType = valueType


class FakeSelection(object):
    def __init__(self, tid, controllingStart=None, controllingEnd=None, associations=None):
        self.Id = tid
        self.controllingStart = controllingStart
        self.controllingEnd = controllingEnd
        self.associations = associations if associations is not None else []


class FakeCfg(object):
    def __init__(self, tokenlist, genericSelections):
        self.tokenlist = tokenlist
        self.genericSelections = genericSelections


def link(tokens):
    for i in range(len(tokens) - 1):
        tokens[i].next = tokens[i + 1]
        tokens[i + 1].previous = tokens[i]
    return tokens


@pytest.fixture
def checker():
    parser = get_args_parser()
    args = parser.parse_args([])
    settings = MisraSettings(args)
    return MisraChecker(settings)


def test_category_fallback_maps_every_valid_2025_rule(checker):
    for rule in MISRA_C_2025_CATEGORY:
        assert MISRA_C_2025_CATEGORY[rule] in ('Mandatory', 'Required', 'Advisory', 'Disapplied')


def test_capability_table_covers_every_active_2025_rule():
    active = {rule for rule, category in MISRA_C_2025_CATEGORY.items()
              if category != 'Disapplied'}
    assert active <= set(getAddonRules()) | set(getCppcheckRules())
    assert '15.5' not in getAddonRules()


def test_rules_misra_severity(checker, capsys):
    token = FakeToken('_Generic', 'g0')
    checker.reportError(token, 23, 1)
    assert 'Advisory' in checker.violations
    assert 'misra-c2025-23.1' in checker.violations['Advisory']

    checker.reportError(token, 1, 2)
    assert 'Undefined' in checker.violations
    assert 'misra-c2025-1.2' in checker.violations['Undefined']


def test_misra_7_5_accepts_legacy_octal_literals(checker, capsys):
    tokens = link([
        FakeToken('INT8_C', 'm0', line=1), FakeToken('(', 'o0', line=1),
        FakeToken('077', 'n0', line=1), FakeToken(')', 'c0', line=1),
        FakeToken(';', 's0', line=1),
        FakeToken('INT8_C', 'm1', line=2), FakeToken('(', 'o1', line=2),
        FakeToken('0200', 'n1', line=2), FakeToken(')', 'c1', line=2),
        FakeToken(';', 's1', line=2),
    ])

    checker.misra_7_5(tokens)
    out = capsys.readouterr().err
    assert out.count('c2025-7.5') == 1
    assert '[test.c:2]' in out


def test_misra_11_10_accepts_atomic_pointer_to_void(checker, capsys):
    tokens = link([
        FakeToken('_Atomic', 'a0', line=1), FakeToken('void', 'v0', line=1),
        FakeToken('*', 'p0', line=1), FakeToken('bad', 'n0', line=1),
        FakeToken(';', 's0', line=1),
        FakeToken('_Atomic', 'a1', line=2), FakeToken('(', 'o1', line=2),
        FakeToken('void', 'v1', line=2), FakeToken('*', 'p1', line=2),
        FakeToken(')', 'c1', line=2), FakeToken('valid', 'n1', line=2),
        FakeToken(';', 's1', line=2),
    ])

    checker.misra_11_10(tokens)
    out = capsys.readouterr().err
    assert out.count('c2025-11.10') == 1
    assert '[test.c:1]' in out


def test_misra_23_1_reports_non_expanded_generic(checker, capsys):
    generic = FakeToken('_Generic', 'g0', line=1)
    fixed = FakeToken('_Generic', 'g1', line=2,
                      isExpandedMacro=True, macroName='FIXED')
    valid = FakeToken('_Generic', 'g2', line=3,
                      isExpandedMacro=True, macroName='ARITH')
    end = FakeToken('end', 'e2', line=3)
    argument = FakeToken('value', 'a2', line=3,
                         macroArgs='ARITH:X:0:1:5')
    link([argument, end])
    cfg = FakeCfg([generic, fixed, valid, argument, end], [
        FakeSelection('g0'),
        FakeSelection('g1'),
        FakeSelection('g2', controllingStart=argument, controllingEnd=end),
    ])
    checker.misra_23_1(cfg)
    out = capsys.readouterr().err
    assert 'c2025-23.1' in out
    assert out.count('c2025-23.1') == 2


def test_misra_23_2_reports_side_effect_in_controlling_expression(checker, capsys):
    end = FakeToken('end', 'e0')
    assignment = FakeToken('=', 'a0', isAssignmentOp=True)
    tokens = link([FakeToken('x', 'x0', isName=True), assignment, FakeToken('1', 'n0'), end])
    cfg = FakeCfg(tokens, [FakeSelection('g0', controllingStart=tokens[0], controllingEnd=end)])
    checker.misra_23_2(cfg)
    out = capsys.readouterr().err
    assert 'c2025-23.2' in out


def test_misra_23_2_checks_fixed_expression_macro(checker, capsys):
    generic = FakeToken('_Generic', 'g0', isExpandedMacro=True, macroName='ARITH')
    end = FakeToken('end', 'e0')
    assignment = FakeToken('=', 'a0', isAssignmentOp=True)
    tokens = link([generic, FakeToken('x', 'x0', isName=True), assignment, FakeToken('1', 'n0'), end])
    cfg = FakeCfg(tokens, [FakeSelection('g0', controllingStart=tokens[1], controllingEnd=end)])
    checker.misra_23_2(cfg)
    out = capsys.readouterr().err
    assert 'c2025-23.2' in out


def test_misra_23_2_skips_controlling_macro_argument(checker, capsys):
    generic = FakeToken('_Generic', 'g0', isExpandedMacro=True, macroName='ARITH')
    end = FakeToken('end', 'e0')
    assignment = FakeToken('=', 'a0', isAssignmentOp=True,
                           macroArgs='ARITH:X:0:1:5')
    tokens = link([generic, FakeToken('x', 'x0', isName=True,
                                     macroArgs='ARITH:X:0:1:5'),
                   assignment, FakeToken('1', 'n0',
                                         macroArgs='ARITH:X:0:1:5'), end])
    cfg = FakeCfg(tokens, [FakeSelection('g0', controllingStart=tokens[1],
                                         controllingEnd=end)])
    checker.misra_23_2(cfg)
    assert 'c2025-23.2' not in capsys.readouterr().err


def test_misra_23_3_reports_all_default_associations(checker, capsys):
    generic = FakeToken('_Generic', 'g0')
    assoc = FakeAssociation(isDefault=True, typeStart=generic)
    cfg = FakeCfg([generic], [FakeSelection('g0', associations=[assoc, FakeAssociation(isDefault=True)])])
    checker.misra_23_3(cfg)
    out = capsys.readouterr().err
    assert 'c2025-23.3' in out


def test_misra_23_3_does_not_report_mixed_associations(checker, capsys):
    generic = FakeToken('_Generic', 'g0')
    cfg = FakeCfg([generic], [FakeSelection('g0', associations=[FakeAssociation(isDefault=True), FakeAssociation(isDefault=False)])])
    checker.misra_23_3(cfg)
    out = capsys.readouterr().err
    assert 'c2025-23.3' not in out


def test_misra_23_8_reports_default_in_middle(checker, capsys):
    default_type = FakeToken('default', 't0')
    associations = [
        FakeAssociation(isDefault=False),
        FakeAssociation(isDefault=True, typeStart=default_type),
        FakeAssociation(isDefault=False),
    ]
    cfg = FakeCfg([], [FakeSelection('g0', associations=associations)])
    checker.misra_23_8(cfg)
    out = capsys.readouterr().err
    assert 'c2025-23.8' in out


def test_misra_23_8_does_not_report_default_at_edges(checker, capsys):
    cfg = FakeCfg([], [FakeSelection('g0', associations=[
        FakeAssociation(isDefault=True, typeStart=FakeToken('default', 't0')),
        FakeAssociation(isDefault=False),
    ])])
    checker.misra_23_8(cfg)
    out = capsys.readouterr().err
    assert 'c2025-23.8' not in out


def test_misra_23_4_heuristic_const(checker, capsys):
    const_tok = FakeToken('const', 't1')
    type_start = FakeToken('int', 't0')
    type_end = FakeToken('end', 'te')
    link([type_start, const_tok, type_end])
    assoc = FakeAssociation(isDefault=False, typeStart=type_start, typeEnd=type_end)
    cfg = FakeCfg([], [FakeSelection('g0', associations=[assoc])])
    checker.misra_23_4(cfg)
    out = capsys.readouterr().err
    assert 'c2025-23.4' in out


def test_misra_23_4_only_rejects_top_level_atomic(checker, capsys):
    pointer_to_atomic = FakeToken('int', 't0', line=1)
    atomic_pointer = FakeToken('int', 't1', line=2)
    cfg = FakeCfg([], [FakeSelection('g0', associations=[
        FakeAssociation(
            typeStart=pointer_to_atomic,
            valueType=SimpleNamespace(pointer=1, constness=0,
                                      volatileness=0, atomicness=1)),
        FakeAssociation(
            typeStart=atomic_pointer,
            valueType=SimpleNamespace(pointer=1, constness=0,
                                      volatileness=0, atomicness=2)),
    ])])

    checker.misra_23_4(cfg)
    out = capsys.readouterr().err
    assert out.count('c2025-23.4') == 1
    assert '[test.c:2]' in out


def test_misra_23_4_accepts_pointers_to_array_and_function(checker, capsys):
    array_tokens = link([
        FakeToken('int', 'a0'), FakeToken('(', 'a1'),
        FakeToken('*', 'a2'), FakeToken(')', 'a3'),
        FakeToken('[', 'a4'), FakeToken('4', 'a5'),
        FakeToken(']', 'a6'), FakeToken('end', 'ae'),
    ])
    array_tokens[1].link = array_tokens[3]
    array_tokens[3].link = array_tokens[1]
    function_tokens = link([
        FakeToken('int', 'f0'), FakeToken('(', 'f1'),
        FakeToken('*', 'f2'), FakeToken(')', 'f3'),
        FakeToken('(', 'f4'), FakeToken('int', 'f5'),
        FakeToken(')', 'f6'), FakeToken('end', 'fe'),
    ])
    function_tokens[1].link = function_tokens[3]
    function_tokens[3].link = function_tokens[1]
    value_type = SimpleNamespace(pointer=1, constness=0,
                                 volatileness=0, atomicness=0)
    cfg = FakeCfg([], [FakeSelection('g0', associations=[
        FakeAssociation(typeStart=array_tokens[0], typeEnd=array_tokens[-1],
                        valueType=value_type),
        FakeAssociation(typeStart=function_tokens[0],
                        typeEnd=function_tokens[-1], valueType=value_type),
    ])])

    checker.misra_23_4(cfg)
    assert 'c2025-23.4' not in capsys.readouterr().err


def _repo_root():
    return os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))


def test_integration_generic_selections_skips_without_engine_dump():
    import cppcheckdata

    source = os.path.join('addons', 'test', 'misra', 'misra2025-test.c')
    old_cwd = os.getcwd()
    os.chdir(_repo_root())
    try:
        dump_create(source, '--std=c11')
        try:
            data = cppcheckdata.parsedump(source + '.dump')
            cfg = next(data.iterconfigurations())
            if not getattr(cfg, 'genericSelections', []):
                pytest.skip('genericSelections dump not available in this engine build')
        finally:
            dump_remove(source)
    finally:
        os.chdir(old_cwd)


def test_integration_emits_c2025_23_ids(checker, capsys):
    import cppcheckdata

    source = os.path.join('addons', 'test', 'misra', 'misra2025-test.c')
    old_cwd = os.getcwd()
    os.chdir(_repo_root())
    try:
        dump_create(source, '--std=c11')
        try:
            data = cppcheckdata.parsedump(source + '.dump')
            cfg = next(data.iterconfigurations())
            if not getattr(cfg, 'genericSelections', []):
                pytest.skip('genericSelections dump not available in this engine build')

            checker.parseDump(source + '.dump')
            captured = capsys.readouterr().err
            assert 'c2025-23.1' in captured
            assert 'c2025-23.2' in captured
        finally:
            dump_remove(source)
    finally:
        os.chdir(old_cwd)


def test_integration_emits_every_generic_selection_rule(checker, capsys):
    source = os.path.join('addons', 'test', 'misra',
                          'misra2025-generic-rules.c')
    old_cwd = os.getcwd()
    os.chdir(_repo_root())
    try:
        dump_create(source, '--std=c11')
        try:
            checker.parseDump(source + '.dump')
            actual = set(re.findall(r'c2025-23\.([1-8])',
                                    capsys.readouterr().err))
            assert actual == set('12345678')
        finally:
            dump_remove(source)
    finally:
        os.chdir(old_cwd)


def test_integration_emits_all_new_2025_rule_ids(checker, capsys):
    source = os.path.join('addons', 'test', 'misra',
                          'misra2025-new-rules.c')
    expected = {
        '3.2', '5.10', '6.3', '7.5', '7.6',
        '8.15', '8.16', '8.17', '8.18', '8.19', '9.6', '9.7',
        '11.11', '12.5', '12.6',
        '17.9', '17.10', '17.11', '17.13',
        '17.12', '18.9', '18.10', '19.3', '20.15',
        '21.22', '21.23', '21.24', '21.25', '21.26',
        '22.11', '22.12', '22.13', '22.14', '22.15',
        '22.16', '22.17', '22.18', '22.19', '22.20',
    }
    old_cwd = os.getcwd()
    os.chdir(_repo_root())
    try:
        dump_create(source, '--std=c11')
        try:
            checker.parseDump(source + '.dump')
            captured = capsys.readouterr().err
            actual = set(re.findall(r'c2025-([0-9]+\.[0-9]+)', captured))
            assert expected <= actual

            def source_line(filename, text):
                with open(filename, encoding='utf-8') as source_file:
                    return next(index for index, line in enumerate(source_file, 1)
                                if text in line)

            def reported_lines(rule):
                return {
                    int(line) for line in re.findall(
                        r'\[.*?:(\d+)\].*\[misra-c2025-' +
                        re.escape(rule) + r'\]', captured)
                }

            header = os.path.join('addons', 'test', 'misra',
                                  'misra2025-new-rules.h')
            assert source_line(header, 'initialized_definition_in_header') \
                not in reported_lines('8.18')
            assert source_line(source, 'unrelated_late_mutex, mtx_plain') \
                not in reported_lines('22.14')
            assert source_line(source, 'timed_reconfigured_mutex, 0') \
                not in reported_lines('21.26')
            nested_recursive_line = source_line(
                source, '    mtx_lock(&recursive_reconfigured_mutex);') + 1
            assert nested_recursive_line not in reported_lines('22.18')
            assert source_line(source, 'atomic_init(&initialized_atomic, 0)') \
                not in reported_lines('9.7')
            assert source_line(source, 'atomic_record.member = _reserved_local') \
                in reported_lines('12.6')
            assert source_line(source, 'atomic_record_pointer->member = count') \
                in reported_lines('12.6')
            assert source_line(source, 'atomic_pointer_to_record->member = count') \
                not in reported_lines('12.6')
            assert source_line(source, '#define _BAD_MACRO') \
                in reported_lines('5.10')
            assert source_line(source, 'int _reserved_local = count') \
                in reported_lines('5.10')
            assert source_line(source, '_reserved_enumerator = 0') \
                in reported_lines('5.10')
            assert source_line(source, '_reserved_label:') \
                in reported_lines('5.10')
            assert source_line(source, 'defining_extern_object = 1') \
                not in reported_lines('8.19')
            assert source_line(source, 'enum_zero_alignment') \
                in reported_lines('8.16')
            assert source_line(source, '(void)pointer_to_atomic') \
                not in reported_lines('9.7')
        finally:
            dump_remove(source)
    finally:
        os.chdir(old_cwd)


def test_rule_1_5_matches_appendix_f_static_cases(checker, capsys):
    source = os.path.join('addons', 'test', 'misra',
                          'misra2025-rule-1.5.c')
    old_cwd = os.getcwd()
    os.chdir(_repo_root())
    try:
        dump_create(source, '--std=c11')
        try:
            checker.parseDump(source + '.dump')
            captured = capsys.readouterr().err
            lines = {
                int(line) for line in re.findall(
                    r'\[.*?:(\d+)\].*\[misra-c2025-1\.5\]', captured)
            }
            assert lines == {2, 5, 7, 8, 9, 11, 17, 18}
            assert 22 not in lines
        finally:
            dump_remove(source)
    finally:
        os.chdir(old_cwd)


@pytest.mark.parametrize(('filename', 'standard', 'expected_lines'), [
    ('misra2025-rule-1.5-c99.c', 'c99', {6}),
    ('misra2025-rule-1.5-c18.c', 'c18', {4, 8}),
])
def test_rule_1_5_matches_edition_specific_appendix_f_cases(
        checker, capsys, filename, standard, expected_lines):
    source = os.path.join('addons', 'test', 'misra', filename)
    old_cwd = os.getcwd()
    os.chdir(_repo_root())
    try:
        dump_create(source, '--std=' + standard)
        try:
            checker.parseDump(source + '.dump')
            captured = capsys.readouterr().err
            lines = {
                int(line) for line in re.findall(
                    r'\[.*?:(\d+)\].*\[misra-c2025-1\.5\]', captured)
            }
            assert lines == expected_lines
        finally:
            dump_remove(source)
    finally:
        os.chdir(old_cwd)
