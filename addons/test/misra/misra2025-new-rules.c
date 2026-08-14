#define _BAD_MACRO 1

#include "misra2025-new-rules.h"

// A continued line comment \
continues here

typedef int thrd_t;
typedef struct Mutex { int state; } mtx_t;
typedef struct Condition { int state; } cnd_t;
typedef unsigned int tss_t;

int thrd_create(thrd_t *thread, int (*entry)(void *), void *argument);
int thrd_join(thrd_t thread, int *result);
int thrd_detach(thrd_t thread);
int mtx_init(mtx_t *mutex, int type);
void mtx_destroy(mtx_t *mutex);
int mtx_lock(mtx_t *mutex);
int mtx_timedlock(mtx_t *mutex, const void *time_point);
int mtx_unlock(mtx_t *mutex);
int cnd_init(cnd_t *condition);
void cnd_destroy(cnd_t *condition);
int cnd_wait(cnd_t *condition, mtx_t *mutex);
int tss_create(tss_t *key, void (*destructor)(void *));
void tss_delete(tss_t key);
void *tss_get(tss_t key);
void abort(void);
double sqrt(double value);
double pow(double left, double right);
int rand(void);
void record_seed(unsigned int seed);
void atomic_init(_Atomic int *object, int value);
void atomic_store_explicit(_Atomic int *object, int value, int order);
int atomic_compare_exchange_strong_explicit(
    _Atomic int *object, int *expected, int desired,
    int success_order, int failure_order);

#define srand(seed) record_seed(seed)

enum {
    mtx_plain = 1,
    mtx_recursive = 2,
    mtx_timed = 4,
    memory_order_relaxed = 8,
    memory_order_seq_cst = 16
};

enum ReservedEnum {
    _reserved_enumerator = 0,
    ZERO_ALIGNMENT = 0
};

mtx_t plain_mutex;
mtx_t other_mutex;
mtx_t late_mutex;
mtx_t unrelated_late_mutex;
mtx_t timed_reconfigured_mutex;
mtx_t recursive_reconfigured_mutex;
cnd_t condition;
tss_t key;
tss_t uncreated_key;
thrd_t first_thread;
thrd_t second_thread;
extern _Alignas(16) int aligned_object;
extern int aligned_object;
_Alignas(0) int zero_alignment;
_Alignas(ZERO_ALIGNMENT) int enum_zero_alignment;
_Alignas(8) _Alignas(16) int multiple_alignments;

typedef int FunctionType(void);
typedef const FunctionType QualifiedFunctionType;

union Number {
    int integer;
    float real;
};

struct ArrayBox {
    int values[4];
};

typedef struct AtomicRecord {
    int member;
} AtomicRecord;

union BitFieldUnion {
    unsigned int flag : 1;
};

struct ChainedInitializer {
    struct {
        int value;
    } nested;
    int tail;
};

struct ArrayBox make_box(void);

int ordinary_function(void)
{
    return 0;
}

_Atomic AtomicRecord atomic_record;
_Atomic AtomicRecord *atomic_record_pointer;
_Atomic(AtomicRecord *) atomic_pointer_to_record;
int (*function_pointer)(void) = ordinary_function;
int _reserved_object;
extern int defining_extern_object = 1;
struct ChainedInitializer chained_initializer = {
    .nested.value = 1, 2
};

void array_parameter_rules(int values[4])
{
    int count = sizeof(values) / sizeof(values[0]);
    int _reserved_local = count;

    atomic_record.member = _reserved_local;
    atomic_record_pointer->member = count;
    atomic_pointer_to_record->member = count;
    if (&count) {
        count += INT8_C(0200);
    }
_reserved_label:
    (void)count;
}

void pointer_to_atomic_parameter(_Atomic int *pointer_to_atomic)
{
    (void)pointer_to_atomic;
}

_Noreturn void returns_to_caller(void)
{
    return;
}

_Noreturn int returns_a_value_type(void)
{
    abort();
}

void should_be_noreturn(void)
{
    abort();
}

int first_entry(void *argument)
{
    (void)argument;
    mtx_lock(&plain_mutex);
    mtx_lock(&plain_mutex);
    cnd_wait(&condition, &plain_mutex);
    (void)tss_get(key);
    mtx_unlock(&plain_mutex);
    mtx_unlock(&plain_mutex);
    return 0;
}

int second_entry(void *argument)
{
    (void)argument;
    mtx_lock(&other_mutex);
    mtx_unlock(&late_mutex);
    cnd_wait(&condition, &late_mutex);
    (void)tss_get(uncreated_key);
    mtx_destroy(&other_mutex);
    tss_delete(key);
    return 0;
}

void object_rules(int size)
{
    _Atomic int atomic_value;
    int value = atomic_value;
    int expected = 0;
    int *temporary = make_box().values;
    int (*variable_array_pointer)[size];
    union Number number;
    char character = 'a';
    float f = 1.0F;
    double d = 2.0;

    number.integer = 1;
    value += (int)number.real;
    d += sqrt(character);
    d += pow(f, d);
    value += rand();
    srand(1U);
    atomic_store_explicit(&atomic_value, 1, memory_order_relaxed);
    (void)atomic_compare_exchange_strong_explicit(
        &atomic_value, &expected, 1,
        memory_order_relaxed, memory_order_seq_cst);

    (void)temporary;
    (void)variable_array_pointer;
    (void)value;
    (void)d;
}

void valid_mutex_reinitializations(void)
{
    mtx_init(&timed_reconfigured_mutex, mtx_plain);
    mtx_destroy(&timed_reconfigured_mutex);
    mtx_init(&timed_reconfigured_mutex, mtx_timed);
    mtx_timedlock(&timed_reconfigured_mutex, 0);
    mtx_unlock(&timed_reconfigured_mutex);

    mtx_init(&recursive_reconfigured_mutex, mtx_plain);
    mtx_destroy(&recursive_reconfigured_mutex);
    mtx_init(&recursive_reconfigured_mutex, mtx_timed | mtx_recursive);
    mtx_lock(&recursive_reconfigured_mutex);
    mtx_lock(&recursive_reconfigured_mutex);
    mtx_unlock(&recursive_reconfigured_mutex);
    mtx_unlock(&recursive_reconfigured_mutex);
}

int main(void)
{
    mtx_t automatic_mutex;

    mtx_init(&plain_mutex, mtx_plain);
    mtx_init(&other_mutex, mtx_plain);
    cnd_init(&condition);
    tss_create(&key, 0);
    thrd_create(&first_thread, first_entry, 0);
    thrd_create(&second_thread, second_entry, 0);
    mtx_init(&unrelated_late_mutex, mtx_plain);
    mtx_init(&late_mutex, mtx_plain);
    mtx_timedlock(&plain_mutex, 0);
    first_thread = second_thread;
    thrd_join(first_thread, 0);
    thrd_detach(first_thread);

    (void)automatic_mutex;
    return 0;
}

void valid_atomic_initialization(void)
{
    _Atomic int initialized_atomic;
    int value;

    atomic_init(&initialized_atomic, 0);
    value = initialized_atomic;
    (void)value;
}
