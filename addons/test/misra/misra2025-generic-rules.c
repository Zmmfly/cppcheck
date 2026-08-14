typedef int FunctionType(int value);

#define ONLY_DEFAULT(X) \
    _Generic((X), default: 0)
#define INVALID_ASSOCIATION(X) \
    _Generic((X), const int: 1, default: 0)
#define POINTER_DEFAULT(X) \
    _Generic((X), const int *: 1, default: 0)
#define ESSENTIAL_MISMATCH(X) \
    _Generic((X), int: 1, default: 0)
#define EVALUATED_TWICE(X) \
    _Generic((X), int: (X) + (X), default: (X))
#define DEFAULT_MIDDLE(X) \
    _Generic((X), int: 1, default: 2, long: 3)

int generic_rules(short value, int *pointer)
{
    int result = 0;

    result += ONLY_DEFAULT(value);
    result += INVALID_ASSOCIATION(value);
    result += POINTER_DEFAULT(pointer);
    result += ESSENTIAL_MISMATCH(value + value);
    result += EVALUATED_TWICE(value);
    result += DEFAULT_MIDDLE(value);
    result += _Generic((value = value + 1), short: 1, default: 2);
    return result;
}
