typedef unsigned long size_t;
void *realloc(void *pointer, size_t size);

int legacy_atomic = ATOMIC_VAR_INIT(0);

void *resize_to_zero(void *pointer)
{
    return realloc(pointer, 0);
}
