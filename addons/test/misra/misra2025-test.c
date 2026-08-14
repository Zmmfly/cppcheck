#define arith(X) _Generic((X), int: f_int, default: f_def)(X)

int f_int(int x) { return x; }
int f_def(int x) { return x; }

int g(int x) {
    int y = _Generic(x, int: 1, float: 2);
    return arith(y);
}

int h(int x) {
    return _Generic((x = x + 1), int: 1, default: 2);
}
