static int internal_object;
extern int internal_object;

static int internal_function(void);
extern int internal_function(void);

const static int misplaced_storage_class = 1;
int empty_parameter_list();
typedef int (*empty_function_pointer)();

int old_style_definition(argument)
int argument;
{
    return argument;
}

#undef bool
#define true 1

int valid_auto_declaration(void)
{
    auto int value = 0;
    return value;
}
