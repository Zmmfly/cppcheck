char *gets(char *buffer);

int read_line(void)
{
    char buffer[8];
    (void)gets(buffer);
    return buffer[0];
}
