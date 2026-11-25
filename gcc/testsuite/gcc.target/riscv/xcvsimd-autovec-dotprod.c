/* { dg-do compile } */
/* { dg-options "-march=rv32imc_xcvsimd -mabi=ilp32 -O3" } */

int sdot_b(signed char *a, signed char *b, int n) {
    int sum = 0;
    for (int i = 0; i < n; i++)
        sum += a[i] * b[i];
    return sum;
}

unsigned int udot_b(unsigned char *a, unsigned char *b, int n) {
unsigned int sum = 0;
    for (int i = 0; i < n; i++)
        sum += a[i] * b[i];
    return sum;
}

int sdot_h(short *a, short *b, int n) {
    int sum = 0;
    for (int i = 0; i < n; i++)
        sum += a[i] * b[i];
    return sum;
}

unsigned int udot_h(unsigned short *a, unsigned short *b, int n) {
    unsigned int sum = 0;
    for (int i = 0; i < n; i++)
        sum += a[i] * b[i];
    return sum;
}

int dotusp_b(unsigned char *a, signed char *b, int n) {
    int sum = 0;
    for (int i = 0; i < n; i++)
        sum += a[i] * b[i];
    return sum;
}

int dotusp_h(unsigned short *a, signed short *b, int n) {
    int sum = 0;
    for (int i = 0; i < n; i++)
        sum += a[i] * b[i];
    return sum;
}

/* { dg-final { scan-assembler "cv\\.sdotsp\\.b" } } */
/* { dg-final { scan-assembler "cv\\.sdotup\\.b" } } */
/* { dg-final { scan-assembler "cv\\.sdotsp\\.h" } } */
/* { dg-final { scan-assembler "cv\\.sdotup\\.h" } } */
/* { dg-final { scan-assembler "cv\\.sdotusp\\.b" } } */
/* { dg-final { scan-assembler "cv\\.sdotusp\\.h" } } */
