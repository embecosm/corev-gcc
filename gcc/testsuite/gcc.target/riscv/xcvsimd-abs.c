/* { dg-do compile } */
/* { dg-options "-O3 -march=rv32imc_xcvsimd -mabi=ilp32" } */

/* Absolute value.  */

void
abs_b (signed char *restrict d, const signed char *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    { signed char x = a[i]; d[i] = x < 0 ? -x : x; }
}

void
abs_h (short *restrict d, const short *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    { short x = a[i]; d[i] = x < 0 ? -x : x; }
}

/* { dg-final { scan-assembler "cv\\.abs\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.abs\\.h\\s" } } */
