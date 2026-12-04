/* { dg-do compile } */
/* { dg-options "-O3 -march=rv32imc_xcvsimd -mabi=ilp32" } */

/* Average: a wrapping add followed by a shift right by one.  Signed
   halfword avg is the same operation as cv.add.div2, which
   xcvsimd-div2-fusion.c covers.  */

void
avg_b (signed char *restrict d, const signed char *restrict a, const signed char *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    { signed char s = a[i] + b[i]; d[i] = s >> 1; }
}

void
avgu_b (unsigned char *restrict d, const unsigned char *restrict a, const unsigned char *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    { unsigned char s = a[i] + b[i]; d[i] = s >> 1; }
}

void
avgu_h (unsigned short *restrict d, const unsigned short *restrict a, const unsigned short *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    { unsigned short s = a[i] + b[i]; d[i] = s >> 1; }
}

/* { dg-final { scan-assembler "cv\\.avg\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.avgu\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.avgu\\.h\\s" } } */
/* { dg-final { scan-assembler-not "cv\\.sra\\.sci|cv\\.srl\\.sci" } } */
