/* { dg-do compile } */
/* { dg-options "-O3 -march=rv32imc_xcvsimd -mabi=ilp32" } */

/* Signed and unsigned min/max: vector-vector and .sci forms.  The *_sc_*
   loops check that a scalar operand is broadcast once outside the loop and
   the loop body uses the vector-vector form.  */

void
min_b (signed char *restrict d, const signed char *restrict a, const signed char *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < b[i] ? a[i] : b[i];
}

void
min_sc_b (signed char *restrict d, const signed char *restrict a, int n, signed char k)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < k ? a[i] : k;
}

void
min_sci_b (signed char *restrict d, const signed char *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < 10 ? a[i] : 10;
}

void
minu_b (unsigned char *restrict d, const unsigned char *restrict a, const unsigned char *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < b[i] ? a[i] : b[i];
}

void
minu_sc_b (unsigned char *restrict d, const unsigned char *restrict a, int n, unsigned char k)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < k ? a[i] : k;
}

void
minu_sci_b (unsigned char *restrict d, const unsigned char *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < 10 ? a[i] : 10;
}

void
max_b (signed char *restrict d, const signed char *restrict a, const signed char *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > b[i] ? a[i] : b[i];
}

void
max_sc_b (signed char *restrict d, const signed char *restrict a, int n, signed char k)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > k ? a[i] : k;
}

void
max_sci_b (signed char *restrict d, const signed char *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > 10 ? a[i] : 10;
}

void
maxu_b (unsigned char *restrict d, const unsigned char *restrict a, const unsigned char *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > b[i] ? a[i] : b[i];
}

void
maxu_sc_b (unsigned char *restrict d, const unsigned char *restrict a, int n, unsigned char k)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > k ? a[i] : k;
}

void
maxu_sci_b (unsigned char *restrict d, const unsigned char *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > 10 ? a[i] : 10;
}

void
min_h (short *restrict d, const short *restrict a, const short *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < b[i] ? a[i] : b[i];
}

void
min_sc_h (short *restrict d, const short *restrict a, int n, short k)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < k ? a[i] : k;
}

void
min_sci_h (short *restrict d, const short *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < 10 ? a[i] : 10;
}

void
minu_h (unsigned short *restrict d, const unsigned short *restrict a, const unsigned short *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < b[i] ? a[i] : b[i];
}

void
minu_sc_h (unsigned short *restrict d, const unsigned short *restrict a, int n, unsigned short k)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < k ? a[i] : k;
}

void
minu_sci_h (unsigned short *restrict d, const unsigned short *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] < 10 ? a[i] : 10;
}

void
max_h (short *restrict d, const short *restrict a, const short *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > b[i] ? a[i] : b[i];
}

void
max_sc_h (short *restrict d, const short *restrict a, int n, short k)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > k ? a[i] : k;
}

void
max_sci_h (short *restrict d, const short *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > 10 ? a[i] : 10;
}

void
maxu_h (unsigned short *restrict d, const unsigned short *restrict a, const unsigned short *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > b[i] ? a[i] : b[i];
}

void
maxu_sc_h (unsigned short *restrict d, const unsigned short *restrict a, int n, unsigned short k)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > k ? a[i] : k;
}

void
maxu_sci_h (unsigned short *restrict d, const unsigned short *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] > 10 ? a[i] : 10;
}

/* { dg-final { scan-assembler "cv\\.min\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.min\\.sci\\.b\\s+\\w+,\\w+,10" } } */
/* { dg-final { scan-assembler "cv\\.minu\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.minu\\.sci\\.b\\s+\\w+,\\w+,10" } } */
/* { dg-final { scan-assembler "cv\\.max\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.max\\.sci\\.b\\s+\\w+,\\w+,10" } } */
/* { dg-final { scan-assembler "cv\\.maxu\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.maxu\\.sci\\.b\\s+\\w+,\\w+,10" } } */
/* { dg-final { scan-assembler "cv\\.min\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.min\\.sci\\.h\\s+\\w+,\\w+,10" } } */
/* { dg-final { scan-assembler "cv\\.minu\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.minu\\.sci\\.h\\s+\\w+,\\w+,10" } } */
/* { dg-final { scan-assembler "cv\\.max\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.max\\.sci\\.h\\s+\\w+,\\w+,10" } } */
/* { dg-final { scan-assembler "cv\\.maxu\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.maxu\\.sci\\.h\\s+\\w+,\\w+,10" } } */
