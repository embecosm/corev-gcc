/* { dg-do compile } */
/* { dg-options "-O3 -march=rv32imc_xcvsimd -mabi=ilp32" } */

/* Bitwise and/or/xor: vector-vector, .sc and .sci forms.  */

typedef signed char v4qi __attribute__ ((vector_size (4)));
typedef short v2hi __attribute__ ((vector_size (4)));
typedef unsigned char v4uqi __attribute__ ((vector_size (4)));
typedef unsigned short v2uhi __attribute__ ((vector_size (4)));

void
and_b (unsigned char *restrict d, const unsigned char *restrict a, const unsigned char *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] & b[i];
}

v4uqi
and_sc_b (v4uqi a, unsigned char k)
{
  return a & k;
}

void
and_sci_b (unsigned char *restrict d, const unsigned char *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] & 15;
}

void
or_b (unsigned char *restrict d, const unsigned char *restrict a, const unsigned char *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] | b[i];
}

v4uqi
or_sc_b (v4uqi a, unsigned char k)
{
  return a | k;
}

void
or_sci_b (unsigned char *restrict d, const unsigned char *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] | 3;
}

void
xor_b (unsigned char *restrict d, const unsigned char *restrict a, const unsigned char *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] ^ b[i];
}

v4uqi
xor_sc_b (v4uqi a, unsigned char k)
{
  return a ^ k;
}

void
xor_sci_b (unsigned char *restrict d, const unsigned char *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] ^ 7;
}

void
and_h (unsigned short *restrict d, const unsigned short *restrict a, const unsigned short *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] & b[i];
}

v2uhi
and_sc_h (v2uhi a, unsigned short k)
{
  return a & k;
}

void
and_sci_h (unsigned short *restrict d, const unsigned short *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] & 15;
}

void
or_h (unsigned short *restrict d, const unsigned short *restrict a, const unsigned short *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] | b[i];
}

v2uhi
or_sc_h (v2uhi a, unsigned short k)
{
  return a | k;
}

void
or_sci_h (unsigned short *restrict d, const unsigned short *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] | 3;
}

void
xor_h (unsigned short *restrict d, const unsigned short *restrict a, const unsigned short *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] ^ b[i];
}

v2uhi
xor_sc_h (v2uhi a, unsigned short k)
{
  return a ^ k;
}

void
xor_sci_h (unsigned short *restrict d, const unsigned short *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] ^ 7;
}

/* { dg-final { scan-assembler "cv\\.and\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.and\\.sc\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.and\\.sci\\.b\\s+\\w+,\\w+,15" } } */
/* { dg-final { scan-assembler "cv\\.or\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.or\\.sc\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.or\\.sci\\.b\\s+\\w+,\\w+,3" } } */
/* { dg-final { scan-assembler "cv\\.xor\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.xor\\.sc\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.xor\\.sci\\.b\\s+\\w+,\\w+,7" } } */
/* { dg-final { scan-assembler "cv\\.and\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.and\\.sc\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.and\\.sci\\.h\\s+\\w+,\\w+,15" } } */
/* { dg-final { scan-assembler "cv\\.or\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.or\\.sc\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.or\\.sci\\.h\\s+\\w+,\\w+,3" } } */
/* { dg-final { scan-assembler "cv\\.xor\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.xor\\.sc\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.xor\\.sci\\.h\\s+\\w+,\\w+,7" } } */
