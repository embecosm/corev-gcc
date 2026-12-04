/* { dg-do compile } */
/* { dg-options "-O3 -march=rv32imc_xcvsimd -mabi=ilp32" } */

/* Add and subtract: vector-vector, scalar register (.sc) and
   immediate (.sci) forms.  */

typedef signed char v4qi __attribute__ ((vector_size (4)));
typedef short v2hi __attribute__ ((vector_size (4)));
typedef unsigned char v4uqi __attribute__ ((vector_size (4)));
typedef unsigned short v2uhi __attribute__ ((vector_size (4)));

v4qi
add_sc_b (v4qi a, signed char k)
{
  return a + k;
}

v4qi
sub_sc_b (v4qi a, signed char k)
{
  return a - k;
}

void
add_sci_b (signed char *restrict d, const signed char *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] + 5;
}

void
sub_b (signed char *restrict d, const signed char *restrict a, const signed char *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] - b[i];
}

void
sub_sci_b (signed char *restrict d, const signed char *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] - 7;
}

v2hi
add_sc_h (v2hi a, short k)
{
  return a + k;
}

v2hi
sub_sc_h (v2hi a, short k)
{
  return a - k;
}

void
add_sci_h (short *restrict d, const short *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] + 5;
}

void
sub_h (short *restrict d, const short *restrict a, const short *restrict b, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] - b[i];
}

void
sub_sci_h (short *restrict d, const short *restrict a, int n)
{
  for (int i = 0; i < n; i++)
    d[i] = a[i] - 7;
}

/* { dg-final { scan-assembler "cv\\.add\\.sc\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.sub\\.sc\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.add\\.sci\\.b\\s+\\w+,\\w+,5" } } */
/* { dg-final { scan-assembler "cv\\.sub\\.b\\s" } } */
/* a - 7 is canonicalised to a + -7.  */
/* { dg-final { scan-assembler "cv\\.add\\.sci\\.b\\s+\\w+,\\w+,-7" } } */
/* { dg-final { scan-assembler "cv\\.add\\.sc\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.sub\\.sc\\.h\\s" } } */
/* { dg-final { scan-assembler "cv\\.add\\.sci\\.h\\s+\\w+,\\w+,5" } } */
/* { dg-final { scan-assembler "cv\\.sub\\.h\\s" } } */
/* a - 7 is canonicalised to a + -7.  */
/* { dg-final { scan-assembler "cv\\.add\\.sci\\.h\\s+\\w+,\\w+,-7" } } */
