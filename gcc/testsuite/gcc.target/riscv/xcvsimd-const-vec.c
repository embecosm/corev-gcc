/* { dg-do compile } */
/* { dg-options "-O3 -march=rv32imc_xcvsimd -mabi=ilp32" } */

/* A constant V4QI / V2HI vector lives in a GPR, so it should be built
   with lui/addi like any 32-bit integer, not loaded from the constant
   pool.  */

void
add_pat_b (unsigned char *restrict d, const unsigned char *restrict s, int n)
{
  for (int i = 0; i < n; i += 4)
    {
      d[i] = s[i] + 1;
      d[i + 1] = s[i + 1] + 2;
      d[i + 2] = s[i + 2] + 3;
      d[i + 3] = s[i + 3] + 4;
    }
}

void
add_pat_h (short *restrict d, const short *restrict s, int n)
{
  for (int i = 0; i < n; i += 2)
    {
      d[i] = s[i] + 100;
      d[i + 1] = s[i + 1] - 7;
    }
}

/* { dg-final { scan-assembler "cv\\.add\\.b\\s" } } */
/* { dg-final { scan-assembler "cv\\.add\\.h\\s" } } */
/* { dg-final { scan-assembler-not "\\.LC\\d" } } */
