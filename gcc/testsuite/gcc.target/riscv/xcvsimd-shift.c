/* { dg-do compile } */
/* { dg-options "-O3 -march=rv32imc_xcvsimd -mabi=ilp32" } */

void sra_b (signed char *restrict d, const signed char *restrict s, int n)
{ for (int i = 0; i < n; i++) d[i] = s[i] >> 3; }
void srl_b (unsigned char *restrict d, const unsigned char *restrict s, int n)
{ for (int i = 0; i < n; i++) d[i] = s[i] >> 5; }
void sll_b (unsigned char *restrict d, const unsigned char *restrict s, int n)
{ for (int i = 0; i < n; i++) d[i] = s[i] << 2; }

void sra_h (short *restrict d, const short *restrict s, int n)
{ for (int i = 0; i < n; i++) d[i] = s[i] >> 7; }
void srl_h (unsigned short *restrict d, const unsigned short *restrict s, int n)
{ for (int i = 0; i < n; i++) d[i] = s[i] >> 11; }
void sll_h (unsigned short *restrict d, const unsigned short *restrict s, int n)
{ for (int i = 0; i < n; i++) d[i] = s[i] << 9; }


/* { dg-final { scan-assembler "cv\\.sra\\.sci\\.b\\s+\\w+,\\w+,3" } } */
/* { dg-final { scan-assembler "cv\\.srl\\.sci\\.b\\s+\\w+,\\w+,5" } } */
/* { dg-final { scan-assembler "cv\\.sll\\.sci\\.b\\s+\\w+,\\w+,2" } } */
/* { dg-final { scan-assembler "cv\\.sra\\.sci\\.h\\s+\\w+,\\w+,7" } } */
/* { dg-final { scan-assembler "cv\\.srl\\.sci\\.h\\s+\\w+,\\w+,11" } } */
/* { dg-final { scan-assembler "cv\\.sll\\.sci\\.h\\s+\\w+,\\w+,9" } } */
