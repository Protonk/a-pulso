#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <stdio.h>

// The Python entry supplies a monic polynomial over a prime field.
int main(void) {
    long p, n, a;
    if (scanf("%ld%ld", &p, &n) != 2 || n < 1 || p < 2) return 1;
    nmod_poly_t f, product;
    nmod_poly_init(f, p);
    for (long i = 0; i <= n; i++) {
        if (scanf("%ld", &a) != 1 || a < 0 || a >= p) return 1;
        nmod_poly_set_coeff_ui(f, i, a);
    }
    if (a != 1) return 1;
    if (!nmod_poly_is_squarefree(f)) {
        puts("repeated");
        return 0;
    }

    slong *degrees = flint_malloc(n * sizeof(slong));
    nmod_poly_factor_t blocks;
    nmod_poly_factor_init(blocks);
    if (n < 512) {
        nmod_poly_factor_distinct_deg(blocks, f, &degrees);
    } else {
        flint_set_num_threads(4);
        nmod_poly_factor_distinct_deg_threaded(blocks, f, &degrees);
    }

    // A degree-D block of irreducibles of degree d gives D/d cycles.
    nmod_poly_init(product, p);
    nmod_poly_one(product);
    for (long i = 0; i < blocks->num; i++) {
        long D = nmod_poly_degree(blocks->p+i), d = degrees[i];
        if (d <= 0 || D <= 0 || D % d) return 2;
        nmod_poly_mul(product, product, blocks->p+i);
        for (long j = 0; j < D/d; j++) printf("%ld ", d);
    }
    puts("");
    return nmod_poly_equal(product, f) ? 0 : 2;
}
