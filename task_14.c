#include <limits.h>
#include <math.h>
#include <stdio.h>

/*
 * Коды возврата функций:
 * 0 - успех
 * 1 - передан нулевой указатель
 * 2 - недопустимые аргументы
 * 3 - обратного элемента не существует
 */

int gcd(long long a, long long b, long long *result) {
    /* НОД алгоритмом Евклида */
    long long t;

    if (result == NULL) {
        return 1;
    }
    /* НОД(0, 0) не определён; LLONG_MIN нельзя взять по модулю без переполнения */
    if ((a == 0 && b == 0) || a == LLONG_MIN || b == LLONG_MIN) {
        return 2;
    }

    if (a < 0) {
        a = -a;
    }
    if (b < 0) {
        b = -b;
    }

    while (b != 0) {
        t = a % b;
        a = b;
        b = t;
    }

    *result = a;
    return 0;
}

int gcd_extended(long long a, long long b, long long *d, long long *x, long long *y) {
    /* Расширенный алгоритм Евклида: a*x + b*y = d = НОД(a, b) */
    long long r0, r1, q, t;
    long long x0 = 1, x1 = 0;
    long long y0 = 0, y1 = 1;

    if (d == NULL || x == NULL || y == NULL) {
        return 1;
    }
    if ((a == 0 && b == 0) || a == LLONG_MIN || b == LLONG_MIN) {
        return 2;
    }

    r0 = a < 0 ? -a : a;
    r1 = b < 0 ? -b : b;

    /* Инвариант: r0 = |a|*x0 + |b|*y0 и r1 = |a|*x1 + |b|*y1 */
    while (r1 != 0) {
        q = r0 / r1;

        t = r0 - q * r1;
        r0 = r1;
        r1 = t;

        t = x0 - q * x1;
        x0 = x1;
        x1 = t;

        t = y0 - q * y1;
        y0 = y1;
        y1 = t;
    }

    /* Считали для |a| и |b|, возвращаем знаки */
    if (a < 0) {
        x0 = -x0;
    }
    if (b < 0) {
        y0 = -y0;
    }

    *d = r0;
    *x = x0;
    *y = y0;
    return 0;
}

double fast_pow(double base, unsigned int exp) {
    /* Бинарное возведение: идём по битам показателя, base хранит base^(2^k) */
    double result = 1.0;

    while (exp != 0) {
        if (exp & 1u) {
            result *= base;
        }
        base *= base;
        exp >>= 1;
    }
    return result;
}

static unsigned long long mod_pow(unsigned long long a, unsigned long long e, unsigned int n) {
    /* a^e mod n, n >= 1 проверяет вызывающая функция.
       Оба множителя меньше n < 2^32, поэтому произведение меньше 2^64 */
    unsigned long long result = 1 % n;

    a %= n;
    while (e != 0) {
        if (e & 1u) {
            result = result * a % n;
        }
        a = a * a % n;
        e >>= 1;
    }
    return result;
}

static unsigned int euler_phi(unsigned int n) {
    /* phi(n) = n * prod(1 - 1/p) по простым p | n, умножение на (1 - 1/p) это r - r/p */
    unsigned int result = n;
    unsigned int p;

    /* p <= n / p вместо p * p <= n: p * p может переполнить unsigned int */
    for (p = 2; p <= n / p; p++) {
        if (n % p == 0) {
            while (n % p == 0) {
                n /= p;
            }
            result -= result / p;
        }
    }
    /* Остался простой делитель больше sqrt(n) */
    if (n > 1) {
        result -= result / n;
    }
    return result;
}

static unsigned int reduce_mod(long long a, unsigned int n) {
    /* Остаток в [0, n - 1]: в C остаток от отрицательного числа отрицательный */
    long long r = a % (long long)n;

    if (r < 0) {
        r += n;
    }
    return (unsigned int)r;
}

int inverse_euclid(long long a, unsigned int n, unsigned int *result) {
    /* Обратный в Z_n из соотношения Безу: a*x + n*y = 1, значит a*x = 1 (mod n) */
    long long d, x, y;
    unsigned int r;

    if (result == NULL) {
        return 1;
    }
    if (n == 0) {
        return 2;
    }

    r = reduce_mod(a, n);
    if (gcd_extended(r, n, &d, &x, &y) != 0) {
        return 2;
    }
    if (d != 1) {
        return 3;
    }

    *result = reduce_mod(x, n);
    return 0;
}

int inverse_pow(long long a, unsigned int n, unsigned int *result) {
    /* Обратный в Z_n по теореме Эйлера: a^phi(n) = 1, значит a^(-1) = a^(phi(n) - 1) */
    long long d;
    unsigned int r;

    if (result == NULL) {
        return 1;
    }
    if (n == 0) {
        return 2;
    }

    r = reduce_mod(a, n);
    if (gcd(r, n, &d) != 0) {
        return 2;
    }
    /* Без взаимной простоты теорема Эйлера не работает */
    if (d != 1) {
        return 3;
    }

    *result = (unsigned int)mod_pow(r, euler_phi(n) - 1, n);
    return 0;
}

static int read_ll(const char *prompt, long long *value) {
    /* Ввод целого числа, 1 при успехе */
    printf("%s", prompt);
    return scanf("%lld", value) == 1;
}

int main(void) {
    long long a, b, d, x, y, e, n;
    double base;
    unsigned int inv_euclid, inv_pow, r;
    int code_euclid, code_pow;

    // НОД и соотношение Безу
    printf("=== НОД и соотношение Безу ===\n");
    if (!read_ll("a: ", &a) || !read_ll("b: ", &b)) {
        printf("нужно целое число\n");
        return 1;
    }
    // Ограничение, чтобы проверка a*x + b*y не переполнила long long
    if (a < -INT_MAX || a > INT_MAX || b < -INT_MAX || b > INT_MAX) {
        printf("|a| и |b| должны быть не больше %d\n", INT_MAX);
        return 1;
    }
    if (gcd(a, b, &d) != 0) {
        printf("НОД(0, 0) не определён\n");
    } else {
        printf("НОД(%lld, %lld) = %lld\n", a, b, d);
        gcd_extended(a, b, &d, &x, &y);
        printf("Безу: %lld * (%lld) + %lld * (%lld) = %lld\n", a, x, b, y, a * x + b * y);
    }

    // Быстрое возведение в степень
    printf("\n=== Быстрое возведение в степень ===\n");
    printf("основание (действительное): ");
    if (scanf("%lf", &base) != 1) {
        printf("нужно действительное число\n");
        return 1;
    }
    if (!read_ll("степень (целая, >= 0): ", &e) || e < 0 || e > UINT_MAX) {
        printf("степень должна быть целой от 0 до %u\n", UINT_MAX);
        return 1;
    }
    printf("fast_pow: %.15g\n", fast_pow(base, (unsigned int)e));
    printf("pow:      %.15g\n", pow(base, (double)e));

    // Обратный элемент в Z_n
    printf("\n=== Обратный элемент в Z_n ===\n");
    if (!read_ll("a: ", &a) || !read_ll("n (натуральное): ", &n)) {
        printf("нужно целое число\n");
        return 1;
    }
    if (n < 1 || n > UINT_MAX) {
        printf("n должно быть от 1 до %u\n", UINT_MAX);
        return 1;
    }

    code_euclid = inverse_euclid(a, (unsigned int)n, &inv_euclid);
    code_pow = inverse_pow(a, (unsigned int)n, &inv_pow);
    r = reduce_mod(a, (unsigned int)n);

    if (code_euclid == 3 || code_pow == 3) {
        printf("обратного к %u в Z_%lld нет: НОД(%u, %lld) != 1\n", r, n, r, n);
    } else {
        printf("через Евклида: %u\n", inv_euclid);
        printf("через степень: %u\n", inv_pow);
        printf("проверка: %u * %u mod %lld = %llu\n", r, inv_euclid, n,
               (unsigned long long)r * inv_euclid % (unsigned long long)n);
    }

    return 0;
}
