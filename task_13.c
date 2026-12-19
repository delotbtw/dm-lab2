#include <stdio.h>
#include <string.h>

/*
 * Коды возврата функций:
 * 0 - успех
 * 1 - передан нулевой указатель
 * 2 - недопустимые аргументы
 * 3 - обратного элемента не существует
 */

#define FIELD_MAX 0xFFu /* элементы поля: степень не выше 7 */
#define MOD_MIN 0x100u  /* модули: степень ровно 8 */
#define MOD_MAX 0x1FFu

static int degree(unsigned int p) {
    /* Номер старшего единичного бита, -1 для нуля */

    int d = -1;

    while (p != 0) {
        p >>= 1;
        d++;
    }
    return d;
}

static unsigned int poly_mul(unsigned int a, unsigned int b) {
    /* Умножение многочленов без модуля: сдвиги и XOR */

    unsigned int result = 0;

    while (b != 0) {
        if (b & 1u) {
            result ^= a;
        }
        a <<= 1;
        b >>= 1;
    }
    return result;
}

static void poly_divmod(unsigned int a, unsigned int b, unsigned int *q,
                        unsigned int *r) {
    /* Деление с остатком, b != 0 проверяет вызывающая функция */

    int db = degree(b);
    int shift;

    *q = 0;
    while (degree(a) >= db) {
        shift = degree(a) - db;
        a ^= b << shift;
        *q |= 1u << shift;
    }
    *r = a;
}

unsigned int gf_add(unsigned int a, unsigned int b) {
    /* Сложение покоэффициентно по модулю 2 */

    return a ^ b;
}

int gf_mul(unsigned int a, unsigned int b, unsigned int m,
           unsigned int *result) {
    /* Умножение по модулю m: a хранит a * x^k mod m */

    unsigned int res = 0;

    if (result == NULL) {
        return 1;
    }
    if (a > FIELD_MAX || b > FIELD_MAX || m < MOD_MIN || m > MOD_MAX) {
        return 2;
    }

    while (b != 0) {
        if (b & 1u) {
            res ^= a;
        }
        a <<= 1;
        /* Появилась x^8, вычитаем модуль */
        if (a & 0x100u) {
            a ^= m;
        }
        b >>= 1;
    }

    *result = res;
    return 0;
}

int gf_inv(unsigned int a, unsigned int m, unsigned int *result) {
    /* Обратный расширенным алгоритмом Евклида для многочленов */

    unsigned int r0, r1, t0, t1, q, r, t;

    if (result == NULL) {
        return 1;
    }
    if (a > FIELD_MAX || m < MOD_MIN || m > MOD_MAX) {
        return 2;
    }
    if (a == 0) {
        return 3;
    }

    /* Храним только коэффициент при a: r = a * t (mod m) */
    r0 = m;
    r1 = a;
    t0 = 0;
    t1 = 1;
    while (r1 != 0) {
        poly_divmod(r0, r1, &q, &r);
        r0 = r1;
        r1 = r;

        t = t0 ^ poly_mul(q, t1);
        t0 = t1;
        t1 = t;
    }

    /* r0 = НОД(a, m) */
    if (r0 != 1) {
        return 3;
    }

    *result = t0;
    return 0;
}

int is_irreducible(unsigned int m) {
    /* Достаточно делителей степени 1..4, то есть чисел 2..31 */

    unsigned int d, q, r;

    if (m < MOD_MIN || m > MOD_MAX) {
        return 0;
    }

    for (d = 2; d <= 31; d++) {
        poly_divmod(m, d, &q, &r);
        if (r == 0) {
            return 0;
        }
    }
    return 1;
}

unsigned int find_modules(unsigned int *modules) {
    /* Все неприводимые многочлены степени 8, массив минимум на 128 элементов */

    unsigned int m, count = 0;

    if (modules == NULL) {
        return 0;
    }

    /* Чётные m делятся на x, их пропускаем */
    for (m = MOD_MIN + 1; m <= MOD_MAX; m += 2) {
        if (is_irreducible(m)) {
            modules[count] = m;
            count++;
        }
    }
    return count;
}

static unsigned int gf_pow(unsigned int a, unsigned int e, unsigned int m) {
    /* Быстрое возведение в степень в поле, аргументы уже проверены */

    unsigned int result = 1;

    while (e != 0) {
        if (e & 1u) {
            gf_mul(result, a, m, &result);
        }
        gf_mul(a, a, m, &a);
        e >>= 1;
    }
    return result;
}

void print_poly(unsigned int p) {
    /* Многочлен и его биты: x^7 + x^6 + 1  [11000001] */

    int i;
    int first = 1;
    int width = p > FIELD_MAX ? 9 : 8;

    if (p == 0) {
        printf("0");
    }
    for (i = degree(p); i >= 0; i--) {
        if ((p >> i) & 1u) {
            if (!first) {
                printf(" + ");
            }
            if (i == 0) {
                printf("1");
            } else if (i == 1) {
                printf("x");
            } else {
                printf("x^%d", i);
            }
            first = 0;
        }
    }

    printf("  [");
    for (i = width - 1; i >= 0; i--) {
        putchar((p >> i) & 1u ? '1' : '0');
    }
    printf("]");
}

static int read_poly(const char *prompt, size_t max_len, unsigned int *p) {
    /* Ввод двоичной строкой, старшая степень слева, 1 при успехе */

    char buf[32];
    size_t i, len;

    printf("%s", prompt);
    if (scanf("%31s", buf) != 1) {
        return 0;
    }

    len = strlen(buf);
    if (len > max_len) {
        return 0;
    }

    *p = 0;
    for (i = 0; i < len; i++) {
        if (buf[i] != '0' && buf[i] != '1') {
            return 0;
        }
        *p = (*p << 1) | (buf[i] == '1' ? 1u : 0u);
    }
    return 1;
}

static void show_inverse(const char *name, unsigned int a, unsigned int m,
                         int irreducible) {
    /* Обратный, проверка умножением и сверка с a^254 */

    unsigned int inv, check;
    int code = gf_inv(a, m, &inv);

    if (code == 3) {
        if (a == 0) {
            printf("%s^(-1) не существует: нулевой многочлен\n", name);
        } else {
            printf("%s^(-1) не существует: НОД(%s, m) != 1\n", name, name);
        }
        return;
    }

    printf("%s^(-1) = ", name);
    print_poly(inv);
    printf("\n");

    gf_mul(a, inv, m, &check);
    printf("Проверка: %s * %s^(-1) mod m = ", name, name);
    print_poly(check);
    printf("\n");

    /* a^255 = 1 только в поле, то есть при неприводимом модуле */
    if (irreducible) {
        printf("Сверка: %s^254 = ", name);
        print_poly(gf_pow(a, 254, m));
        printf("\n");
    }
}

int main(void) {
    unsigned int modules[128];
    unsigned int count, i, m, a, b, product;
    int irreducible;

    // Все неприводимые многочлены степени 8
    printf("==== МОДУЛИ НАД GF(2^8) ====\n");
    count = find_modules(modules);
    for (i = 0; i < count; i++) {
        printf("%2u. ", i + 1);
        print_poly(modules[i]);
        printf("\n");
    }
    printf("Всего: %u\n", count);

    // Ввод модуля и двух многочленов
    printf("\n==== ОПЕРАЦИИ В GF(2^8) ====\n");
    printf("Многочлены вводятся двоичной строкой, старшая степень слева\n");
    if (!read_poly("m (9 цифр) = ", 9, &m) || degree(m) != 8) {
        printf("Ошибка: модуль - 9 двоичных цифр, первая равна 1\n");
        return 1;
    }
    if (!read_poly("a (до 8 цифр) = ", 8, &a) ||
        !read_poly("b (до 8 цифр) = ", 8, &b)) {
        printf("Ошибка: нужно до 8 двоичных цифр\n");
        return 1;
    }

    irreducible = is_irreducible(m);

    printf("\nm = ");
    print_poly(m);
    printf("%s\n", irreducible ? "  неприводимый" : "  приводимый");
    printf("a = ");
    print_poly(a);
    printf("\nb = ");
    print_poly(b);
    printf("\n\n");

    // Сложение и умножение
    printf("a + b = ");
    print_poly(gf_add(a, b));
    printf("\n");

    gf_mul(a, b, m, &product);
    printf("a * b mod m = ");
    print_poly(product);
    printf("\n\n");

    // Обратные элементы
    show_inverse("a", a, m, irreducible);
    printf("\n");
    show_inverse("b", b, m, irreducible);

    return 0;
}
