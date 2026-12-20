#include <limits.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

/*
 * Коды возврата функций:
 * 0 - успех
 * 1 - передан нулевой указатель
 * 2 - недопустимые аргументы
 * 3 - не удалось выделить память
 */

typedef struct prime_with_degree {
    unsigned int prime;
    unsigned int degree;
} prime_with_degree;

/* значение функции на степени простого p^a */
typedef long long (*prime_power_function)(unsigned int p, unsigned int a);

/* таблица простых, общая для всех вызовов */
static unsigned int *primes = NULL;
static size_t primes_count = 0;
static unsigned int sieve_limit = 0;

static int extend_primes(void) {
    /* удваиваем границу и заново просеиваем решетом Эратосфена */

    unsigned int limit, i, j;
    unsigned char *composite;
    unsigned int *for_realloc;
    size_t count = 0;

    // работа с ограничениями
    if (sieve_limit > UINT_MAX / 2) {
        return 2;
    }
    limit = sieve_limit == 0 ? 100 : sieve_limit * 2;

    composite = (unsigned char *)calloc((size_t)limit + 1, 1);
    if (composite == NULL) {
        return 3;
    }

    // вычеркиваем кратные
    for (i = 2; i <= limit / i; i++) {
        if (!composite[i]) {
            for (j = i * i; j <= limit; j += i) {
                composite[j] = 1;
            }
        }
    }

    // подсчет простых
    for (i = 2; i <= limit; i++) {
        if (!composite[i]) {
            count++;
        }
    }

    // при неудаче старая таблица остаётся рабочей
    for_realloc = (unsigned int *)realloc(primes, count * sizeof(unsigned int));
    if (for_realloc == NULL) {
        free(composite);
        return 3;
    }

    // запись нового массива из простых
    primes = for_realloc;
    primes_count = 0;
    for (i = 2; i <= limit; i++) {
        if (!composite[i]) {
            primes[primes_count] = i;
            primes_count++;
        }
    }

    free(composite);
    sieve_limit = limit;
    return 0;
}

static void free_primes(void) {
    /* освобождение таблицы простых */

    free(primes);
    primes = NULL;
    primes_count = 0;
    sieve_limit = 0;
}

static int add_component(prime_with_degree **array, size_t *size,
                         size_t *capacity, unsigned int p,
                         unsigned int degree) {
    /* push back из вектора в лабе по фунде так скажем )) */

    prime_with_degree *for_realloc;
    size_t new_capacity;

    // работа с размерами
    if (*size == *capacity) {
        new_capacity = *capacity == 0 ? 4 : *capacity * 2;
        for_realloc = (prime_with_degree *)realloc(
            *array, new_capacity * sizeof(prime_with_degree));
        if (for_realloc == NULL) {
            return 3;
        }
        *array = for_realloc;
        *capacity = new_capacity;
    }

    // запись пары в конец
    (*array)[*size].prime = p;
    (*array)[*size].degree = degree;
    (*size)++;
    return 0;
}

int decompose(unsigned int n, prime_with_degree **result, size_t *length) {
    /* разложение на простые */

    prime_with_degree *decomposition = NULL;
    size_t size = 0, capacity = 0, i = 0;
    unsigned int p, degree;
    int code;

    if (result == NULL || length == NULL) {
        return 1;
    }
    if (n == 0) {
        return 2;
    }

    while (n > 1) {

        // простые в таблице кончились, расширяем её
        if (i == primes_count) {
            code = extend_primes();
            if (code != 0) {
                free(decomposition);
                return code;
            }
        }

        p = primes[i];

        // простые до sqrt(n) проверены, значит остаток n простой
        if (p > n / p) {
            break;
        }

        // делим на p, пока делится, и считаем степень
        if (n % p == 0) {
            degree = 0;
            while (n % p == 0) {
                n /= p;
                degree++;
            }
            if (add_component(&decomposition, &size, &capacity, p, degree)) {
                free(decomposition);
                return 3;
            }
        }
        i++;
    }

    if (n > 1) {
        if (add_component(&decomposition, &size, &capacity, n, 1)) {
            free(decomposition);
            return 3;
        }
    }

    // для n = 1 массив пустой: NULL и длина 0
    *result = decomposition;
    *length = size;
    return 0;
}

long long multiplicative(const prime_with_degree *decomposition, size_t length,
                         prime_power_function f) {
    /* мультипликативная функция как произведение f(p^a) по разложению */

    long long result = 1;
    size_t i;

    for (i = 0; i < length; i++) {
        result *= f(decomposition[i].prime, decomposition[i].degree);
    }
    return result;
}

static long long mobius_pp(unsigned int p, unsigned int a) {
    /* mu(p) = -1, mu(p^a) = 0 при a >= 2 */

    (void)p;
    return a == 1 ? -1 : 0;
}

static long long tau_pp(unsigned int p, unsigned int a) {
    /* делители p^a: 1, p, ..., p^a */

    (void)p;
    return (long long)a + 1;
}

static long long phi_pp(unsigned int p, unsigned int a) {
    /* вычисление phi через значение на простых степенях */

    long long result = (long long)p - 1;
    unsigned int k;

    for (k = 1; k < a; k++) {
        result *= p;
    }
    return result;
}

static long long sigma_pp(unsigned int p, unsigned int a) {
    /* нахождение без деления, чтобы не считать p^(a+1) */

    long long sum = 1, term = 1;
    unsigned int k;

    for (k = 1; k <= a; k++) {
        term *= p;
        sum += term;
    }
    return sum;
}

long long mobius(const prime_with_degree *decomposition, size_t length) {
    return multiplicative(decomposition, length, mobius_pp);
}

long long tau(const prime_with_degree *decomposition, size_t length) {
    return multiplicative(decomposition, length, tau_pp);
}

long long euler_phi(const prime_with_degree *decomposition, size_t length) {
    return multiplicative(decomposition, length, phi_pp);
}

long long sigma(const prime_with_degree *decomposition, size_t length) {
    return multiplicative(decomposition, length, sigma_pp);
}

size_t nu(const prime_with_degree *decomposition, size_t length) {
    /* количество различных простых это длина разложения */

    (void)decomposition;
    return length;
}

static unsigned long long gcd(unsigned long long a, unsigned long long b) {
    /* алгоритм Евклида для НОК */

    unsigned long long t;

    while (b != 0) {
        t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static unsigned long long carmichael_pp(unsigned int p, unsigned int a) {
    /* для нечётных p совпадает с phi, для 2^a: 1, 2, 2^(a-2) */

    if (p == 2) {
        if (a == 1) {
            return 1;
        }
        if (a == 2) {
            return 2;
        }
        return 1ull << (a - 2);
    }
    return (unsigned long long)phi_pp(p, a);
}

unsigned long long carmichael(const prime_with_degree *decomposition,
                              size_t length) {
    /* lambda(n) = НОК значений на степенях простых */

    unsigned long long result = 1, value;
    size_t i;

    for (i = 0; i < length; i++) {
        value = carmichael_pp(decomposition[i].prime, decomposition[i].degree);

        // сначала делим, потом умножаем
        result = result / gcd(result, value) * value;
    }
    return result;
}

double mangoldt(const prime_with_degree *decomposition, size_t length) {
    /* вычисление по определению */

    if (length == 1) {
        return log((double)decomposition[0].prime);
    }
    return 0.0;
}

static void print_decomposition(unsigned int n,
                                const prime_with_degree *decomposition,
                                size_t length) {
    /* печать в виде разложения на простые множители */

    size_t i;

    printf("%u = ", n);
    if (length == 0) {
        printf("1 (пустое разложение)");
    }
    for (i = 0; i < length; i++) {
        if (i > 0) {
            printf(" * ");
        }
        printf("%u", decomposition[i].prime);
        if (decomposition[i].degree > 1) {
            printf("^%u", decomposition[i].degree);
        }
    }
    printf("\n");
}

int main(void) {
    long long input;
    unsigned int n;
    prime_with_degree *decomposition;
    size_t length;

    printf("==== АРИФМЕТИЧЕСКИЕ ФУНКЦИИ ====\n");
    printf("n = ");
    if (scanf("%lld", &input) != 1 || input < 1 || input > UINT_MAX) {
        printf("Ошибка: n должно быть натуральным, не больше %u\n", UINT_MAX);
        return 1;
    }
    n = (unsigned int)input;

    if (decompose(n, &decomposition, &length) != 0) {
        printf("Ошибка: не удалось выделить память\n");
        free_primes();
        return 1;
    }

    printf("Разложение: ");
    print_decomposition(n, decomposition, length);

    // мультипликативные функции
    printf("mu(n)     = %lld\n", mobius(decomposition, length));
    printf("tau(n)    = %lld\n", tau(decomposition, length));
    printf("phi(n)    = %lld\n", euler_phi(decomposition, length));
    printf("sigma(n)  = %lld\n", sigma(decomposition, length));

    // остальные
    printf("nu(n)     = %zu\n", nu(decomposition, length));
    printf("lambda(n) = %llu\n", carmichael(decomposition, length));
    printf("Lambda(n) = %.10f\n", mangoldt(decomposition, length));

    free(decomposition);
    free_primes();
    return 0;
}
