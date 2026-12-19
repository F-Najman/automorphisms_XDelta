#define _GNU_SOURCE
#include <errno.h>
#include <stdatomic.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

/* Let Lean use its built-in read-and-relocate path for one in three fixed
   file mappings, keeping large imports below this host's VMA limit. */
void *mmap(void *address, size_t length, int protection, int flags, int fd, off_t offset) {
    static atomic_uint count;
    if (fd >= 0 && address != NULL && offset == 0 &&
        flags == (MAP_PRIVATE | MAP_FIXED_NOREPLACE) &&
        protection == (PROT_READ | PROT_WRITE) &&
        atomic_fetch_add_explicit(&count, 1, memory_order_relaxed) % 3 == 0) {
        errno = EAGAIN;
        return MAP_FAILED;
    }
    return (void *)syscall(SYS_mmap, address, length, protection, flags, fd, offset);
}
