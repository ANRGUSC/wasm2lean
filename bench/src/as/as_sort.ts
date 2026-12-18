// @export insertionSort(ptr:80,u20)
// @export isSorted(sorted:80,u20)
export function insertionSort(p: usize, n: i32): void {
  for (let i = 1; i < n; i++) {
    const k = load<i32>(p + (<usize>i << 2));
    let j = i - 1;
    while (j >= 0 && load<i32>(p + (<usize>j << 2)) > k) { store<i32>(p + (<usize>(j + 1) << 2), load<i32>(p + (<usize>j << 2))); j--; }
    store<i32>(p + (<usize>(j + 1) << 2), k);
  }
}
export function isSorted(p: usize, n: i32): bool { for (let i = 1; i < n; i++) if (load<i32>(p + (<usize>(i - 1) << 2)) > load<i32>(p + (<usize>i << 2))) return false; return true; }
