// @export insertion_sort(ptr:80,u20)
// @export sort_desc_u8(ptr:24,u24)
void insertion_sort(int *a, int n) { for (int i = 1; i < n; i++) { int k = a[i]; int j = i - 1; while (j >= 0 && a[j] > k) { a[j + 1] = a[j]; j--; } a[j + 1] = k; } }
void sort_desc_u8(unsigned char *a, int n) { for (int i = 1; i < n; i++) { unsigned char k = a[i]; int j = i - 1; while (j >= 0 && a[j] < k) { a[j + 1] = a[j]; j--; } a[j + 1] = k; } }
