// 从 1 到 U 依次计算首次命中 1 的取样次数。只把单独折半计入时钟。
#include <cstdint>
#include <cstdio>
#include <limits>
#include <vector>

int main() {
    constexpr std::uint32_t limit = 196000000;
    using Word = std::uint64_t;
    constexpr Word max_value = std::numeric_limits<Word>::max();
    constexpr unsigned max_delay = std::numeric_limits<std::uint16_t>::max();
    std::vector<std::uint16_t> delay(limit + 1);
    unsigned best = 0, first = 1;
    Word total = 0;
    for (std::uint32_t x = 2; x <= limit; ++x) {
        Word y = x;
        unsigned steps = 0;
        // 一次奇轮附带的折半不单独计数。每轮退出条件都在更新前检查。
        while (y >= x) {
            if (y % 2 == 0) {
                ++steps;
            } else {
                if (y > (max_value - 1) / 3) {
                    std::fprintf(stderr, "overflow at %u\n", x);
                    return 1;
                }
                y = 3*y + 1;
            }
            y /= 2;
            if (steps > max_delay) return 2;
        }
        steps += delay[y];
        if (steps > max_delay) return 3;
        delay[x] = static_cast<std::uint16_t>(steps);
        total += steps;
        if (steps > best) {
            best = steps;
            first = x;
        }
    }
    std::printf("limit=%u max=%u first=%u sum=%llu\n", limit, best, first,
                static_cast<unsigned long long>(total));
}
