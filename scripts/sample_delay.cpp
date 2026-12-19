// 依次求每个起点的首次到 1 取样次数，再检查小输入到块末的所有可能后缀。
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <vector>

using Word = std::uint64_t;
constexpr Word max_value = std::numeric_limits<Word>::max();
constexpr unsigned limit = 800000000, small = 70000000, slack = 28;
constexpr Word scale = 1000000000000ULL;

// 一次取样：奇轮附带的折半不计入时钟。
bool advance(Word& y) {
    while (y % 2) {
        if (y > (max_value - 1) / 3) return false;
        y = (3*y + 1) / 2;
    }
    y /= 2;
    return true;
}

int main() {
    std::vector<std::uint8_t> delay(limit + 1);
    unsigned best = 0, first = 1, earliest = 0;
    Word total = 0;
    for (unsigned x = 2; x <= limit; ++x) {
        Word y = x;
        unsigned steps = 0;
        do {
            if (!advance(y) || ++steps > 255) return 1;
        } while (y >= x);
        steps += delay[y];
        if (steps > 255) return 2;
        delay[x] = static_cast<std::uint8_t>(steps);
        total += steps;
        if (!earliest && steps > 83) earliest = x;
        if (steps > best) {
            best = steps;
            first = x;
        }
        if (x == small || x == 196000000 || x == limit)
            std::printf("limit=%u max=%u first=%u sum=%llu\n", x, best, first,
                        static_cast<unsigned long long>(total));
    }

    std::vector<Word> ds{1};
    struct Bound { unsigned extra; Word count; };
    Bound bounds[] = {{28,0}, {35,0}, {52,0}};
    Word refined = 0;
    for (unsigned x = 2; x <= small; ++x) {
        Word y = x, sum = 0;
        for (unsigned left = delay[x]; left > slack+1; --left) {
            if (y > (max_value-scale)/2) return 3;
            sum += (scale+2*y)/(2*y+1);  // 向上取整，最多 255 项
            if (!advance(y)) return 4;
            for (auto& b : bounds) if (left > b.extra+1) ++b.count;
            const Word bound = left > 53 ? 11000000 : (left > 36 ? 98000000 : 229000000);
            if (sum <= bound) continue;
            if (y > max_value/3) return 5;
            while (ds.back() <= 2*y) {
                if (ds.back() > (max_value-1)/3) return 6;
                ds.push_back((3*ds.back()+1)/2);
            }
            const Word d = *std::upper_bound(ds.begin(), ds.end(), 2*y);
            if (d > 3*y) return 7;
            using Wide = unsigned __int128;
            if (Wide(3*y-d)*scale < Wide(sum-bound)*(3*y)) {
                // 余量不够时延伸 16 层，用整数交叉乘法核验更强的扣减。
                ++refined;
                if (y > 1000000) return 10;
                Word z = d, power = 1;
                for (int i = 0; i < 16; ++i) {
                    z = (3*z+1)/2;
                    power *= 3;
                }
                const Word bottom = 3*(2*y+1)*power, top = (z+1)*131072;
                if (top > bottom || Wide(bottom-top)*scale < Wide(sum-bound)*bottom) return 11;
            }
        }
    }
    std::printf("first_above_83=%u refined=%llu\n", earliest, static_cast<unsigned long long>(refined));
    for (const auto& b : bounds)
        std::printf("extra=%u pairs=%llu\n", b.extra, static_cast<unsigned long long>(b.count));
    return (best > 246 || earliest < 35655) ? 8 : 0;
}
