// 依次求每个起点的首次到 1 取样次数，再检查小输入到块末的所有可能后缀。
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <vector>

using Word = std::uint64_t;
constexpr Word max_value = std::numeric_limits<Word>::max();
constexpr unsigned limit = 800000000, small = 70000000, slack = 52;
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
        if (!earliest && steps > slack) earliest = x;
        if (steps > best) {
            best = steps;
            first = x;
        }
        if (x == small || x == 196000000 || x == limit)
            std::printf("limit=%u max=%u first=%u sum=%llu\n", x, best, first,
                        static_cast<unsigned long long>(total));
    }

    std::vector<Word> ds{1};
    Word count = 0, peak = 0, witness = 0, end = 0;
    for (unsigned x = 2; x <= small; ++x) {
        Word y = x, sum = 0;
        for (unsigned left = delay[x]; left > slack+1; --left) {
            if (y > (max_value-scale)/2) return 3;
            sum += (scale+2*y)/(2*y+1);  // 向上取整，最多 255 项
            if (!advance(y)) return 4;
            ++count;
            if (sum <= peak) continue;
            if (y > max_value/3) return 5;
            while (ds.back() <= 2*y) {
                if (ds.back() > (max_value-1)/3) return 6;
                ds.push_back((3*ds.back()+1)/2);
            }
            const Word d = *std::upper_bound(ds.begin(), ds.end(), 2*y);
            if (d > 3*y) return 7;
            // 逐组提取 4 次三位小数，计算 floor(scale * (3y-d)/(3y))。
            const Word den = 3*y;
            if (den > max_value/1000) return 9;
            Word rem = den-d, cost = 0;
            for (int i = 0; i < 4; ++i) {
                rem *= 1000;
                cost = cost*1000 + rem/den;
                rem %= den;
            }
            if (sum > cost+peak) {
                peak = sum-cost;
                witness = x;
                end = y;
            }
        }
    }
    std::printf("first_above=%u pairs=%llu peak=%llu start=%llu end=%llu\n", earliest,
                static_cast<unsigned long long>(count), static_cast<unsigned long long>(peak),
                static_cast<unsigned long long>(witness), static_cast<unsigned long long>(end));
    return (best > 246 || earliest < 2463 || peak > 11000000) ? 8 : 0;
}
