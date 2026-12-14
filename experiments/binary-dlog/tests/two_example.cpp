// Standalone test harness for two_example.hpp. A normal query supplies only
// the 74 nonzero coordinates, followed by one row of values per table.
#include "two_example.hpp"
#include <iostream>
#include <string>

using namespace two_example;

void query(const Decoder& decoder, const Table& r, bool gcd) {
    for (bool minimum : {false,true}) {
        Orders first = decoder.interpolate(r,minimum);
        for (int center : {4,0,3}) {
            Trial trial = decoder.recover(r,first,center,gcd);
            std::cout << trial.x << ' ' << trial.lambda << ' ' << first.rank << ' '
                      << first.degree << ' ' << trial.h << ' ' << trial.second.rank
                      << ' ' << trial.second.degree << ' ' << trial.strict() << ' '
                      << trial.gcd_ok << ' ';
        }
    }
    std::cout << '\n';
}

// Optional exhaustive check. The known x is used by the synthetic data
// generator and the final assertion only. It never enters the decoder.
void orbit_block(const Decoder& decoder, int start, int end) {
    check(0 <= start && start < end && end <= M,"invalid orbit block");
    Table r{};
    for (int i = 0; i < m; ++i) r[i] = power(decoder.factor[i],start);
    int singles = 0, triples = 0;
    std::array<int,2> strict{}, verified{};
    for (int x = start; x < end; ++x) {
        int u = q*x%M, v = q*u%M;
        if (x <= u && x <= v) {
            if (u == x) ++singles;
            else ++triples;
            for (int mode : {0,1}) {
                Orders first = decoder.interpolate(r,mode != 0);
                Trial trial = decoder.recover(r,first,0,false);
                bool ok = trial.x == x && trial.lambda == 1;
                verified[mode] += ok;
                strict[mode] += ok && trial.strict();
            }
        }
        for (int i = 0; i < m; ++i) r[i] = mul(r[i],decoder.factor[i]);
    }
    std::cout << singles << ' ' << triples;
    for (int mode : {0,1}) std::cout << ' ' << verified[mode] << ' ' << strict[mode];
    std::cout << '\n';
}

int main(int argc, char** argv) try {
    build_products();
    check(power(alpha,M) == 1, "incorrect field");
    for (int p : {7,127,337}) check(power(alpha,M/p) != 1, "wrong alpha order");
    Table z{}, r{};
    for (auto& a : z) check(bool(std::cin >> a),"missing point");
    Decoder decoder(z);
    if (argc == 4 && std::string(argv[1]) == "--orbit-block") {
        orbit_block(decoder,std::stoi(argv[2]),std::stoi(argv[3]));
        return 0;
    }
    bool gcd = argc == 2 && std::string(argv[1]) == "--gcd";
    check(argc == 1 || gcd,"invalid argument");
    while (std::cin >> r[0]) {
        for (int i = 1; i < m; ++i) check(bool(std::cin >> r[i]),"missing value");
        for (auto v : r) check(v && v <= M,"invalid table element");
        query(decoder,r,gcd);
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
