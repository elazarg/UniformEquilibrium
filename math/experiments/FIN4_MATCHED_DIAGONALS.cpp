// Count all labeled surviving orientations via the predecessor tests in the note.
#include <array>
#include <cstdio>
#include <iostream>
#include <vector>

using Map = std::array<int,16>;
using Mask = std::array<unsigned long long,10>;
Map successor{};
Mask compatibles[16][16]{};
long long residual=0, chords=0, extended=0;

bool matching(unsigned left, const Map& partners) {
    if (!left) return true;
    unsigned head=__builtin_ctz(left);
    for (unsigned choices=partners[head]&left; choices; choices &= choices-1) {
        unsigned mate=__builtin_ctz(choices);
        if (matching(left^(1u<<head)^(1u<<mate),partners)) return true;
    }
    return false;
}

void classify() {
    ++residual;
    Map predecessor{}, visited{}, adjacent{}, diagonal{};
    std::vector<unsigned> cycles;
    for(int s=1;s<16;++s) {
        int v=s;
        while (!visited[v]) { visited[v]=s; v=successor[v]; }
        if (visited[v]!=s) continue;
        int start=v;
        unsigned bits=0;
        do {
            bits |= 1u<<v;
            predecessor[successor[v]]=v;
            v=successor[v];
        } while (v!=start);
        cycles.push_back(bits);
    }
    for(int a=1;a<16;++a) for(int b=a+1;b<16;++b) {
        if (!predecessor[a] || !predecessor[b]) continue;
        int i=a^successor[a], j=b^successor[b], diff=a^b;
        if (i==j || i!=(b^predecessor[b]) || j!=(a^predecessor[a]) || (diff&(i|j))) continue;
        if (__builtin_popcount(diff)==1) {
            adjacent[a]|=1<<b; adjacent[b]|=1<<a;
        } else if (__builtin_popcount(diff)==2 && (a&b)) {
            bool feeds=false;
            for(int bit=1;bit<16;bit*=2)
                if ((diff&bit) && successor[a^bit]==a && successor[b^bit]==b) feeds=true;
            if (!feeds) continue;
        } else continue;
        diagonal[a]|=1<<b; diagonal[b]|=1<<a;
    }
    bool same=false, extra=false;
    for(unsigned family=1;family<(1u<<cycles.size());++family) {
        unsigned bits=0;
        for(unsigned k=0;k<cycles.size();++k) if(family&(1u<<k)) bits|=cycles[k];
        same |= matching(bits,adjacent);
        extra |= matching(bits,diagonal);
    }
    if(extra && !same && extended==chords) {
        std::cout<<"First additional departure map:";
        for(int v=1;v<16;++v) std::cout<<" "<<successor[v];
        std::cout<<"\n";
    }
    chords+=same; extended+=extra;
}

void enumerate(int depth,const Mask& live) {
    constexpr int order[]={1,2,4,8,3,5,9,6,10,12,7,11,13,14,15};
    if(depth==15) {
        for(auto block:live) if(block) return;
        classify(); return;
    }
    int v=order[depth];
    for(int bit=1;bit<16;bit*=2) {
        int w=v^bit;
        if (!w || successor[w]==v) continue;
        Mask next{};
        for(unsigned k=0;k<live.size();++k) next[k]=live[k]&compatibles[v][w][k];
        successor[v]=w;
        enumerate(depth+1,next);
        successor[v]=0;
    }
}

int main() {
    int count;
    if (!(std::cin>>count) || count!=597) return 1;
    Mask all{};
    for(int k=0;k<count;++k) {
        unsigned mask,positive;
        std::cin>>mask>>positive;
        auto flag=1ull<<(k%64);
        all[k/64]|=flag;
        int edge=0;
        for(int v=1;v<16;++v) for(int bit=1;bit<16;bit*=2) if(!(v&bit)) {
            int w=v|bit;
            if (!(mask&(1u<<edge)) || (positive&(1u<<edge))) compatibles[v][w][k/64]|=flag;
            if (!(mask&(1u<<edge)) || !(positive&(1u<<edge))) compatibles[w][v][k/64]|=flag;
            ++edge;
        }
    }
    enumerate(0,all);
    std::cout<<residual<<" residual, "<<chords<<" chords, "<<extended<<" including diagonals\n";
    return !(residual==6521520 && chords==936 && extended==1224);
}
