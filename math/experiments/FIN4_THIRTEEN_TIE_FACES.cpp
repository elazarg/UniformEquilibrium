// Finite count of partial orientations, grouped by lengths of all directed cycles.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

using Bits = std::array<uint64_t, 10>;
using Map = std::array<int,16>;
const std::array<int,15> order{1,2,4,8,3,5,9,6,10,12,7,11,13,14,15};
std::vector<Map> permutations;
Bits compatible[16][16];
Map arrow{};
long long no_sink=0, residual=0, fixed_sum=0, canonical_count=0;
std::map<std::vector<int>, std::array<long long,3>> groups;
std::map<int,long long> isotropy;
using Skeleton = std::array<int,16>;
std::map<Skeleton, long long> skeletons;

Skeleton canonical_skeleton() {
    Skeleton bare{}, best;
    best.fill(16);
    for (int v=1;v<16;++v) {
        int w=arrow[v];
        for (int k=1;k<=15;++k,w=arrow[w])
            if (w==v) {bare[v]=arrow[v]; break;}
    }
    for (const auto& perm:permutations) {
        Skeleton image{};
        for (int v=1;v<16;++v) image[perm[v]]=perm[bare[v]];
        best=std::min(best,image);
    }
    return best;
}

std::vector<int> cycles() {
    Map label{};
    std::vector<int> lengths;
    for (int start=1; start<=15; ++start) {
        int v=start;
        while (!label[v]) {
            label[v]=start;
            v=arrow[v];
        }
        if (label[v]!=start) continue;
        int length=1;
        for (int w=arrow[v]; w!=v; w=arrow[w]) ++length;
        lengths.push_back(length);
    }
    std::sort(lengths.begin(),lengths.end());
    return lengths;
}

void count(int depth, const Bits& remaining, const std::vector<int>& stabilizer) {
    if (depth==15) {
        ++no_sink;
        if (std::any_of(remaining.begin(),remaining.end(),[](uint64_t v){return v!=0;})) return;
        ++residual;
        int fixed=0;
        bool canonical=true;
        for (int k:stabilizer) {
            const auto& perm=permutations[k];
            int cmp=0;
            for (int v:order) {
                int a=perm[arrow[v]], b=arrow[perm[v]];
                if (a!=b) {cmp=(a>b ? 1 : -1); break;}
            }
            if (!cmp) ++fixed;
        }
        // Canonicalization is in the original input order for both labeled maps.
        for (const auto& perm:permutations) {
            for (int v:order) {
                int a=arrow[v], b=perm[arrow[std::find(perm.begin(),perm.end(),v)-perm.begin()]];
                if (a==b) continue;
                if (b<a) canonical=false;
                break;
            }
            if (!canonical) break;
        }
        auto& g=groups[cycles()];
        ++g[0]; g[1]+=fixed; g[2]+=canonical;
        fixed_sum+=fixed; canonical_count+=canonical;
        if (canonical) {
            ++isotropy[fixed];
            ++skeletons[canonical_skeleton()];
        }
        return;
    }
    int v=order[depth];
    for (int i=0;i<4;++i) {
        int w=v^(1<<i);
        if (!w || arrow[w]==v) continue;
        arrow[v]=w;
        Bits updated;
        for (int k=0;k<10;++k) updated[k]=remaining[k]&compatible[v][w][k];
        if (depth==3) {
            std::vector<int> smaller;
            for (int j:stabilizer) {
                const auto& p=permutations[j];
                bool same=true;
                for (int a:{1,2,4,8}) same &= p[arrow[a]]==arrow[p[a]];
                if (same) smaller.push_back(j);
            }
            count(depth+1,updated,smaller);
        } else count(depth+1,updated,stabilizer);
        arrow[v]=0;
    }
}

// For each nonempty union of cycles, seek an adjacent-pair matching with reversed
// incoming and outgoing labels at each matched pair.
bool cycle_cover(const Skeleton& bare, bool require_matching) {
    Map previous{};
    std::vector<int> cycles;
    int seen=0;
    for(int start=1;start<16;++start) {
        if (!bare[start] || (seen & (1<<start))) continue;
        int mask=0,v=start;
        do {
            previous[bare[v]]=v;
            mask |= 1<<v;
            v=bare[v];
        } while(v!=start);
        cycles.push_back(mask);
        seen |= mask;
    }
    auto match = [&](auto&& self, int remaining)->bool {
        if (!remaining) return true;
        int a=__builtin_ctz(static_cast<unsigned>(remaining));
        for(int i=0;i<4;++i) {
            int b=a^(1<<i);
            if (!(remaining&(1<<b)) || bare[a]==b || bare[b]==a) continue;
            if ((a^bare[a])!=(previous[b]^b) || (b^bare[b])!=(previous[a]^a)) continue;
            if ((a^bare[a])==(b^bare[b])) continue;
            if (self(self,remaining^(1<<a)^(1<<b))) return true;
        }
        return false;
    };
    for(int family=1;family<(1<<cycles.size());++family) {
        int mask=0;
        for(size_t j=0;j<cycles.size();++j) if(family&(1<<j)) mask|=cycles[j];
        if (require_matching) {
            if(match(match,mask)) return true;
        } else {
            int covered=0;
            for(int a=1;a<16;++a) if(mask&(1<<a)) for(int i=0;i<4;++i) {
                int b=a^(1<<i);
                if (!(mask&(1<<b)) || bare[a]==b || bare[b]==a) continue;
                if ((a^bare[a])!=(previous[b]^b) || (b^bare[b])!=(previous[a]^a)) continue;
                if ((a^bare[a])==(b^bare[b])) continue;
                covered |= (1<<a)|(1<<b);
            }
            if(covered==mask) return true;
        }
    }
    return false;
}

int main() {
    int n;
    std::cin>>n;
    assert(n==597);
    Bits initial{};
    for(int m=0;m<n;++m) {
        unsigned mask,value;
        std::cin>>mask>>value;
        initial[m/64]|=uint64_t(1)<<(m%64);
        int edge=0;
        for(int lo=1;lo<16;++lo) for(int j=0;j<4;++j) {
            if (lo&(1<<j)) continue;
            int hi=lo|(1<<j);
            for (int sign:{0,1})
                if (!(mask&(1u<<edge)) || ((value>>edge)&1u)==unsigned(sign))
                    compatible[sign?lo:hi][sign?hi:lo][m/64]|=uint64_t(1)<<(m%64);
            ++edge;
        }
    }
    std::array<int,4> p{0,1,2,3};
    std::vector<int> indices;
    do {
        Map m{};
        for(int v=1;v<16;++v) for(int i=0;i<4;++i)
            if(v&(1<<i)) m[v]|=1<<p[i];
        indices.push_back(permutations.size());
        permutations.push_back(m);
    } while (std::next_permutation(p.begin(),p.end()));
    count(0,initial,indices);
    assert(fixed_sum==24*canonical_count);
    long long reconstructed=0;
    for(const auto& [s,n_orbits]:isotropy) reconstructed+=n_orbits*(24/s);
    assert(reconstructed==residual);
    std::cout<<"no_sink "<<no_sink<<" residual "<<residual<<" orbits "<<canonical_count<<"\n";
    for(const auto& [lengths,g]:groups) {
        assert(g[1]==24*g[2]);
        std::cout<<"cycles"; for(int l:lengths) std::cout<<" "<<l;
        std::cout<<": labeled "<<g[0]<<" orbits "<<g[2]<<"\n";
    }
    for(const auto& [s,n_orbits]:isotropy)
        std::cout<<"stabilizer "<<s<<" orbits "<<n_orbits<<"\n";
    std::map<std::vector<int>,int> shapes;
    long long paired_orbits=0;
    for (const auto& [bare,count]:skeletons) {
        bool has_matching=cycle_cover(bare,true);
        assert(has_matching==cycle_cover(bare,false));
        if (has_matching) {
            paired_orbits+=count;
            std::cout<<"matched skeleton:";
            for(int i=1;i<16;++i) std::cout<<" "<<bare[i];
            std::cout<<" orbits "<<count<<"\n";
        }
        // Fill off-cycle entries with paths into any cycle for the length classifier.
        int target=1;
        while(!bare[target]) ++target;
        for(int v=1;v<16;++v) arrow[v]=bare[v] ? bare[v] : target;
        ++shapes[cycles()];
    }
    for(const auto& [lengths,nshapes]:shapes) {
        std::cout<<"cycle skeletons"; for(int l:lengths) std::cout<<" "<<l;
        std::cout<<": "<<nshapes<<"\n";
    }
    std::cout<<"paired orbits "<<paired_orbits<<" labeled "<<24*paired_orbits<<"\n";
    arrow={0,3,6,2,12,1,4,3,9,1,2,3,8,5,6,7};
    std::cout<<"witness skeleton orbits "<<skeletons.at(canonical_skeleton())<<"\n";
    assert(no_sink==20901168 && residual==6521520 && canonical_count==271730);
}
