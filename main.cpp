// Problem 016 - File Storage BPT
// Implementation of a key-value database on file storage using a B+ Tree.
//
// Commands:
//   insert [index] [value]   : insert entry (index, value)
//   delete [index] [value]   : delete entry (index, value) if it exists
//   find   [index]           : output all values for [index] in ascending order,
//                              or "null" if none.
//
// The B+ tree is kept in memory and persisted to a file ("bpt.db") so that
// subsequent runs can continue from previous results. Index strings are
// interned into integer ids; the tree is keyed by (index_id, value).

#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <unordered_map>
#include <algorithm>
#include <cstdint>
#include <climits>

using std::string;
using std::vector;

// Composite key: (index_id, value). Ordered lexicographically.
struct Key {
    int idx;  // interned index id
    int val;  // value
};

static inline bool keyLess(const Key& a, const Key& b) {
    return a.idx < b.idx || (a.idx == b.idx && a.val < b.val);
}
static inline bool keyEq(const Key& a, const Key& b) {
    return a.idx == b.idx && a.val == b.val;
}

struct LeafRec {
    int idx;
    int val;
    bool del; // tombstone flag (true = logically deleted)
};

struct Node {
    bool leaf;
    vector<Key> keys;        // internal separators: keys[j] = min(children[j+1])
    vector<Node*> children;  // internal children
    vector<LeafRec> recs;    // leaf records
    Node* next;              // leaf linked list (for range scan)
    explicit Node(bool l) : leaf(l), next(nullptr) {}
};

static const int LEAF_MAX = 200;       // max records in a leaf before split
static const int INTERNAL_MAX = 200;    // max children in an internal node

class BPTree {
public:
    Node* root;
    std::unordered_map<string, int> strToId;
    vector<const string*> idToStr;

    BPTree() {
        root = new Node(true);
    }

    int intern(const string& s) {
        auto it = strToId.find(s);
        if (it != strToId.end()) return it->second;
        int id = (int)strToId.size();
        auto res = strToId.emplace(s, id);
        idToStr.push_back(&res.first->first);
        return id;
    }

    // Descend: which child of an internal node should hold key k.
    static int childIndex(const Node* node, const Key& k) {
        int j = 0;
        int n = (int)node->keys.size();
        while (j < n && !keyLess(k, node->keys[j])) j++;
        return j;
    }

    // Insert a key (live). If it already exists (possibly tombstoned), revive it.
    bool insertKey(const Key& k) {
        Key sep;
        Node* newnode = nullptr;
        bool sp = insertRec(root, k, sep, newnode);
        if (sp) {
            Node* nr = new Node(false);
            nr->children.push_back(root);
            nr->keys.push_back(sep);
            nr->children.push_back(newnode);
            root = nr;
        }
        return true;
    }

    bool insertRec(Node* node, const Key& k, Key& sep, Node*& newnode) {
        if (node->leaf) {
            int lo = 0, hi = (int)node->recs.size();
            while (lo < hi) {
                int mid = (lo + hi) / 2;
                Key rk{node->recs[mid].idx, node->recs[mid].val};
                if (keyLess(rk, k)) lo = mid + 1;
                else hi = mid;
            }
            if (lo < (int)node->recs.size() &&
                keyEq(Key{node->recs[lo].idx, node->recs[lo].val}, k)) {
                node->recs[lo].del = false; // revive tombstone
                return false;
            }
            LeafRec lr{k.idx, k.val, false};
            node->recs.insert(node->recs.begin() + lo, lr);
            if ((int)node->recs.size() > LEAF_MAX) {
                int mid = (int)node->recs.size() / 2;
                Node* rn = new Node(true);
                rn->recs.assign(node->recs.begin() + mid, node->recs.end());
                rn->next = node->next;
                node->next = rn;
                node->recs.resize(mid);
                sep = Key{rn->recs[0].idx, rn->recs[0].val};
                newnode = rn;
                return true;
            }
            return false;
        } else {
            int i = childIndex(node, k);
            Key csep;
            Node* cnew = nullptr;
            bool sp = insertRec(node->children[i], k, csep, cnew);
            if (!sp) return false;
            node->children.insert(node->children.begin() + i + 1, cnew);
            node->keys.insert(node->keys.begin() + i, csep);
            if ((int)node->children.size() > INTERNAL_MAX) {
                int C = (int)node->children.size();
                int leftC = C / 2;
                Node* rn = new Node(false);
                sep = node->keys[leftC - 1];
                rn->children.assign(node->children.begin() + leftC, node->children.end());
                rn->keys.assign(node->keys.begin() + leftC, node->keys.end());
                node->children.resize(leftC);
                node->keys.resize(leftC - 1);
                newnode = rn;
                return true;
            }
            return false;
        }
    }

    // Delete: logically mark the entry as deleted (tombstone). No rebalancing,
    // which keeps separators valid (the physical key remains present).
    void deleteKey(const Key& k) {
        Node* cur = root;
        while (!cur->leaf) {
            int i = childIndex(cur, k);
            cur = cur->children[i];
        }
        int lo = 0, hi = (int)cur->recs.size();
        while (lo < hi) {
            int mid = (lo + hi) / 2;
            Key rk{cur->recs[mid].idx, cur->recs[mid].val};
            if (keyLess(rk, k)) lo = mid + 1;
            else hi = mid;
        }
        if (lo < (int)cur->recs.size() &&
            keyEq(Key{cur->recs[lo].idx, cur->recs[lo].val}, k)) {
            cur->recs[lo].del = true;
        }
    }

    // Find all live values for a given index id, in ascending order.
    void findValues(int idx, vector<int>& out) {
        Node* cur = root;
        Key lower{idx, INT_MIN};
        while (!cur->leaf) {
            int j = 0;
            int n = (int)cur->keys.size();
            while (j < n && !keyLess(lower, cur->keys[j])) j++;
            cur = cur->children[j];
        }
        int lo = 0, hi = (int)cur->recs.size();
        while (lo < hi) {
            int mid = (lo + hi) / 2;
            Key rk{cur->recs[mid].idx, cur->recs[mid].val};
            if (keyLess(rk, lower)) lo = mid + 1;
            else hi = mid;
        }
        int pos = lo;
        while (cur) {
            int p = pos;
            bool stop = false;
            int sz = (int)cur->recs.size();
            for (; p < sz; p++) {
                LeafRec& r = cur->recs[p];
                if (r.idx > idx) { stop = true; break; }
                if (!r.del) out.push_back(r.val);
            }
            if (stop) break;
            cur = cur->next;
            pos = 0;
        }
    }

    // Persist all live entries to a file (index string + value).
    void save(const char* path) {
        std::ofstream f(path, std::ios::binary);
        if (!f) return;
        vector<std::pair<const string*, int>> entries;
        Node* leaf = root;
        while (!leaf->leaf) leaf = leaf->children[0];
        while (leaf) {
            for (auto& r : leaf->recs) {
                if (!r.del) entries.emplace_back(idToStr[r.idx], r.val);
            }
            leaf = leaf->next;
        }
        uint32_t n = (uint32_t)entries.size();
        f.write((const char*)&n, 4);
        for (auto& e : entries) {
            const string& s = *e.first;
            uint32_t len = (uint32_t)s.size();
            int32_t v = e.second;
            f.write((const char*)&len, 4);
            f.write(s.data(), len);
            f.write((const char*)&v, 4);
        }
    }

    // Load live entries from a file (if it exists) and insert into the tree.
    void load(const char* path) {
        std::ifstream f(path, std::ios::binary);
        if (!f) return;
        uint32_t n = 0;
        f.read((char*)&n, 4);
        if (!f) return;
        for (uint32_t i = 0; i < n; i++) {
            uint32_t len = 0;
            int32_t v = 0;
            f.read((char*)&len, 4);
            string s(len, '\0');
            if (len > 0) f.read(&s[0], len);
            f.read((char*)&v, 4);
            int id = intern(s);
            insertKey(Key{id, v});
        }
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    const char* dbpath = "bpt.db";

    BPTree tree;
    tree.load(dbpath);

    string out;
    out.reserve(1 << 20);

    int n;
    if (!(std::cin >> n)) {
        tree.save(dbpath);
        std::cout << out;
        return 0;
    }

    string cmd;
    for (int i = 0; i < n; i++) {
        std::cin >> cmd;
        if (cmd == "insert") {
            string idx; int v;
            std::cin >> idx >> v;
            int id = tree.intern(idx);
            tree.insertKey(Key{id, v});
        } else if (cmd == "delete") {
            string idx; int v;
            std::cin >> idx >> v;
            auto it = tree.strToId.find(idx);
            if (it != tree.strToId.end()) {
                tree.deleteKey(Key{it->second, v});
            }
        } else if (cmd == "find") {
            string idx;
            std::cin >> idx;
            auto it = tree.strToId.find(idx);
            if (it == tree.strToId.end()) {
                out += "null\n";
            } else {
                vector<int> vals;
                tree.findValues(it->second, vals);
                if (vals.empty()) {
                    out += "null\n";
                } else {
                    for (size_t j = 0; j < vals.size(); j++) {
                        if (j) out += ' ';
                        out += std::to_string(vals[j]);
                    }
                    out += '\n';
                }
            }
        }
    }

    tree.save(dbpath);
    std::cout << out;
    return 0;
}
