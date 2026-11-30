#if VALIDATE
#include <set>
#else
#define NDEBUG
#endif

#include <cassert>
#include <csignal>
#include <cstddef>
#include <cstdint>
#include <cstring>

#include <iostream>

template <class T, size_t t_t>
class BTree {
    static_assert(t_t >= 3);

    static constexpr size_t c_min_cnt = t_t - 1;
    static constexpr size_t c_max_cnt = 2 * t_t - 1;

    struct key_search_res_t {
        uint32_t id;
        bool found;
    };
    
    struct node_t {
        T keys[c_max_cnt] = {};
        node_t *children[c_max_cnt + 1] = {};
        uint32_t cnt : 31 = 0;
        bool is_leaf : 1 = false;
        uint64_t subtree_size = 0;
    } *m_root = nullptr;

public:
    BTree() = default;
    BTree(const BTree &other) = delete;
    BTree(BTree &&other) : m_root{other.m_root} { other.m_root = nullptr; }
    BTree& operator=(const BTree &other) = delete;
    BTree& operator=(BTree &&other) {
        Destruct(m_root);
        m_root = other.m_root;
        other.m_root = nullptr;
    }
    ~BTree() { Destruct(m_root); }

    uint64_t Order(T key) const {
        node_t *node = m_root;
        uint64_t ord = 0;
        while (node) {
            uint32_t i;
            for (i = 0; i < node->cnt; ++i) {
                auto sz = node->is_leaf ? 0 : node->children[i]->subtree_size;
                if (key < node->keys[i])
                    break;
                else if (key == node->keys[i])
                    return ord + sz;
                else
                    ord += sz + 1;
            }
            node = node->children[i];
        }
        return ord;
    }

    void Insert(T key) {
        if (!m_root) {
            m_root = new node_t{};
            m_root->cnt = 1;
            m_root->is_leaf = true;
            m_root->subtree_size = 1;
            m_root->keys[0] = key;
            return;
        }

        node_t *node = m_root;
        node_t *parent = nullptr;
        uint32_t id_in_parent = 0;
        while (node) {
            assert(node->cnt <= c_max_cnt);
            if (node->cnt == c_max_cnt) {
                T midkey = SplitChild(node, parent, id_in_parent);
                if (node == m_root)
                    m_root = parent;
                if (key == midkey)
                    return;
                else if (key > midkey)
                    ++id_in_parent;
                node = parent->children[id_in_parent];
            }

            key_search_res_t res = FindKeyInNode(node, key);
            if (res.found)
                return;
            id_in_parent = res.id;
            parent = node;
            node = node->is_leaf ? nullptr : node->children[id_in_parent];
        }

        InsertKey(parent, key, id_in_parent);
    }

private:
    void Destruct(node_t *root) {
        if (!root)
            return;

        delete root;
    }

    void InsertKey(node_t *node, T key, uint32_t chid) {
        assert(node);
        assert(node->is_leaf);
        memmove(&node->keys[chid + 1], &node->keys[chid],
                (node->cnt - chid) * sizeof(T));
        node->keys[chid] = key;
        ++node->cnt;

        Recalculate(m_root, key);
    }

    static T SplitChild(node_t *node, node_t *&parent, uint32_t chid) {
        assert(node);
        assert(node->cnt == c_max_cnt);
        assert(!parent || (parent->cnt >= chid && parent->children[chid] == node));

        // @TODO: less allocations
        node_t *l = new node_t{};
        node_t *r = new node_t{};
        l->is_leaf = r->is_leaf = node->is_leaf;
        l->cnt = r->cnt = c_min_cnt;
        
        memcpy(l->keys, node->keys,
               c_min_cnt * sizeof(T));
        memcpy(l->children, node->children,
               (c_min_cnt + 1) * sizeof(node_t *));
        memcpy(r->keys, &node->keys[c_min_cnt + 1],
               c_min_cnt * sizeof(T));
        memcpy(r->children, &node->children[c_min_cnt + 1],
               (c_min_cnt + 1) * sizeof(node_t *));

        T midkey = node->keys[c_min_cnt];
        delete node;

        if (!parent) {
            parent = new node_t{};
            parent->cnt = 1;
            parent->is_leaf = false;
            parent->keys[0] = midkey;
        } else {
            memmove(&parent->keys[chid + 1], &parent->keys[chid],
                    (parent->cnt - chid) * sizeof(T));
            memmove(&parent->children[chid + 2], &parent->children[chid + 1],
                    (parent->cnt - chid) * sizeof(node_t *));
            parent->keys[chid] = midkey;
            ++parent->cnt;
        }

        parent->children[chid] = l;
        parent->children[chid + 1] = r;

        // @TODO: pull out
        l->subtree_size = l->cnt;
        r->subtree_size = r->cnt;
        if (!l->is_leaf) {
            assert(!r->is_leaf);
            for (uint32_t i = 0; i <= l->cnt; ++i)
                l->subtree_size += l->children[i]->subtree_size;
            for (uint32_t i = 0; i <= r->cnt; ++i)
                r->subtree_size += r->children[i]->subtree_size;
        } else
            assert(r->is_leaf);

        return midkey;
    }

    static key_search_res_t FindKeyInNode(node_t *n, T key) {
        // @TODO: tweak, maybe rt switch on count
        uint32_t i;
        if constexpr (t_t >= 8) {
            uint32_t l = 0, r = n->cnt;
            while (r > l) {
                uint32_t m = (l + r) / 2;
                T nkey = n->keys[m];
                if (key < nkey)
                    r = m;
                else if (nkey == key)
                    return {m, true};
                else
                    l = m + 1;
            }
            i = l;
        } else {
            for (i = 0; i < n->cnt; ++i) {
                T nkey = n->keys[i];
                if (key < nkey)
                    break;
                else if (key == nkey)
                    return {i, true};
            }
        }
        return {i, false};
    }

    static void Recalculate(node_t *n, T key) {
        if (!n->is_leaf) {
            key_search_res_t res = FindKeyInNode(n, key);
            assert(!res.found);
            Recalculate(n->children[res.id], key);
        }
        n->subtree_size = n->cnt;
        if (!n->is_leaf) {
            for (uint32_t i = 0; i <= n->cnt; ++i)
                n->subtree_size += n->children[i]->subtree_size;
        }
    };
};

using IntType = int32_t;
using Storage = BTree<IntType, 16>;

int main()
{
    int n;
    std::cin >> n;
    int *mem = new int[3 * n];
    int *arr = mem;
    int *left_inv_counts = mem + n;
    int *right_inv_counts = mem + 2 * n;

    for (int i = 0; i < n; ++i)
        std::cin >> arr[i];
    
    Storage left_tree{}, right_tree{};

    for (int i = 0; i < n; ++i) {
        left_tree.Insert(arr[i]);
        left_inv_counts[i] = i - left_tree.Order(arr[i]);
    }
    for (int i = n - 1; i >= 0; --i) {
        right_tree.Insert(arr[i]);
        right_inv_counts[i] = right_tree.Order(arr[i]);
    }

    int64_t total_count = 0;
    for (int i = 0; i < n; ++i)
        total_count += (int64_t)(left_inv_counts[i] * right_inv_counts[i]);

    delete[] mem;

    std::cout << total_count << std::endl;
}
