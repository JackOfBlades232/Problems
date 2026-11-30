#include <cassert>
#include <csignal>
#include <cstddef>
#include <cstdint>
#include <cstring>

#include <limits>
#include <utility>
#include <optional>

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

    bool Search(T key) const { 
        node_t *node = m_root;
        while (node) {
            key_search_res_t res = FindKeyInNode(node, key);
            if (res.found)
                return true;
            node = node->is_leaf ? nullptr : node->children[res.id];
        }
        return false;
    }

    std::optional<T> Prev(T key) const { 
        node_t *node = m_root;
        node_t *last_nonbegin_node = nullptr;
        uint32_t last_nonbegin_id = 0;
        while (node) {
            key_search_res_t res = FindKeyInNode(node, key);
            if (res.id > 0) {
                last_nonbegin_node = node;
                last_nonbegin_id = res.id - 1;
            }

            if (res.found) {
                if (node->is_leaf)
                    break;

                node_t *n = node->children[res.id];
                while (!n->is_leaf)
                    n = n->children[n->cnt];
                return n->keys[n->cnt - 1];
            }
            node = node->children[res.id];
        }
        if (!last_nonbegin_node)
            return std::nullopt;
        else
            return last_nonbegin_node->keys[last_nonbegin_id];
    }

    std::optional<T> Next(T key) const { 
        node_t *node = m_root;
        node_t *last_nonend_node = nullptr;
        uint32_t last_nonend_id = 0;
        while (node) {
            key_search_res_t res = FindKeyInNode(node, key);

            bool is_nonend;
            if (!node->is_leaf || !res.found)
                is_nonend = res.id < node->cnt;
            else
                is_nonend = node->cnt > 0 && res.id < node->cnt - 1;

            if (is_nonend) {
                last_nonend_node = node;
                last_nonend_id = res.id;
            }

            if (res.found) {
                if (node->is_leaf) {
                    if (last_nonend_node == node)
                        ++last_nonend_id;
                    break;
                }

                node_t *n = node->children[res.id + 1];
                while (!n->is_leaf)
                    n = n->children[0];
                return n->keys[0];
            }
            node = node->children[res.id];
        }
        if (!last_nonend_node)
            return std::nullopt;
        else
            return last_nonend_node->keys[last_nonend_id];
    }

    std::optional<T> Kth(uint32_t k) const {
        node_t *node = m_root;
        while (node) {
            for (uint32_t i = 0; i <= node->cnt; ++i) {
                auto sz = node->is_leaf ? 0 : node->children[i]->subtree_size;
                if (sz >= k) {
                    node = node->children[i];
                    break;
                } else if (i == node->cnt)
                    return std::nullopt;
                else if (k == sz + 1)
                    return node->keys[i];
                else
                    k -= sz + 1; 
            }
        }

        return std::nullopt;
    }

    std::optional<T> KthMax(uint32_t k) const {
        node_t *node = m_root;
        while (node) {
            for (int32_t i = node->cnt; i >= 0; --i) {
                auto sz = node->is_leaf ? 0 : node->children[i]->subtree_size;
                if (sz >= k) {
                    node = node->children[i];
                    break;
                } else if (i == 0)
                    return std::nullopt;
                else if (k == sz + 1)
                    return node->keys[i - 1];
                else
                    k -= sz + 1; 
            }
        }

        return std::nullopt;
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

    void Remove(T key) {
        if (!m_root)
            return;

        enum state_t {
            e_st_search,
            e_st_remove_largest,
            e_st_remove_smallest,
            e_st_remove_exact,
        } state = e_st_search;

        node_t *node = m_root;
        node_t *parent = nullptr;
        T *repl = nullptr;
        uint32_t id_in_parent = 0;
        while (node) {
            assert(node == m_root || node->cnt >= c_min_cnt);

            key_search_res_t res = {};
            switch (state) {
            case e_st_search:
                res = FindKeyInNode(node, key);
                break;
            case e_st_remove_largest:
                res = {node->is_leaf ? uint32_t(node->cnt - 1) : node->cnt, false};
                break;
            case e_st_remove_smallest:
                res = {0, false};
                break;
            case e_st_remove_exact:
                res = {c_min_cnt, true};
                break;
            }

            id_in_parent = res.id;

            if (node->is_leaf) {
                if (res.found || repl)
                    goto advance_loop;
                else
                    return;
            }

            if (res.found) {
                node_t *l = node->children[res.id];
                node_t *r = node->children[res.id + 1];
                if (l->cnt > c_min_cnt) {
                    repl = &node->keys[res.id];
                    state = e_st_remove_largest;
                } else if (r->cnt > c_min_cnt) {
                    repl = &node->keys[res.id];
                    id_in_parent = res.id + 1;
                    state = e_st_remove_smallest;
                } else {
                    bool was_root = node == m_root;
                    MergeChildren(node, res.id);
                    if (was_root && m_root != node) {
                        m_root = node;
                        parent = nullptr;
                        continue;
                    }
                    state = e_st_remove_exact;
                }
            } else {
                node_t *ch = node->children[res.id];

                if (ch->cnt == c_min_cnt) {
                    node_t *prev = res.id == 0 ? nullptr : node->children[res.id - 1];
                    node_t *next = res.id == node->cnt ? nullptr : node->children[res.id + 1];

                    if (prev && prev->cnt > c_min_cnt) {
                        // @TODO: pull out
                        node_t *moved_child = prev->children[prev->cnt];
                        uint64_t delta_size = 1 + (prev->is_leaf ? 0 : moved_child->subtree_size);
                        memmove(&ch->keys[1], ch->keys, ch->cnt * sizeof(T));
                        memmove(&ch->children[1], ch->children, (ch->cnt + 1) * sizeof(node_t *));
                        ch->keys[0] = std::exchange(node->keys[res.id - 1], prev->keys[prev->cnt - 1]);
                        ch->children[0] = prev->children[prev->cnt];
                        --prev->cnt;
                        ++ch->cnt;
                        prev->subtree_size -= delta_size;
                        ch->subtree_size += delta_size;
                    } else if (next && next->cnt > c_min_cnt) {
                        // @TODO: pull out
                        node_t *moved_child = next->children[0];
                        uint64_t delta_size = 1 + (next->is_leaf ? 0 : moved_child->subtree_size);
                        ch->keys[ch->cnt] = std::exchange(node->keys[res.id], next->keys[0]);
                        ch->children[ch->cnt + 1] = next->children[0];
                        memmove(next->keys, &next->keys[1], (next->cnt - 1) * sizeof(T));
                        memmove(next->children, &next->children[1], next->cnt * sizeof(node_t *));
                        --next->cnt;
                        ++ch->cnt;
                        next->subtree_size -= delta_size;
                        ch->subtree_size += delta_size;
                    } else {
                        uint32_t lchid = prev ? res.id - 1 : 0;
                        bool was_root = node == m_root;
                        MergeChildren(node, lchid);
                        if (was_root && m_root != node) {
                            m_root = node;
                            parent = nullptr;
                            continue;
                        }
                        id_in_parent = lchid;
                    }
                }
            }

        advance_loop:
            parent = node;
            node = node->is_leaf ? nullptr : node->children[id_in_parent];
        }

        if (repl)
            *repl = std::exchange(parent->keys[id_in_parent], key);
        RemoveKey(parent, id_in_parent);
        if (parent->is_leaf && parent->cnt == 0) {
            assert(m_root == parent);
            delete std::exchange(m_root, nullptr);
        }
    }

    template <class TCont>
    void Validate(const TCont *existing_container,
                  const TCont *deleted_container) const {

        // Verify tree invariants
        if (!m_root)
            goto verify_elements;

        {
            std::optional<int> discovered_depth{};
            auto verify_node = [&](const auto &self, node_t *node, T min_bound,
                                   T max_bound, int depth, bool is_root) -> uint32_t {
                assert(node);
                if (!is_root) {
                    assert(node->cnt >= c_min_cnt);
                    assert(node->cnt <= c_max_cnt);
                }
                if (node->is_leaf) {
                    if (!discovered_depth.has_value())
                        discovered_depth.emplace(depth);
                    else
                        assert(discovered_depth.value() == depth);
                    for (uint32_t i = 0; i <= c_max_cnt; ++i)
                        assert(!node->children[i]);
                }

                if (node->cnt > 0) {
                    assert(node->keys[0] > min_bound);
                    assert(node->keys[node->cnt - 1] < max_bound);
                    for (uint32_t i = 1; i < node->cnt; ++i)
                        assert(node->keys[i - 1] < node->keys[i]);
                }

                uint32_t size = node->cnt;

                if (!node->is_leaf) {
                    if (node->cnt > 0) {
                        size += self(self, node->children[0], 
                                     min_bound, node->keys[0], 
                                     depth + 1, false);
                        size += self(self, node->children[node->cnt],
                                     node->keys[node->cnt - 1], max_bound,
                                     depth + 1, false);
                        for (uint32_t i = 1; i < node->cnt; ++i) {
                            size += self(self, node->children[i],
                                         node->keys[i - 1], node->keys[i],
                                         depth + 1, false);
                        }
                    } else {
                        size += self(self, node->children[0],
                                     min_bound, max_bound,
                                     depth + 1, false);
                    }
                }

                assert(size == node->subtree_size);
                return size;
            };

            verify_node(verify_node, m_root,
                        std::numeric_limits<T>::min(),
                        std::numeric_limits<T>::max(),
                        0, true);
        }

    verify_elements:
        // Verify elements with reference associative container
        if (existing_container) {
            assert(deleted_container);
            for (T key : *existing_container)
                assert(Search(key));
            for (T key : *deleted_container)
                assert(!Search(key));
        }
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

    void RemoveKey(node_t *node, uint32_t chid) {
        assert(node);
        assert(node->is_leaf);
        T rem_key = node->keys[chid];
        memmove(&node->keys[chid], &node->keys[chid + 1],
                (node->cnt - chid - 1) * sizeof(T));
        --node->cnt;

        Recalculate(m_root, node->cnt == 0 ? rem_key : node->keys[0]);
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

    static void MergeChildren(node_t *&parent, uint32_t lchid) {
        assert(parent);
        assert(!parent->is_leaf);
        assert(lchid < parent->cnt);
        uint32_t rchid = lchid + 1;
        node_t *l = parent->children[lchid];
        node_t *r = parent->children[rchid];

        assert(l->is_leaf == r->is_leaf);
        assert(l->cnt == c_min_cnt);
        assert(r->cnt == c_min_cnt);

        // @TODO: no allocations
        node_t *combined = new node_t{};
        combined->is_leaf = l->is_leaf;
        combined->cnt = c_max_cnt;

        memcpy(combined->keys, l->keys,
               c_min_cnt * sizeof(T));
        memcpy(combined->children, l->children,
               (c_min_cnt + 1) * sizeof(node_t *));
        memcpy(&combined->keys[c_min_cnt + 1], r->keys,
               c_min_cnt * sizeof(T));
        memcpy(&combined->children[c_min_cnt + 1], r->children,
               (c_min_cnt + 1) * sizeof(node_t *));
        combined->keys[c_min_cnt] = parent->keys[lchid];

        delete l;
        delete r;

        if (parent->cnt == 1)
            delete std::exchange(parent, combined); 
        else {
            memmove(&parent->keys[lchid], &parent->keys[lchid + 1],
                    (parent->cnt - lchid - 1) * sizeof(T));
            memmove(&parent->children[lchid + 1], &parent->children[lchid + 2],
                    (parent->cnt - lchid - 1) * sizeof(node_t *));
            parent->children[lchid] = combined;
            --parent->cnt;
        }

        combined->subtree_size = combined->cnt;
        if (!combined->is_leaf) {
            for (uint32_t i = 0; i <= combined->cnt; ++i)
                combined->subtree_size += combined->children[i]->subtree_size;
        }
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

