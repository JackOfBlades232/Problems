#pragma once

#include <cstddef>
#include <cstring>
#include <cassert>

template <class T, size_t t_t>
class BTree {
    static_assert(t_t >= 2);

    static constexpr size_t c_min_size = t_t - 1;
    static constexpr size_t c_max_size = 2 * t_t - 1;

    struct key_lookup_res_t {
        size_t id : 63;
        bool exact : 1;
    };

    struct node_t {
        T keys[c_max_size];
        node_t *children[c_max_size + 1] = {};
        size_t size = 0;

        enum class ChildType {
            eLeft,
            eRight,
        };

        void InsertNodeAt(size_t child_id, T key, node_t *child, ChildType child_type) {
            assert(child_id <= size);
            assert(size < c_max_size);

            memmove(&keys[child_id + 1], &keys[child_id],
                    (size - child_id) * sizeof(T));
            keys[child_id] = key;

            if (child_type == ChildType::eRight) {
                memmove(&children[child_id + 2], &children[child_id + 1],
                        (size - child_id) * sizeof(node_t *));
                children[child_id + 1] = child;
            } else { // eLeft
                memmove(&children[child_id + 1], &children[child_id],
                        (size - child_id + 1) * sizeof(node_t *));
                children[child_id] = child;
            }

            ++size;

        }

        void RemoveNodeAt(size_t child_id, ChildType child_type) {
            assert(child_id < size);
            assert(size <= c_max_size); // "negatives" are large cause overflow

            memmove(&keys[child_id], &keys[child_id + 1],
                    (size - child_id - 1) * sizeof(T));
            if (child_type == ChildType::eRight) {
                memmove(&children[child_id + 1], &children[child_id + 2],
                        (size - child_id - 1) * sizeof(node_t *));
            } else { // eLeft
                memmove(&children[child_id], &children[child_id + 1],
                        (size - child_id) * sizeof(node_t *));
            }

            --size;
        }

        T SplitChild(size_t child_id) {
            assert(size < c_max_size);
            assert(child_id <= size);
            assert(children[child_id]);

            node_t *child = children[child_id];
            assert(child->size == c_max_size);

            node_t *l = new node_t{.size = c_min_size};
            InsertNodeAt(child_id, child->keys[c_min_size], l,
                         ChildType::eLeft);
            child->size = c_min_size;

            memcpy(l->keys, child->keys,
                   c_min_size * sizeof(T));
            memcpy(l->children, child->children,
                   (c_min_size + 1) * sizeof(node_t *));
            memcpy(child->keys, &child->keys[t_t],
                   c_min_size * sizeof(T));
            memcpy(child->children, &child->children[t_t],
                   (c_min_size + 1) * sizeof(node_t *));

            return keys[child_id];
        }

        void MergeWith(T mid_key, node_t *right) {
            assert(size == c_min_size);
            assert(right->size == c_min_size);

            keys[c_min_size] = mid_key;

            memcpy(&keys[c_min_size + 1], right->keys,
                   c_min_size * sizeof(T));
            memcpy(&children[c_min_size + 1], right->children,
                   (c_min_size + 1) * sizeof(node_t *));

            size = 2 * c_min_size + 1;
        }
    } *m_root = nullptr;

public:
    BTree() = default;
    BTree(const BTree &other) = delete;
    BTree(BTree &&other) : m_root(other.m_root) { other.m_root = nullptr; }
    BTree& operator=(const BTree &other) = delete;
    BTree& operator=(BTree &&other) {
        Destruct(m_root);
        m_root = other.m_root;
        other.m_root = nullptr;
    }
    ~BTree() { Destruct(m_root); }

    bool Search(T key) const {
        for (node_t *node = m_root; node;) {
            auto [child_id, exact] = FindKeyInNode(*node, key);
            if (exact)
                return true;
            node = node->children[child_id];
        }

        return false;
    }

    void Add(T key) {
        if (!m_root) {
            m_root = new node_t{.size = 1};
            m_root->keys[0] = key;
            return;
        }

        node_t *parent = nullptr;
        size_t insert_id = 0;
        for (node_t *node = m_root; node;) {
            if (node && node->size == c_max_size) {
                if (!parent) {
                    m_root = parent = new node_t{};
                    parent->children[0] = node;
                }

                T new_key = parent->SplitChild(insert_id);
                if (new_key == key)
                    return;
                node = new_key > key ? parent->children[insert_id]
                                     : parent->children[insert_id + 1];
            }

            auto [child_id, exact] = FindKeyInNode(*node, key);
            if (exact)
                return;

            insert_id = child_id;

            parent = node;
            node = node->children[child_id];
        }

        parent->InsertNodeAt(insert_id, key, nullptr, node_t::ChildType::eRight);
    }

    void Remove(T key) {
        enum class State {
            eSearching,
            eRemovingExact,
            eRemovingTopmost,
            eRemovingBottommost,
        } state = State::eSearching;

        node_t *parent = nullptr;
        key_lookup_res_t lookup_res = {};
        auto &[child_id, exact] = lookup_res;
        T *repl = nullptr;
        for (node_t *node = m_root; node;) {
            switch (state) {
            case State::eSearching: 
                lookup_res = FindKeyInNode(*node, key);
                break;
            case State::eRemovingExact: 
                lookup_res = {c_min_size, true};
                break;
            case State::eRemovingTopmost: 
                lookup_res = {node->size, false};
                break;
            case State::eRemovingBottommost: 
                lookup_res = {0, false};
                break;
            }

            parent = node;
            node = node->children[child_id];

            if (node) {
                if (exact) {
                    node_t *neighbour = parent->children[child_id + 1];
                    if (node->size >= t_t) {
                        repl = &parent->keys[child_id];
                        state = State::eRemovingTopmost;
                    } else if (neighbour->size >= t_t) {
                        repl = &parent->keys[child_id];
                        state = State::eRemovingBottommost;
                        node = neighbour;
                    } else {
                        node->MergeWith(key, neighbour);
                        parent->RemoveNodeAt(child_id, node_t::ChildType::eRight);
                        state = State::eRemovingExact;
                    }
                } else if (node->size == c_min_size) {
                    size_t neighbour_id =
                        child_id == parent->size ? child_id - 1 : child_id + 1;
                    node_t *neighbour = parent->children[neighbour_id];
                    size_t lid = child_id < neighbour_id ? child_id : neighbour_id;
                    size_t rid = child_id < neighbour_id ? neighbour_id : child_id;
                    node_t *l = parent->children[lid];
                    node_t *r = parent->children[rid];

                    if (neighbour->size == c_min_size) {
                        l->MergeWith(parent->keys[lid], r);
                        parent->RemoveNodeAt(lid, node_t::ChildType::eRight);
                        node = l;
                    } else {
                        if (neighbour == l) {
                          r->InsertNodeAt(0, parent->keys[lid],
                                          l->children[l->size],
                                          node_t::ChildType::eLeft);
                          parent->keys[lid] = l->keys[l->size - 1];
                          l->RemoveNodeAt(l->size - 1, node_t::ChildType::eRight);
                        } else {
                          l->InsertNodeAt(l->size, parent->keys[lid],
                                          r->children[0],
                                          node_t::ChildType::eRight);
                          parent->keys[lid] = r->keys[0];
                          r->RemoveNodeAt(0, node_t::ChildType::eLeft);
                        }
                    }
                }
            }

            if (parent->size == 0) {
                assert(parent == m_root);
                m_root = parent->children[0];
                delete parent;
            }
        }

        if (repl) {
            size_t remove_id = child_id == 0 ? 0 : child_id - 1;
            *repl = parent->keys[remove_id];
            parent->RemoveNodeAt(remove_id, child_id == 0
                                                ? node_t::ChildType::eLeft
                                                : node_t::ChildType::eRight);
        } else if (exact)
          parent->RemoveNodeAt(child_id, node_t::ChildType::eRight);
    }

private:
    key_lookup_res_t FindKeyInNode(const node_t &node, T key) const {
        // @TODO: bin search it t is large enough
        size_t child_id = 0;
        for (; child_id < node.size; ++child_id) {
            if (node.keys[child_id] == key)
                return {child_id, true};
            if (node.keys[child_id] > key &&
                (child_id == 0 || node.keys[child_id - 1] < key))
            {
                break;
            }
        }

        return {child_id, false};
    }

    void Destruct(node_t *root) {
        if (!root)
            return;
        for (size_t i = 0; i < root->size; ++i)
            Destruct(root->children[i]);
        delete root;
    }
};
