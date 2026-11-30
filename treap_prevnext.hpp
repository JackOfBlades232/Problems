#pragma once

#include <cstdlib>
#include <ctime>
#include <optional>

#define SZ(node_) ((node_) ? (node_)->sz : 0)

template <typename T>
class Treap {
    struct TreapNode {
        T key;
        TreapNode *left = nullptr, *right = nullptr, *parent = nullptr;
        TreapNode *prev = nullptr, *next = nullptr;
        int sz = 1;
        float priority = 0.f;

        TreapNode *RotateLeft() {
            if (!right)
                return nullptr;
            right->parent = parent;
            if (parent) {
                if (this == parent->right)
                    parent->right = right;
                else
                    parent->left = right;
            }
            parent = right;
            TreapNode *tmp = right->left;
            right->left = this;
            right = tmp;
            if (tmp)
                tmp->parent = this;
            sz = SZ(left) + SZ(right) + 1;
            if (parent)
                parent->sz = SZ(parent->left) + SZ(parent->right) + 1;
            return parent;
        }

        TreapNode *RotateRight() {
            if (!left)
                return nullptr;
            left->parent = parent;
            if (parent) {
                if (this == parent->right)
                    parent->right = left;
                else
                    parent->left = left;
            }
            parent = left;
            TreapNode *tmp = left->right;
            left->right = this;
            left = tmp;
            if (tmp)
                tmp->parent = this;
            sz = SZ(left) + SZ(right) + 1;
            if (parent)
                parent->sz = SZ(parent->left) + SZ(parent->right) + 1;
            return parent;
        }
    } *m_root = nullptr;

public:
    Treap() = default;
    Treap(const Treap &other) = delete;
    Treap(Treap &&other) : m_root(other.m_root) { other.m_root = nullptr; }
    Treap& operator=(const Treap &other) = delete;
    Treap& operator=(Treap &&other) {
        Destruct(m_root);
        m_root = other.m_root;
        other.m_root = nullptr;
    }
    ~Treap() { Destruct(m_root); }

    bool Search(const T &key) {
        TreapNode **nodep = SearchPtr(key, nullptr);
        return *nodep != nullptr;
    }
    void Add(const T &key) {
        TreapNode *parent;
        TreapNode **nodep = SearchPtr(key, &parent);
        if (*nodep)
            return;

        TreapNode *new_node = new TreapNode{key};
        new_node->parent = parent;
        new_node->priority = Randf();
        *nodep = new_node;

        if (new_node->parent) {
            if (new_node == new_node->parent->left) {
                new_node->next = new_node->parent;
                if (new_node->parent->prev) {
                    new_node->parent->prev->next = new_node;
                    new_node->prev = new_node->parent->prev;
                }
                new_node->parent->prev = new_node;
            } else {
                new_node->prev = new_node->parent;
                if (new_node->parent->next) {
                    new_node->parent->next->prev = new_node;
                    new_node->next = new_node->parent->next;
                }
                new_node->parent->next = new_node;
            }
        }

        // First, dumb way
        for (TreapNode *node = new_node->parent; node; node = node->parent)
            ++node->sz;

        MoveNodeUp(new_node);
    }
    void Remove(const T &key) {
        TreapNode *parent;
        TreapNode **nodep = SearchPtr(key, &parent);
        if (!*nodep)
            return;

        TreapNode *node = *nodep;
        MoveNodeDown(node);
        parent = node->parent;

        if (node->prev)
            node->prev->next = node->next;
        if (node->next)
            node->next->prev = node->prev;

        if (!parent)
            m_root = nullptr;
        else if (parent->left == node)
            parent->left = nullptr;
        else
            parent->right = nullptr;

        delete node;

        // First, dumb way
        for (; parent; parent = parent->parent)
            --parent->sz;
    }
    std::optional<T> Prev(const T &key) {
        TreapNode *parent;
        TreapNode **nodep = SearchPtr(key, &parent);
        if (!(*nodep)) {
            if (!parent)
                return std::nullopt;
            else if (nodep == &parent->right)
                return parent->key;
            else if (parent->prev)
                return parent->prev->key;
            else
                return std::nullopt;
        } else if (!(*nodep)->prev)
            return std::nullopt;
        return (*nodep)->prev->key;
    }
    std::optional<T> Next(const T &key) {
        TreapNode *parent;
        TreapNode **nodep = SearchPtr(key, &parent);
        if (!(*nodep)) {
            if (!parent)
                return std::nullopt;
            else if (nodep == &parent->left)
                return parent->key;
            else if (parent->next)
                return parent->next->key;
            else
                return std::nullopt;
        } else if (!(*nodep)->next)
            return std::nullopt;
        return (*nodep)->next->key;
    }
    std::optional<T> Kth(int k) {
        if (SZ(m_root) < k)
            return std::nullopt;
        TreapNode *node = m_root;
        int base = 0;
        while (node) {
            if (SZ(node->left) + base >= k)
                node = node->left;
            else if (SZ(node->left) + base + 1 == k)
                return node->key;
            else {
                base += SZ(node->left) + 1;
                node = node->right;
            }
        }
        return std::nullopt;
    }

private:
    TreapNode **SearchPtr(const T &key, TreapNode **parent_out) {
        TreapNode **nodep = &m_root;
        if (parent_out)
            *parent_out = nullptr;
        while (*nodep) {
            if ((*nodep)->key == key)
                break;
            if (parent_out) *parent_out = *nodep;
            nodep = key < (*nodep)->key ? &((*nodep)->left) : &((*nodep)->right);
        }
        return nodep;
    }

    void MoveNodeUp(TreapNode *node) {
        if (!node)
            return;
        while (node->parent && node->parent->priority > node->priority) {
            TreapNode *base;
            if (node == node->parent->right)
                base = node->parent->RotateLeft();
            else
                base = node->parent->RotateRight();
            if (!base->parent)
                m_root = base;
        }
    }

    void MoveNodeDown(TreapNode *node) {
        if (!node)
            return;
        while (node->left || node->right) {
            TreapNode *base;
            if (NodeIsLighter(node->right, node->left))
                base = node->RotateLeft();
            else
                base = node->RotateRight();
            if (!base->parent)
                m_root = base;
        }
    }

    void Destruct(TreapNode *root) {
        if (!root)
            return;
        Destruct(root->left);
        Destruct(root->right);
        delete root;
    }

    static float Randf() { return (float)rand() / (float)RAND_MAX; }
    static bool NodeIsLighter(TreapNode *node1, TreapNode *node2) {
        return node1 && (!node2 || node1->priority < node2->priority);
    }
};
