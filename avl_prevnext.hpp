#pragma once

#include <optional>

#define SZ(node_) ((node_) ? (node_)->sz : 0)

#define MAX(_a, _b) (_a > _b ? _a : _b)
#define ABS(_a) (_a >= 0 ? _a : -_a)
#define H(_node) (_node ? _node->height : 0)

template <typename T>
class AVLTree {
private:
    struct Node {
        T key;
        Node *left = nullptr, *right = nullptr, *parent = nullptr;
        Node *prev = nullptr, *next = nullptr;
        int sz = 1;
        int height = 1;

        int Disbalance() const { return H(right) - H(left); }
        void RecalculateHeight() { height = MAX(H(right), H(left)) + 1; }
        void RecalculateSize() { sz = SZ(left) + SZ(right) + 1; }
        Node *RotateLeft() {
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
            Node *tmp = right->left;
            right->left = this;
            right = tmp;
            if (tmp)
                tmp->parent = this;
            RecalculateHeight();
            RecalculateSize();
            parent->RecalculateHeight();
            parent->RecalculateSize();
            return parent;
        }
        Node *RotateRight() {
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
            Node *tmp = left->right;
            left->right = this;
            left = tmp;
            if (tmp)
                tmp->parent = this;
            RecalculateHeight();
            RecalculateSize();
            parent->RecalculateHeight();
            parent->RecalculateSize();
            return parent;
        }
        Node *RotateRightLeft() {
            if (!right || !right->left)
                return nullptr;
            right->RotateRight();
            return RotateLeft();
        }
        Node *RotateLeftRight() {
            if (!left || !left->right)
                return nullptr;
            left->RotateLeft();
            return RotateRight();
        }
    } *m_root = nullptr;

public:
    AVLTree() = default;
    AVLTree(const AVLTree &other) = delete;
    AVLTree(AVLTree &&other) : m_root(other.m_root) { other.m_root = nullptr; }
    AVLTree& operator=(const AVLTree &other) = delete;
    AVLTree& operator=(AVLTree &&other) {
        Destruct(m_root);
        m_root = other.m_root;
        other.m_root = nullptr;
    }
    ~AVLTree() { Destruct(m_root); }

    bool Search(const T &key) {
        Node **nodep = SearchPtr(key, nullptr);
        return *nodep != nullptr;
    }

    void Add(const T &key) {
        Node *parent;
        Node **nodep = SearchPtr(key, &parent);
        if (*nodep)
            return;

        Node *new_node = new Node{key};
        new_node->parent = parent;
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
        for (Node *node = new_node->parent; node; node = node->parent)
            ++node->sz;

        Rebalance(parent);
    }

    void Remove(const T &key) {
        Node *parent;
        Node **nodep = SearchPtr(key, &parent);
        if (!*nodep)
            return;

        if ((*nodep)->prev)
            (*nodep)->prev->next = (*nodep)->next;
        if ((*nodep)->next)
            (*nodep)->next->prev = (*nodep)->prev;

        if (!(*nodep)->right || !(*nodep)->left)
            RemoveOneChild(nodep);
        else {
            Node *node = *nodep;
            Node *repl = node->right;
            while (repl->left)
                repl = repl->left;

            node->key = repl->key;
            node = repl;
            parent = node->parent;
            nodep = node == parent->right ? &parent->right : &parent->left;

            RemoveOneChild(nodep);
        }

        Rebalance(parent);
    }
    std::optional<T> Prev(const T &key) {
        Node *parent;
        Node **nodep = SearchPtr(key, &parent);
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
        Node *parent;
        Node **nodep = SearchPtr(key, &parent);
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
        Node *node = m_root;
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
    Node **SearchPtr(const T &key, Node **parent_out) {
        Node **nodep = &m_root;
        if (parent_out) *parent_out = nullptr;
        while (*nodep) {
            if ((*nodep)->key == key)
                break;
            if (parent_out) *parent_out = *nodep;
            nodep = key < (*nodep)->key ? &((*nodep)->left) : &((*nodep)->right);
        }
        return nodep;
    }
    void RemoveOneChild(Node **nodep) {
        Node *node = *nodep;
        Node *next = node->right ? node->right : node->left;
        if (next) {
            if (node->parent)
                next->parent = node->parent;
            else
                m_root = next;
        }
        *nodep = next;
        Node *parent = node->parent;
        delete node;

        // First, dumb way
        for (; parent; parent = parent->parent)
            --parent->sz;
    }
    void Rebalance(Node *base) {
        if (!base)
            return;
        int prev_height = base->height;
        Node *grandparent = base->parent;
        base->RecalculateHeight();
        int disbalance = base->Disbalance();
        if (ABS(disbalance) > 1) {
            Node *new_base;
            if (disbalance > 0) {
                if (base->right->Disbalance() < 0)
                    new_base = base->RotateRightLeft();
                else
                    new_base = base->RotateLeft();
            }
            else {
                if (base->left->Disbalance() > 0)
                    new_base = base->RotateLeftRight();
                else
                    new_base = base->RotateRight();
            }
            if (new_base && !new_base->parent)
                m_root = new_base;
        } 
        if (prev_height == base->height)
            return;
        Rebalance(grandparent);
    }

    void Destruct(Node *root) {
        if (!root)
            return;
        Destruct(root->left);
        Destruct(root->right);
        delete root;
    }
};
