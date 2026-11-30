#pragma once

#define MAX(a_, b_) ((a_) > (b_) ? (a_) : (b_))
#define ABS(a_) ((a_) >= 0 ? (a_) : -(a_))
#define H(node_) ((node_) ? (node_)->height : 0)
#define SZ(node_) ((node_) ? (node_)->size : 0)

template <typename T>
class AVLTree {
private:
    struct Node {
        T key;
        Node *left = nullptr, *right = nullptr, *parent = nullptr;
        int height = 1;
        int size = 1;

        int Disbalance() const { return H(right) - H(left); }
        void RecalculateHeight() { height = MAX(H(right), H(left)) + 1; }
        void RecalculateSize() { size = SZ(left) + SZ(right) + 1; }
        void RecalculateStats() {
            RecalculateHeight();
            RecalculateSize();
        }

        Node *RotateLeft() {
            if (!right)
                return nullptr;
            Node *new_base = right;
            right = new_base->left;
            if (right)
                right->parent = this;
            new_base->left = this;
            if (parent)
                (this == parent->left ? parent->left : parent->right) = new_base;
            new_base->parent = parent;
            parent = new_base;
            RecalculateStats();
            parent->RecalculateStats();
            return parent;
        }

        Node *RotateRight() {
            if (!left)
                return nullptr;
            Node *new_base = left;
            left = new_base->right;
            if (left)
                left->parent = this;
            new_base->right = this;
            if (parent)
                (this == parent->left ? parent->left : parent->right) = new_base;
            new_base->parent = parent;
            parent = new_base;
            RecalculateStats();
            parent->RecalculateStats();
            return parent;
        }

        Node *RotateRightLeft() {
            if (!right || !right->left)
                return nullptr;
            right->RotateRight();
            RotateLeft();
            return parent;
        }

        Node *RotateLeftRight() {
            if (!left || !left->right)
                return nullptr;
            left->RotateLeft();
            RotateRight();
            return parent;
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

    bool Search(T key) {
        for (Node *node = m_root; node;
             node = node->key > key ? node->left : node->right)
        {
            if (node->key == key)
                return true;
        }

        return false;
    }

    void Add(T key) {
        Node *parent = nullptr;
        for (Node *node = m_root; node;
             parent = node, node = node->key > key ? node->left : node->right)
        {
            if (node->key == key)
                return;
        }

        Node *new_node = new Node{key};
        new_node->parent = parent;
        if (parent)
            (parent->key > key ? parent->left : parent->right) = new_node;
        else
            m_root = new_node;

        Rebalance(parent);
    }

    void Remove(T key) {
        Node *node;
        for (node = m_root; node;
             node = node->key > key ? node->left : node->right)
        {
            if (node->key == key)
                break;
        }
        if (!node)
            return;

        if (node->left && node->right) {
            Node *subs = node->right;
            while (subs->left)
                subs = subs->left;

            node->key = subs->key;
            node = subs;
        }

        Node *parent = node->parent;
        Node *repl = node->right ? node->right : node->left;
        if (parent)
            (node == parent->left ? parent->left : parent->right) = repl;
        else
            m_root = repl;
        if (repl)
            repl->parent = parent;
        delete node;

        Rebalance(parent);
    }

    T KthMax(int k) {
        int base = 0;
        for (Node *node = m_root; node;) {
            if (SZ(node->right) + base >= k)
                node = node->right;
            else if (SZ(node->right) + base + 1 == k)
                return node->key;
            else {
                base += SZ(node->right) + 1;
                node = node->left;
            }
        }
        return {};
    }

private:
    void Rebalance(Node *base) {
        while (base) {
            int prev_height = base->height;
            Node *grandparent = base->parent;
            base->RecalculateStats();
            int disbalance = base->Disbalance();
            Node *new_base = nullptr;
            if (ABS(disbalance) > 1) {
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
                if (!new_base->parent)
                    m_root = new_base;
                base = new_base;
            } 
            if (prev_height == base->height)
                break;
            base = grandparent;
        }
        for (; base; base = base->parent)
            base->RecalculateSize();
    }

    void Destruct(Node *root) {
        if (!root)
            return;
        Destruct(root->left);
        Destruct(root->right);
        delete root;
    }
};

#undef SZ
#undef MAX
#undef ABS
#undef H
