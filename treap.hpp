#pragma once

#include <cstdlib>

template <typename T>
class Treap {
    struct Node {
        T key;
        Node *left = nullptr, *right = nullptr, *parent = nullptr;
        float priority = 0.f;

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
        new_node->priority = Randf();
        if (parent)
            (parent->key > key ? parent->left : parent->right) = new_node;
        else
            m_root = new_node;

        MoveNodeUp(new_node);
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

        MoveNodeDown(node);

        if (!node->parent)
            m_root = nullptr;
        else if (node->parent->left == node)
            node->parent->left = nullptr;
        else
            node->parent->right = nullptr;

        delete node;
    }

private:
    void MoveNodeUp(Node *node) {
        if (!node)
            return;
        while (node->parent && node->parent->priority > node->priority) {
            Node *base;
            if (node == node->parent->right)
                base = node->parent->RotateLeft();
            else
                base = node->parent->RotateRight();
            if (!base->parent)
                m_root = base;
        }
    }

    void MoveNodeDown(Node *node) {
        if (!node)
            return;
        while (node->left || node->right) {
            Node *base;
            if (NodeIsLighter(node->right, node->left))
                base = node->RotateLeft();
            else
                base = node->RotateRight();
            if (!base->parent)
                m_root = base;
        }
    }

    void Destruct(Node *root) {
        if (!root)
            return;
        Destruct(root->left);
        Destruct(root->right);
        delete root;
    }

    static float Randf() { return (float)rand() / (float)RAND_MAX; }
    static bool NodeIsLighter(Node *node1, Node *node2) {
        return node1 && (!node2 || node1->priority < node2->priority);
    }
};

