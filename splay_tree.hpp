#pragma once

#include <cassert>

template <class T>
class SplayTree {
    struct Node {
        T key;
        Node *left = nullptr, *right = nullptr, *parent = nullptr;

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
    SplayTree() = default;
    SplayTree(const SplayTree &other) = delete;
    SplayTree(SplayTree &&other) : m_root(other.m_root) { other.m_root = nullptr; }
    SplayTree& operator=(const SplayTree &other) = delete;
    SplayTree& operator=(SplayTree &&other) {
        Destruct(m_root);
        m_root = other.m_root;
        other.m_root = nullptr;
    }
    ~SplayTree() { Destruct(m_root); }

    bool Search(T key) {
        for (Node *node = m_root; node;
             node = node->key > key ? node->left : node->right)
        {
            if (node->key == key) {
                Splay(node);
                return true;
            }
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

        Splay(new_node);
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

        if (parent)
            Splay(parent);
        delete node;
    }

private:
    void Splay(Node *node) {
        assert(node);
        while (node->parent) {
            if (!node->parent->parent)
                Zig(node, node->parent);
            else if ((node == node->parent->right && node->parent == node->parent->parent->right) || 
                     (node == node->parent->left && node->parent == node->parent->parent->left))
            {
                ZigZig(node, node->parent, node->parent->parent);
            } else
                ZigZag(node, node->parent, node->parent->parent);
        }
        m_root = node;
    }

    void Zig(Node *node, Node *parent) {
        if (node == parent->left)
            parent->RotateRight();
        else
            parent->RotateLeft();
    }

    void ZigZig(Node *node, Node *parent, Node *grandparent) {
        if (node == parent->left) {
            grandparent->RotateRight();
            parent->RotateRight();
        } else {
            grandparent->RotateLeft();
            parent->RotateLeft();
        }
    }

    void ZigZag(Node *node, Node *parent, Node *grandparent) {
        if (node == parent->left) {
            parent->RotateRight();
            grandparent->RotateLeft();
        } else {
            parent->RotateLeft();
            grandparent->RotateRight();
        }
    }

    void Destruct(Node *root) {
        if (!root)
            return;
        Destruct(root->left);
        Destruct(root->right);
        delete root;
    }
};
