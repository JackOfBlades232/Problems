#pragma once

#define SZ(node_) ((node_) ? (node_)->size : 0)

template <typename T>
class RBTree {
    enum class NodeColor { eRed, eBlack };

    struct Node {
        T key;
        Node *left = nullptr, *right = nullptr, *parent = nullptr;
        int size = 1;
        NodeColor color;

        void RecalculateSize() { size = SZ(left) + SZ(right) + 1; }

        void RotateLeft() {
            if (!right)
                return;
            Node *new_base = right;
            right = new_base->left;
            if (right)
                right->parent = this;
            new_base->left = this;
            if (parent)
                (this == parent->left ? parent->left : parent->right) = new_base;
            new_base->parent = parent;
            parent = new_base;
            RecalculateSize();
            parent->RecalculateSize();
            return;
        }
        void RotateRight() {
            if (!left)
                return;
            Node *new_base = left;
            left = new_base->right;
            if (left)
                left->parent = this;
            new_base->right = this;
            if (parent)
                (this == parent->left ? parent->left : parent->right) = new_base;
            new_base->parent = parent;
            parent = new_base;
            RecalculateSize();
            parent->RecalculateSize();
            return;
        }
    } *m_root = nullptr;

public:
    RBTree() = default;
    RBTree(const RBTree &other) = delete;
    RBTree(RBTree &&other) : m_root(other.m_root) { other.m_root = nullptr; }
    RBTree& operator=(const RBTree &other) = delete;
    RBTree& operator=(RBTree &&other) {
        Destruct(m_root);
        m_root = other.m_root;
        other.m_root = nullptr;
    }
    ~RBTree() { Destruct(m_root); }

    bool Search(const T &key) {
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
        new_node->color = NodeColor::eRed;
        if (parent)
            (parent->key > key ? parent->left : parent->right) = new_node;
        else
            m_root = new_node;

        FixupSizes(parent);
        FixAfterAdd(new_node);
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

        NodeColor deleted_node_color = node->color;

        Node *parent = node->parent;
        Node *repl = node->right ? node->right : node->left;
        if (parent)
            (node == parent->left ? parent->left : parent->right) = repl;
        else
            m_root = repl;
        if (repl)
            repl->parent = parent;
        delete node;

        FixupSizes(parent);
        if (deleted_node_color == NodeColor::eBlack)
            FixAfterRemove(repl, parent);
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
    void RotateLeft(Node *pivot) {
        pivot->RotateLeft();
        if (!pivot->parent->parent)
            m_root = pivot->parent;
    }
    void RotateRight(Node *pivot) {
        pivot->RotateRight();
        if (!pivot->parent->parent)
            m_root = pivot->parent;
    }

    void FixAfterAdd(Node *node) {
        if (!node)
            return;
        while (IsRed(node->parent)) {
            Node *p = node->parent;
            Node *g = p->parent;
            if (p == g->left) {
                Node *u = g->right;
                if (IsRed(u)) {
                    p->color = NodeColor::eBlack;
                    u->color = NodeColor::eBlack;
                    g->color = NodeColor::eRed;
                    node = g;
                } else {
                    if (node == p->right) {
                        node = p;
                        RotateLeft(node);
                        p = node->parent;
                    }
                    p->color = NodeColor::eBlack;
                    g->color = NodeColor::eRed;
                    RotateRight(g);
                }
            } else {
                Node *u = g->left;
                if (IsRed(u)) {
                    p->color = NodeColor::eBlack;
                    u->color = NodeColor::eBlack;
                    g->color = NodeColor::eRed;
                    node = g;
                } else {
                    if (node == p->left) {
                        node = p;
                        RotateRight(node);
                        p = node->parent;
                    }
                    p->color = NodeColor::eBlack;
                    g->color = NodeColor::eRed;
                    RotateLeft(g);
                }
            }
        }
        m_root->color = NodeColor::eBlack;
    }

    void FixAfterRemove(Node *node, Node *parent) {
        if (!node && !parent)
            return;
        while (node != m_root && IsBlack(node)) {
            Node *p = node ? node->parent : parent;
            if (node == p->left) {
                Node *b = p->right;
                if (b->color == NodeColor::eRed) {
                    b->color = NodeColor::eBlack;
                    p->color = NodeColor::eRed;
                    RotateLeft(p);
                    b = p->right;
                }
                if (IsBlack(b->left) && IsBlack(b->right)) {
                    b->color = NodeColor::eRed;
                    node = p;
                } else {
                    if (IsBlack(b->right)) {
                        b->color = NodeColor::eRed;
                        b->left->color = NodeColor::eBlack;
                        RotateRight(b);
                        b = p->right;
                    }
                    b->color = p->color;
                    p->color = NodeColor::eBlack;
                    b->right->color = NodeColor::eBlack;
                    RotateLeft(p);
                    node = m_root;
                }
            } else {
                Node *b = p->left;
                if (b->color == NodeColor::eRed) {
                    b->color = NodeColor::eBlack;
                    p->color = NodeColor::eRed;
                    RotateRight(p);
                    b = p->left;
                }
                if (IsBlack(b->left) && IsBlack(b->right)) {
                    b->color = NodeColor::eRed;
                    node = p;
                } else {
                    if (IsBlack(b->left)) {
                        b->color = NodeColor::eRed;
                        b->right->color = NodeColor::eBlack;
                        RotateLeft(b);
                        b = p->left;
                    }
                    b->color = p->color;
                    p->color = NodeColor::eBlack;
                    b->left->color = NodeColor::eBlack;
                    RotateRight(p);
                    node = m_root;
                }
            }
        }
        node->color = NodeColor::eBlack;
    }

    void FixupSizes(Node *node) {
        for (; node; node = node->parent)
            node->RecalculateSize();
    }

    void Destruct(Node *root) {
        if (!root)
            return;
        Destruct(root->left);
        Destruct(root->right);
        delete root;
    }

    static bool IsRed(const Node *node)
        { return node && node->color == NodeColor::eRed; }
    static bool IsBlack(const Node *node) { return !IsRed(node); }
};

#undef SZ
