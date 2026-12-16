{-# OPTIONS --safe --without-K #-}
-- Selector propagation on a connected graph (followup §1.1, step 1: all incident selector registers agree).
-- A selector assignment s : V → A is *edge-consistent* when its two endpoints agree on every edge.  If every vertex is
-- reachable from a reference vertex, an edge-consistent assignment is constant, so it is determined by its value at the
-- reference: the map s ↦ s ref has the constant assignments as a section (`recover`).  Connectedness is necessary: two isolated
-- vertices admit non-constant consistent assignments (`Arithmetic.WireRewriteExamples`).
module Arithmetic.ConnectedSelector where

open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)

module _ {V : Set} (Edge : V → V → Set) where

  -- Reachability from `ref` along (undirected) edges: the closure of Edge ∪ Edge⁻¹.
  data Adj (u v : V) : Set where
    fwd : Edge u v → Adj u v
    bwd : Edge v u → Adj u v

  Reach : V → V → Set
  Reach = Star Adj

  Connected : V → Set
  Connected ref = ∀ v → Reach ref v

  module _ {A : Set} (s : V → A) (consistent : ∀ {u v} → Edge u v → s u ≡ s v) where

    -- A consistent selector is constant along every path.
    along : ∀ {u v} → Reach u v → s u ≡ s v
    along ε = refl
    along (fwd e ◅ p) = trans (consistent e) (along p)
    along (bwd e ◅ p) = trans (sym (consistent e)) (along p)

    constant : ∀ {ref} → Connected ref → ∀ v → s v ≡ s ref
    constant conn v = sym (along (conn v))

  recover : ∀ {A : Set} {ref} → Connected ref → (s : V → A) → (∀ {u v} → Edge u v → s u ≡ s v) → ∀ v → s v ≡ s ref
  recover conn s c = constant s c conn
