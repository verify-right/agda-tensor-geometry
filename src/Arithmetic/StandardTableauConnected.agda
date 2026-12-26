{-# OPTIONS --safe --without-K #-}
-- The Gram graph of the standard polytabloids of the a × k rectangle is connected.
--
-- Vertices are the positions of `Arithmetic.StandardTableauList.Standard.sorted`; there is an edge from i to j when
-- ⟨b_j, b_i⟩ ≠ 0 over ℤ.  Any two standard tableaux are joined by moves through standard tableaux
-- (`Arithmetic.StandardTableauPaths.extensions`) and a move has a positive Gram entry
-- (`Arithmetic.StandardTableauPositive.positive`).  A tableau may occur at a position other than the one chosen by
-- `position`, so the path starts and ends with an edge between equivalent tableaux.
module Arithmetic.StandardTableauConnected where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base as List using ()
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)

open import Matrix.Determinant Z.+-*-commutativeRing using (box-cong)
open import Tensor.WordBasis using (inner)
open import Arithmetic.SpechtVector using (v)
open import Arithmetic.SpechtStandard using (StdTab; tab; _≈π_)
open import Arithmetic.SpechtStandardBasis using (v-cong)
open import Arithmetic.StandardTableauList using (module Standard)
open import Arithmetic.StandardTableauPaths using (Move; extensions)
open import Arithmetic.StandardTableauPositive using (positive)

module _ (a k : ℕ) where

  private module S = Standard a k

  Edgeℤ : Fin S.m → Fin S.m → Set
  Edgeℤ i j = ¬ inner (S.b j) (S.b i) ≡ + 0

  private
    T : Fin S.m → StdTab a k
    T i = List.lookup S.sorted i

    pos : StdTab a k → Fin S.m
    pos s = proj₁ (S.position s)

    -- The basis tensor at the position of s is v_s.
    b-pos : ∀ s w → S.b (pos s) w ≡ v a k (tab s) w
    b-pos s w = sym (v-cong s (T (pos s)) (proj₂ (S.position s)) w)

    pair-pos : ∀ s s′ → inner (S.b (pos s′)) (S.b (pos s)) ≡ inner (v a k (tab s′)) (v a k (tab s))
    pair-pos s s′ = box-cong (λ w → cong₂ ZB._*_ (b-pos s′ w) (b-pos s w))

    positive⇒edge : ∀ {i j} → + 0 ZB.< inner (S.b j) (S.b i) → Edgeℤ i j
    positive⇒edge pos₀ e = Z.<⇒≢ pos₀ (sym e)

    edge : ∀ {s s′} → Move a k s s′ → Edgeℤ (pos s) (pos s′)
    edge {s} {s′} mv = positive⇒edge (subst (+ 0 ZB.<_) (sym (pair-pos s s′)) (positive a k s s′ mv))

    walk : ∀ {s s′} → Star (Move a k) s s′ → Star Edgeℤ (pos s) (pos s′)
    walk ε = ε
    walk (mv ◅ mvs) = edge mv ◅ walk mvs

    -- The chosen position of T i has the entries of T i.
    ≈-pos : ∀ i → T i ≈π T (pos (T i))
    ≈-pos i = proj₂ (S.position (T i))

  connectedℤ : ∀ i j → Star Edgeℤ i j
  connectedℤ i j = start ◅ (walk (extensions a k (T i) (T j)) ◅◅ finish ◅ ε)
    where
    start : Edgeℤ i (pos (T i))
    start = positive⇒edge (positive a k (T i) (T (pos (T i))) (inj₁ (≈-pos i)))
    finish : Edgeℤ (pos (T j)) j
    finish = positive⇒edge (positive a k (T (pos (T j))) (T j) (inj₁ (λ b → sym (≈-pos j b))))
