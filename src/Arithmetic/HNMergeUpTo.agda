{-# OPTIONS --safe --without-K #-}
-- Uniqueness of the first Harder–Narasimhan step, with equality of sublattices taken up to an equivalence ≈.
--
-- Problem. `Arithmetic.HNMerge` assumes that a sublattice is determined by its member of `Sub`
-- (propositional equality). A saturated sublattice of ℤⁿ is naturally presented by a basis matrix, and two bases of
-- the same lattice are different matrices. This module repeats the argument of `Arithmetic.HNMerge` with the last
-- hypothesis weakened to the form that holds for bases:
--     F ⊆ J, rk J ≤ rk F ⇒ J ≈ F,
-- where F ≈ G means F ⊆ G and G ⊆ F. Rank, covolume² and the operations are functions on presentations; they need
-- not respect ≈, because the proof only evaluates them at the given presentations.
--
-- Result (`hn-unique≈`). Two first steps F, G (`IsMax`) of a `SumMeetFamily≈` satisfy F ≈ G.
-- The arithmetic is that of `Arithmetic.HNMerge` (`half`); the three lemmas `slope-bound`, `equal-slope`, `left-≼`
-- are the same proofs with the same statements. Source: Chen–Yuan, arXiv:2611.28474v2; U. Stuhler,
-- Arch. Math. 27 (1976).
module Arithmetic.HNMergeUpTo where

open import Data.Nat.Base using (ℕ; _+_; _*_; _^_; _≤_; _<_; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; sym; trans; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import Arithmetic.IrreducibleSemistable using (_≼_; IsMax)
open import Arithmetic.HNMerge using (half)

record SumMeetFamily≈ {Sub : Set} (rk D : Sub → ℕ) : Set₁ where
  infix 4 _⊆_
  infixl 6 _+ˢ_
  infixl 7 _∩ˢ_
  field
    _⊆_ : Sub → Sub → Set
    _+ˢ_ _∩ˢ_ : Sub → Sub → Sub
    ⊆-trans : ∀ {F G H} → F ⊆ G → G ⊆ H → F ⊆ H
    sum-left : ∀ F G → F ⊆ F +ˢ G
    sum-right : ∀ F G → G ⊆ F +ˢ G
    meet-left : ∀ F G → F ∩ˢ G ⊆ F
    meet-right : ∀ F G → F ∩ˢ G ⊆ G
    rk-mono : ∀ {F G} → F ⊆ G → rk F ≤ rk G
    rk-add : ∀ F G → rk (F +ˢ G) + rk (F ∩ˢ G) ≡ rk F + rk G
    D-pos : ∀ F → 0 < D F
    supermodular : ∀ F G → D (F +ˢ G) * D (F ∩ˢ G) ≤ D F * D G
    ⊆-rk-eq : ∀ {F J} → F ⊆ J → rk J ≤ rk F → J ⊆ F

module Merge≈ {Sub : Set} {rk D : Sub → ℕ} (S : SumMeetFamily≈ rk D) where
  open SumMeetFamily≈ S

  slope-bound : ∀ {F} → IsMax rk D F → ∀ I → D F ^ rk I ≤ D I ^ rk F
  slope-bound {F} (_ , m , _) I with rk I NP.≟ 0
  ... | yes z = subst (λ k → D F ^ k ≤ D I ^ rk F) (sym z) (NP.m^n>0 (D I) {{>-nonZero (D-pos I)}} (rk F))
  ... | no nz = m I (NP.n≢0⇒n>0 nz)

  equal-slope : ∀ {F G} → IsMax rk D F → IsMax rk D G → D G ^ rk F ≡ D F ^ rk G
  equal-slope {F} {G} (pF , fF , _) (pG , gG , _) = NP.≤-antisym (gG F pF) (fF G pG)

  left-≼ : ∀ {F G} → IsMax rk D F → IsMax rk D G → _≼_ rk D F (F +ˢ G)
  left-≼ {F} {G} mF mG =
    half (D F) (D G) (D (F ∩ˢ G)) (D (F +ˢ G)) (rk F) (rk G) (rk (F ∩ˢ G)) (rk (F +ˢ G))
      (D-pos F) (rk-add F G) (supermodular F G) (slope-bound mF (F ∩ˢ G)) (equal-slope mF mG)

  right-≼ : ∀ {F G} → IsMax rk D F → IsMax rk D G → _≼_ rk D G (F +ˢ G)
  right-≼ {F} {G} mF mG =
    half (D G) (D F) (D (F ∩ˢ G)) (D (F +ˢ G)) (rk G) (rk F) (rk (F ∩ˢ G)) (rk (F +ˢ G))
      (D-pos G) (trans (rk-add F G) (NP.+-comm (rk F) (rk G)))
      (subst (D (F +ˢ G) * D (F ∩ˢ G) ≤_) (NP.*-comm (D F) (D G)) (supermodular F G))
      (slope-bound mG (F ∩ˢ G)) (sym (equal-slope mF mG))

  -- A maximal element is maximal in rank among those of no smaller slope: F ≼ J gives rk J ≤ rk F.
  rank-bound : ∀ {X} → IsMax rk D X → ∀ J → 0 < rk J → _≼_ rk D X J → rk J ≤ rk X
  rank-bound (_ , _ , rmax) = rmax

  -- F + G is contained in neither F nor G strictly: F ⊆ F + G, rk (F + G) ≤ rk F, hence F + G ⊆ F.
  sum-⊆-left : ∀ {F G} → IsMax rk D F → IsMax rk D G → F +ˢ G ⊆ F
  sum-⊆-left {F} {G} mF@(pF , _) mG =
    ⊆-rk-eq (sum-left F G) (rank-bound mF (F +ˢ G) (NP.<-≤-trans pF (rk-mono (sum-left F G))) (left-≼ mF mG))

  sum-⊆-right : ∀ {F G} → IsMax rk D F → IsMax rk D G → F +ˢ G ⊆ G
  sum-⊆-right {F} {G} mF mG@(pG , _) =
    ⊆-rk-eq (sum-right F G) (rank-bound mG (F +ˢ G) (NP.<-≤-trans pG (rk-mono (sum-right F G))) (right-≼ mF mG))

  -- Uniqueness: F ⊆ F + G ⊆ G and G ⊆ F + G ⊆ F.
  hn-unique≈ : ∀ {F G} → IsMax rk D F → IsMax rk D G → (F ⊆ G) × (G ⊆ F)
  hn-unique≈ {F} {G} mF mG = ⊆-trans (sum-left F G) (sum-⊆-right mF mG) , ⊆-trans (sum-right F G) (sum-⊆-left mF mG)
