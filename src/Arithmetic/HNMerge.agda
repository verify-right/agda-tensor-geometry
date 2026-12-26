{-# OPTIONS --safe --without-K #-}
-- The `Merge` hypothesis of `Arithmetic.HNProducer.hn-unique` from supermodularity of the covolume².
--
-- Setting. `Sub` is a family of saturated sublattices of an integral Euclidean lattice, closed under sum F + G and
-- intersection F ∩ G (closure is part of the hypotheses, `SumMeetFamily`). Each F has a rank `rk F` and a
-- covolume² `D F ≥ 1`. The hypotheses are
--     rk(F+G) + rk(F∩G) = rk F + rk G                       (rank additivity),
--     D(F+G) · D(F∩G) ≤ D(F) · D(G)                         (supermodularity; Stuhler 1976, `Stuhler.Inequality`),
--     F ⊆ J, rk J ≤ rk F ⇒ J ≡ F                           (a saturated sublattice of equal rank is the lattice itself,
--                                                             here for the members of the family).
--
-- Result (`merge`). Let F, G be first HN steps (`IsMax`). Then J = F + G satisfies F ≼ J, G ≼ J, rk J > 0, and
-- J ≡ F when rk J ≤ rk F, J ≡ G when rk J ≤ rk G. So `hn-unique` applies.
--
-- Argument, without logarithms. Write a = D F, b = D G, c = D(F∩G), e = D(F+G), r, s, t, u for the ranks of F, G,
-- F∩G, F+G, so u + t = r + s. Maximality of F and G gives a^s = b^r (equal slopes) and a^t ≤ c^r (the slope of F∩G is
-- at most that of F; trivial for t = 0 since c ≥ 1). Then
--     e^r · a^t ≤ e^r · c^r = (e c)^r ≤ (a b)^r = a^r · a^s = a^u · a^t,
-- and cancelling a^t ≥ 1 gives e^r ≤ a^u, which is F ≼ F+G.
--
-- Not proved here: that the sublattice family of an actual lattice satisfies the hypotheses (see `Stuhler.Inequality`
-- for the Gram-determinant form of supermodularity over ℚ).
-- Source: Chen–Yuan, arXiv:2611.28474v2; U. Stuhler, Arch. Math. 27 (1976).
module Arithmetic.HNMerge where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import Arithmetic.EuclideanSlope using (^-distrib-*)
open import Arithmetic.IrreducibleSemistable using (_≼_; IsMax; HNUnique)
open import Arithmetic.HNProducer using (module Producer)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)

-- Pure arithmetic: e^r ≤ a^u from e·c ≤ a·b, a^t ≤ c^r, b^r = a^s, u + t = r + s.
half : ∀ a b c e r s t u → 0 < a → u + t ≡ r + s → e * c ≤ a * b → a ^ t ≤ c ^ r → b ^ r ≡ a ^ s → e ^ r ≤ a ^ u
half a b c e r s t u a>0 ut super mx eq = NP.*-cancelʳ-≤ (e ^ r) (a ^ u) (a ^ t) {{>-nonZero (NP.m^n>0 a {{>-nonZero a>0}} t)}} chain
  where
  step₁ : e ^ r * a ^ t ≤ e ^ r * c ^ r
  step₁ = NP.*-monoʳ-≤ (e ^ r) mx
  step₂ : e ^ r * c ^ r ≤ a ^ r * b ^ r
  step₂ = subst₂′ (NP.^-monoˡ-≤ r super)
    where subst₂′ = P.subst₂ _≤_ (^-distrib-* e c r) (^-distrib-* a b r)
  step₃ : a ^ r * b ^ r ≡ a ^ u * a ^ t
  step₃ = trans (cong (a ^ r *_) eq)
    (trans (sym (NP.^-distribˡ-+-* a r s))
      (trans (cong (a ^_) (sym ut)) (NP.^-distribˡ-+-* a u t)))
  chain : e ^ r * a ^ t ≤ a ^ u * a ^ t
  chain = subst (e ^ r * a ^ t ≤_) step₃ (NP.≤-trans step₁ step₂)

record SumMeetFamily {Sub : Set} (rk D : Sub → ℕ) : Set₁ where
  infix 4 _⊆_
  infixl 6 _+ˢ_
  infixl 7 _∩ˢ_
  field
    _⊆_ : Sub → Sub → Set
    _+ˢ_ _∩ˢ_ : Sub → Sub → Sub
    sum-left : ∀ F G → F ⊆ F +ˢ G
    sum-right : ∀ F G → G ⊆ F +ˢ G
    meet-left : ∀ F G → F ∩ˢ G ⊆ F
    meet-right : ∀ F G → F ∩ˢ G ⊆ G
    rk-mono : ∀ {F G} → F ⊆ G → rk F ≤ rk G
    rk-add : ∀ F G → rk (F +ˢ G) + rk (F ∩ˢ G) ≡ rk F + rk G
    D-pos : ∀ F → 0 < D F
    supermodular : ∀ F G → D (F +ˢ G) * D (F ∩ˢ G) ≤ D F * D G
    ⊆-rk-eq : ∀ {F J} → F ⊆ J → rk J ≤ rk F → J ≡ F

module Merge {Sub : Set} {rk D : Sub → ℕ} (S : SumMeetFamily rk D) where
  open SumMeetFamily S

  -- Slope of a sublattice I is at most that of a maximal F (trivially so for rank 0).
  slope-bound : ∀ {F} → IsMax rk D F → ∀ I → D F ^ rk I ≤ D I ^ rk F
  slope-bound {F} (_ , m , _) I with rk I NP.≟ 0
  ... | yes z = subst (λ k → D F ^ k ≤ D I ^ rk F) (sym z) (NP.m^n>0 (D I) {{>-nonZero (D-pos I)}} (rk F))
  ... | no nz = m I (NP.n≢0⇒n>0 nz)

  -- Equal slopes of two maximal elements: D(G)^rk F = D(F)^rk G.
  equal-slope : ∀ {F G} → IsMax rk D F → IsMax rk D G → D G ^ rk F ≡ D F ^ rk G
  equal-slope {F} {G} mF@(pF , fF , _) mG@(pG , gG , _) = NP.≤-antisym (gG F pF) (fF G pG)

  -- F ≼ F + G for maximal F, G.
  left-≼ : ∀ {F G} → IsMax rk D F → IsMax rk D G → _≼_ rk D F (F +ˢ G)
  left-≼ {F} {G} mF mG =
    half (D F) (D G) (D (F ∩ˢ G)) (D (F +ˢ G)) (rk F) (rk G) (rk (F ∩ˢ G)) (rk (F +ˢ G))
      (D-pos F) (rk-add F G) (supermodular F G) (slope-bound mF (F ∩ˢ G)) (equal-slope mF mG)

  right-≼ : ∀ {F G} → IsMax rk D F → IsMax rk D G → _≼_ rk D G (F +ˢ G)
  right-≼ {F} {G} mF mG =
    half (D G) (D F) (D (F ∩ˢ G)) (D (F +ˢ G)) (rk G) (rk F) (rk (F ∩ˢ G)) (rk (F +ˢ G))
      (D-pos G) (trans (rk-add F G) (NP.+-comm (rk F) (rk G)))
      (subst (D (F +ˢ G) * D (F ∩ˢ G) ≤_) (NP.*-comm (D F) (D G)) (supermodular F G))
      (slope-bound-G) (sym (equal-slope mF mG))
    where
    slope-bound-G : D G ^ rk (F ∩ˢ G) ≤ D (F ∩ˢ G) ^ rk G
    slope-bound-G = slope-bound mG (F ∩ˢ G)

  -- The `Merge` datum of `Arithmetic.HNProducer`.
  merge : ∀ {F G} → IsMax rk D F → IsMax rk D G →
    Σ Sub λ J → 0 < rk J × _≼_ rk D F J × _≼_ rk D G J × (rk J ≤ rk F → J ≡ F) × (rk J ≤ rk G → J ≡ G)
  merge {F} {G} mF@(pF , _) mG@(pG , _) =
    F +ˢ G , NP.<-≤-trans pF (rk-mono (sum-left F G)) , left-≼ mF mG , right-≼ mF mG
    , (λ le → ⊆-rk-eq (sum-left F G) le) , (λ le → ⊆-rk-eq (sum-right F G) le)

-- Uniqueness of the first HN step in a family closed under sum and intersection.
hn-unique-family : ∀ {Sub : Set} {rk D : Sub → ℕ} (S : SumMeetFamily rk D)
  (enum : List Sub) (complete : ∀ F → F ∈ enum) (top : Sub) (n : ℕ) (rk-top : rk top ≡ n) (n-pos : 0 < n) →
  HNUnique rk D
hn-unique-family {rk = rk} {D} S enum complete top n rk-top n-pos =
  Producer.hn-unique rk D (SumMeetFamily.D-pos S) enum complete top n rk-top n-pos (Merge.merge S)
