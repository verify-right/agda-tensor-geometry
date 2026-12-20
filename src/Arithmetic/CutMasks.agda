{-# OPTIONS --safe --without-K #-}
-- Finite combinatorial core of Eto's cutting lemma.
--
-- Eto, The Integers We Thought We Knew, Theorem A.6(c) ("Cuts"):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- For a finite Z ⊂ ℝ² and a linear form f, split Z by the sign of f into
-- H⁺ = {f ≥ 0}, H⁻ = {f ≤ 0}, and add a finite mask C of points where f
-- vanishes on the cutting line (the new sites created by slicing an edge
-- of Z). Writing Z± = (Z ∩ H±) ∪ C and K = Z⁺ ∩ Z⁻, the theorem records
-- w(Z⁺) + w(Z⁻) = w(Z) + w(K); its proof (Lemma A.8) uses only two set
-- identities, both independent of the geometry of f:
--
--   Z⁺ ∪ Z⁻ = Z ∪ C                               (`cut-union`)
--   K       = (Z ∩ zero part of the signs) ∪ C    (`cut-meet`)
--
-- This module isolates exactly these two identities for an arbitrary
-- finite universe Fin n carrying a sign (⊕, 0s or ⊖) at each site, in
-- place of the sign of f. No coordinates, order or subtraction are used:
-- `Sign` only records which of the two closed half-planes (or both, at
-- the zero sites) a site belongs to. The two displayed identities follow
-- from the laws of the distributive lattice (`_∪_`, `_∩_`) of
-- `Data.Fin.Subset`, plus the single combinatorial fact that every sign
-- is nonnegative, nonpositive, or (exclusively) both at once
-- (`cover∪`, `cover∩`).
--
-- Scope. This module supplies the two set identities only; it says
-- nothing about widths, excess or the geometric content of w. Combining
-- it with a width/price law to close Lemma A.8 is left to other modules
-- (row G5, `CutExcess`, in PLANAR-ASSEMBLY-QUEUE.md).
module Arithmetic.CutMasks where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (_∨_; _∧_)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Data.Fin.Subset using (Subset; Side; inside; outside; _∪_; _∩_; ⊤)
open import Data.Fin.Subset.Properties
  using ( ∪-assoc; ∪-comm; ∪-idem; ∩-assoc; ∩-comm; ∩-idem
        ; ∩-identityʳ; ∩-distribˡ-∪; ∩-distribʳ-∪; ∪-abs-∩; ∩-abs-∪ )
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; trans; sym; module ≡-Reasoning)
open ≡-Reasoning

------------------------------------------------------------------------
-- Signs and the two closed sides they cut a universe into.

-- The sign of a linear form at a site: strictly positive, zero (on the
-- cutting line) or strictly negative.
data Sign : Set where
  ⊕ 0s ⊖ : Sign

-- H⁺ = {sign ≥ 0}, H⁻ = {sign ≤ 0}, Z₀ = {sign = 0}; both H⁺ and H⁻
-- contain the zero sites, which is exactly how the cutting line is
-- shared between the two closed half-planes.
side⁺ side⁻ side₀ : Sign → Side
side⁺ ⊕  = inside
side⁺ 0s = inside
side⁺ ⊖  = outside

side⁻ ⊕  = outside
side⁻ 0s = inside
side⁻ ⊖  = inside

side₀ ⊕  = outside
side₀ 0s = inside
side₀ ⊖  = outside

-- A finite universe Fin n together with a sign at each site gives the
-- two closed half-universes and the zero sites as finite masks.
H⁺ H⁻ Z₀ : {n : ℕ} → Vec Sign n → Subset n
H⁺ = map side⁺
H⁻ = map side⁻
Z₀ = map side₀

-- Every site is on the nonnegative side, the nonpositive side, or both;
-- together they cover the whole universe.
cover∪ : {n : ℕ} (ss : Vec Sign n) → H⁺ ss ∪ H⁻ ss ≡ ⊤
cover∪ []       = refl
cover∪ (s ∷ ss) = cong₂ _∷_ (lemma s) (cover∪ ss)
  where
  lemma : ∀ s → side⁺ s ∨ side⁻ s ≡ inside
  lemma ⊕  = refl
  lemma 0s = refl
  lemma ⊖  = refl

-- The two closed sides meet exactly at the zero sites.
cover∩ : {n : ℕ} (ss : Vec Sign n) → H⁺ ss ∩ H⁻ ss ≡ Z₀ ss
cover∩ []       = refl
cover∩ (s ∷ ss) = cong₂ _∷_ (lemma s) (cover∩ ss)
  where
  lemma : ∀ s → side⁺ s ∧ side⁻ s ≡ side₀ s
  lemma ⊕  = refl
  lemma 0s = refl
  lemma ⊖  = refl

------------------------------------------------------------------------
-- Two general lattice identities, independent of Sign.

-- Adjoining a common mask C to a union of two sides reduces to adjoining
-- it once to their union.
union-mask : {n : ℕ} (A B C : Subset n) → (A ∪ C) ∪ (B ∪ C) ≡ (A ∪ B) ∪ C
union-mask A B C = begin
  (A ∪ C) ∪ (B ∪ C)   ≡⟨ ∪-assoc A C (B ∪ C) ⟩
  A ∪ (C ∪ (B ∪ C))   ≡⟨ cong (A ∪_) (sym (∪-assoc C B C)) ⟩
  A ∪ ((C ∪ B) ∪ C)   ≡⟨ cong (λ x → A ∪ (x ∪ C)) (∪-comm C B) ⟩
  A ∪ ((B ∪ C) ∪ C)   ≡⟨ cong (A ∪_) (∪-assoc B C C) ⟩
  A ∪ (B ∪ (C ∪ C))   ≡⟨ cong (λ x → A ∪ (B ∪ x)) (∪-idem C) ⟩
  A ∪ (B ∪ C)         ≡⟨ sym (∪-assoc A B C) ⟩
  (A ∪ B) ∪ C         ∎

-- Adjoining a common mask C to both sides of an intersection reduces to
-- adjoining it once to their intersection.
meet-mask : {n : ℕ} (A B C : Subset n) → (A ∪ C) ∩ (B ∪ C) ≡ (A ∩ B) ∪ C
meet-mask A B C = begin
  (A ∪ C) ∩ (B ∪ C)             ≡⟨ ∩-distribʳ-∪ (B ∪ C) A C ⟩
  (A ∩ (B ∪ C)) ∪ (C ∩ (B ∪ C)) ≡⟨ cong (_∪ (C ∩ (B ∪ C))) (∩-distribˡ-∪ A B C) ⟩
  ((A ∩ B) ∪ (A ∩ C)) ∪ (C ∩ (B ∪ C))
    ≡⟨ cong (λ x → ((A ∩ B) ∪ (A ∩ C)) ∪ (C ∩ x)) (∪-comm B C) ⟩
  ((A ∩ B) ∪ (A ∩ C)) ∪ (C ∩ (C ∪ B))
    ≡⟨ cong (((A ∩ B) ∪ (A ∩ C)) ∪_) (∩-abs-∪ C B) ⟩
  ((A ∩ B) ∪ (A ∩ C)) ∪ C       ≡⟨ ∪-assoc (A ∩ B) (A ∩ C) C ⟩
  (A ∩ B) ∪ ((A ∩ C) ∪ C)       ≡⟨ cong ((A ∩ B) ∪_) absorb ⟩
  (A ∩ B) ∪ C                   ∎
  where
  absorb : (A ∩ C) ∪ C ≡ C
  absorb = begin
    (A ∩ C) ∪ C ≡⟨ ∪-comm (A ∩ C) C ⟩
    C ∪ (A ∩ C) ≡⟨ cong (C ∪_) (∩-comm A C) ⟩
    C ∪ (C ∩ A) ≡⟨ ∪-abs-∩ C A ⟩
    C           ∎

-- Intersecting two copies of Z with H⁺, H⁻ and recombining regroups to
-- intersecting Z with the overlap of the two half-universes.
meet-regroup : {n : ℕ} (Z P Q : Subset n) → (Z ∩ P) ∩ (Z ∩ Q) ≡ Z ∩ (P ∩ Q)
meet-regroup Z P Q = begin
  (Z ∩ P) ∩ (Z ∩ Q)   ≡⟨ ∩-assoc Z P (Z ∩ Q) ⟩
  Z ∩ (P ∩ (Z ∩ Q))   ≡⟨ cong (Z ∩_) (sym (∩-assoc P Z Q)) ⟩
  Z ∩ ((P ∩ Z) ∩ Q)   ≡⟨ cong (λ x → Z ∩ (x ∩ Q)) (∩-comm P Z) ⟩
  Z ∩ ((Z ∩ P) ∩ Q)   ≡⟨ cong (Z ∩_) (∩-assoc Z P Q) ⟩
  Z ∩ (Z ∩ (P ∩ Q))   ≡⟨ sym (∩-assoc Z Z (P ∩ Q)) ⟩
  (Z ∩ Z) ∩ (P ∩ Q)   ≡⟨ cong (_∩ (P ∩ Q)) (∩-idem Z) ⟩
  Z ∩ (P ∩ Q)         ∎

------------------------------------------------------------------------
-- Cuts: the two closed sides of Z with a mask C of new zero sites added.

module _ {n : ℕ} (ss : Vec Sign n) (Z C : Subset n) where

  -- The nonnegative and nonpositive closed sides of Z, each widened by C.
  closedSide⁺ closedSide⁻ : Subset n
  closedSide⁺ = (Z ∩ H⁺ ss) ∪ C
  closedSide⁻ = (Z ∩ H⁻ ss) ∪ C

  -- Their intersection.
  meet : Subset n
  meet = closedSide⁺ ∩ closedSide⁻

  -- The zero sites of Z, widened by C.
  zeroPart : Subset n
  zeroPart = (Z ∩ Z₀ ss) ∪ C

  -- The two closed sides cover exactly Z ∪ C: every original site keeps
  -- its sign, and the mask sites are added to both sides.
  cut-union : closedSide⁺ ∪ closedSide⁻ ≡ Z ∪ C
  cut-union = begin
    ((Z ∩ H⁺ ss) ∪ C) ∪ ((Z ∩ H⁻ ss) ∪ C)
      ≡⟨ union-mask (Z ∩ H⁺ ss) (Z ∩ H⁻ ss) C ⟩
    ((Z ∩ H⁺ ss) ∪ (Z ∩ H⁻ ss)) ∪ C
      ≡⟨ cong (_∪ C) (sym (∩-distribˡ-∪ Z (H⁺ ss) (H⁻ ss))) ⟩
    (Z ∩ (H⁺ ss ∪ H⁻ ss)) ∪ C
      ≡⟨ cong (λ x → (Z ∩ x) ∪ C) (cover∪ ss) ⟩
    (Z ∩ ⊤) ∪ C
      ≡⟨ cong (_∪ C) (∩-identityʳ Z) ⟩
    Z ∪ C
      ∎

  -- Their intersection K is the zero part of Z, with C added: every site
  -- common to both widened sides is either a mask site or an original
  -- site with sign zero.
  cut-meet : meet ≡ zeroPart
  cut-meet = begin
    ((Z ∩ H⁺ ss) ∪ C) ∩ ((Z ∩ H⁻ ss) ∪ C)
      ≡⟨ meet-mask (Z ∩ H⁺ ss) (Z ∩ H⁻ ss) C ⟩
    ((Z ∩ H⁺ ss) ∩ (Z ∩ H⁻ ss)) ∪ C
      ≡⟨ cong (_∪ C) (meet-regroup Z (H⁺ ss) (H⁻ ss)) ⟩
    (Z ∩ (H⁺ ss ∩ H⁻ ss)) ∪ C
      ≡⟨ cong (λ x → (Z ∩ x) ∪ C) (cover∩ ss) ⟩
    (Z ∩ Z₀ ss) ∪ C
      ∎
