{-# OPTIONS --safe --without-K #-}

-- Signed sums up to a setoid permutation of the index list.
--
-- Two signed endomorphisms are equal, g ≈ₑ g', when their underlying maps agree pointwise
-- (up to the group equality) and their signs are equal.  Then term g v ≈ term g' v, and
-- the signed sum over a list depends only on the list up to ↭ over ≈ₑ, the permutation
-- relation of Data.List.Relation.Binary.Permutation.Setoid.  This generalizes
-- Arithmetic.SignedSumPermutation.signed-sum-↭, where ≈ₑ is replaced by ≡; it is needed
-- because concrete permutation lists compare elements by pointwise equality.
-- Reference: James, LNM 682, §7.

module Arithmetic.SignedSumSetoid where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Binary.Pointwise as PW
import Data.List.Relation.Binary.Permutation.Setoid as Perm
open import Level using (_⊔_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as Eq
open import Arithmetic.SignedEndomorphismSum using (module Signed)
import Algebra.Properties.Group as GroupProps

module _ {c ℓ} (V : AbelianGroup c ℓ) where
  open AbelianGroup V renaming (Carrier to M)
  open GroupProps group
  open Signed V
  open SEnd
  open import Relation.Binary.Reasoning.Setoid setoid

  record _≈ₑ_ (g h : SEnd) : Set (c ⊔ ℓ) where
    constructor mk≈ₑ
    field
      fun≈  : ∀ x → fun g x ≈ fun h x
      sign≈ : sgn g ≡ sgn h
  open _≈ₑ_ public

  ≈ₑ-refl : ∀ {g} → g ≈ₑ g
  ≈ₑ-refl = mk≈ₑ (λ _ → refl) Eq.refl

  ≈ₑ-sym : ∀ {g h} → g ≈ₑ h → h ≈ₑ g
  ≈ₑ-sym e = mk≈ₑ (λ x → sym (fun≈ e x)) (sym≡ (sign≈ e))
    where sym≡ : ∀ {a b : Bool} → a ≡ b → b ≡ a
          sym≡ Eq.refl = Eq.refl

  ≈ₑ-trans : ∀ {g h k} → g ≈ₑ h → h ≈ₑ k → g ≈ₑ k
  ≈ₑ-trans d e = mk≈ₑ (λ x → trans (fun≈ d x) (fun≈ e x)) (trans≡ (sign≈ d) (sign≈ e))
    where trans≡ : ∀ {a b c : Bool} → a ≡ b → b ≡ c → a ≡ c
          trans≡ Eq.refl q = q

  SEndSetoid : Setoid (c ⊔ ℓ) (c ⊔ ℓ)
  SEndSetoid = record
    { Carrier = SEnd ; _≈_ = _≈ₑ_
    ; isEquivalence = record { refl = ≈ₑ-refl ; sym = ≈ₑ-sym ; trans = ≈ₑ-trans } }

  -- the permutation relation over ≈ₑ
  _↭ₑ_ : List SEnd → List SEnd → Set (c ⊔ ℓ)
  _↭ₑ_ = Perm._↭_ SEndSetoid

  sg-≡ : ∀ {a b} → a ≡ b → ∀ x → sg a x ≈ sg b x
  sg-≡ Eq.refl x = refl

  term-cong : ∀ {g h} → g ≈ₑ h → ∀ v → term g v ≈ term h v
  term-cong {g} {h} e v = trans (sg-cong (sgn g) (fun≈ e v)) (sg-≡ (sign≈ e) (fun h v))

  signed-sum-≋ : ∀ {xs ys} → PW.Pointwise _≈ₑ_ xs ys → ∀ v → signed-sum xs v ≈ signed-sum ys v
  signed-sum-≋ PW.[]        v = refl
  signed-sum-≋ (e PW.∷ es)  v = ∙-cong (term-cong e v) (signed-sum-≋ es v)

  signed-sum-↭ₛ : ∀ {xs ys} → xs ↭ₑ ys → ∀ v → signed-sum xs v ≈ signed-sum ys v
  signed-sum-↭ₛ (Perm.refl es) v = signed-sum-≋ es v
  signed-sum-↭ₛ (Perm.prep e p) v = ∙-cong (term-cong e v) (signed-sum-↭ₛ p v)
  signed-sum-↭ₛ (Perm.swap {xs} {ys} {x} {y} {x'} {y'} ex ey p) v = begin
    term x v ∙ (term y v ∙ signed-sum xs v)    ≈⟨ ∙-cong (term-cong ex v) (∙-cong (term-cong ey v) (signed-sum-↭ₛ p v)) ⟩
    term x' v ∙ (term y' v ∙ signed-sum ys v)  ≈⟨ sym (assoc _ _ _) ⟩
    (term x' v ∙ term y' v) ∙ signed-sum ys v  ≈⟨ ∙-cong (comm _ _) refl ⟩
    (term y' v ∙ term x' v) ∙ signed-sum ys v  ≈⟨ assoc _ _ _ ⟩
    term y' v ∙ (term x' v ∙ signed-sum ys v)  ∎
  signed-sum-↭ₛ (Perm.trans p q) v = trans (signed-sum-↭ₛ p v) (signed-sum-↭ₛ q v)
