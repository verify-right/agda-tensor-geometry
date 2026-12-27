{-# OPTIONS --safe --without-K #-}

-- Cancelling a positive integer multiple in a torsion-free abelian group.
--
-- TorsionFree V : (n+1)·x = 0 implies x = 0.  Every ℚ-vector space is torsion-free;
-- here the additive group of ℚ is treated directly (by sign), and any group with an
-- additive map φ into ℚ that detects zero inherits the property (`pull-torsionFree`).
-- Consequence for the Garnir relation: |H|·G v = 0 with H nonempty gives G v = 0
-- (`garnir-cancel`).
-- The argument is the order on ℚ: a positive (negative) x has positive (negative) multiples.

module Arithmetic.TorsionFreeCancellation where

open import Algebra.Bundles using (AbelianGroup)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; _∷_; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.Rational using (ℚ; _+_; 0ℚ; _<_)
import Data.Rational.Properties as ℚP
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; subst)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Nullary.Negation using (contradiction)
open import Arithmetic.SignedEndomorphismSum using (module Signed)

-- n-fold multiple in ℚ
repℚ : ℕ → ℚ → ℚ
repℚ zero    x = 0ℚ
repℚ (suc n) x = x + repℚ n x

private
  pos : ∀ n x → 0ℚ < x → 0ℚ < repℚ (suc n) x
  pos zero x gt = subst (0ℚ <_) (Eq.sym (ℚP.+-identityʳ x)) gt
  pos (suc n) x gt = subst (_< x + repℚ (suc n) x) (ℚP.+-identityˡ 0ℚ) (ℚP.+-mono-< gt (pos n x gt))

  neg : ∀ n x → x < 0ℚ → repℚ (suc n) x < 0ℚ
  neg zero x lt = subst (_< 0ℚ) (Eq.sym (ℚP.+-identityʳ x)) lt
  neg (suc n) x lt = subst (x + repℚ (suc n) x <_) (ℚP.+-identityˡ 0ℚ) (ℚP.+-mono-< lt (neg n x lt))

-- (n+1)·x = 0 → x = 0 in ℚ
torsionFree-ℚ : ∀ n x → repℚ (suc n) x ≡ 0ℚ → x ≡ 0ℚ
torsionFree-ℚ n x p = go (ℚP.<-cmp x 0ℚ)
  where
  go : Tri (x < 0ℚ) (x ≡ 0ℚ) (0ℚ < x) → x ≡ 0ℚ
  go (tri≈ _ eq _) = eq
  go (tri< lt _ _) = contradiction (subst (_< 0ℚ) p (neg n x lt)) (ℚP.<-irrefl refl)
  go (tri> _ _ gt) = contradiction (subst (0ℚ <_) p (pos n x gt)) (ℚP.<-irrefl refl)

module _ {c ℓ} (V : AbelianGroup c ℓ) where
  open Signed V
  open AbelianGroup V renaming (Carrier to M)

  TorsionFree : Set (c ⊔ ℓ)
  TorsionFree = ∀ n x → rep (suc n) x ≈ ε → x ≈ ε

  -- Garnir cancellation: |H| = n+1 and |H|·G v = 0 give G v = 0
  garnir-cancel : TorsionFree → ∀ {R H : List SEnd} {v : M} → ∀ n → length H ≡ suc n →
                  rep (length H) (signed-sum R v) ≈ ε → signed-sum R v ≈ ε
  garnir-cancel tf {R} {H} {v} n eq z = tf n (signed-sum R v) (subst (λ k → rep k (signed-sum R v) ≈ ε) eq z)
  
-- an additive map φ to ℚ commutes with multiples; coordinates of a product of ℚ-copies
-- are such maps, so torsion-freeness is checked coordinatewise with `torsionFree-ℚ`.
module Pull {c ℓ} (V : AbelianGroup c ℓ) where
  open Signed V
  open AbelianGroup V renaming (Carrier to M)

  φ-rep : (φ : M → ℚ) → (∀ x y → φ (x ∙ y) ≡ φ x + φ y) → φ ε ≡ 0ℚ →
          ∀ n x → φ (rep n x) ≡ repℚ n (φ x)
  φ-rep φ φ-∙ φ-ε zero    x = φ-ε
  φ-rep φ φ-∙ φ-ε (suc n) x = Eq.trans (φ-∙ x (rep n x)) (cong (φ x +_) (φ-rep φ φ-∙ φ-ε n x))

  -- if φ ≡ 0 on (n+1)·x then φ x = 0
  φ-torsionFree : (φ : M → ℚ) → (∀ {x y} → x ≈ y → φ x ≡ φ y) →
    (∀ x y → φ (x ∙ y) ≡ φ x + φ y) → φ ε ≡ 0ℚ →
    ∀ n x → rep (suc n) x ≈ ε → φ x ≡ 0ℚ
  φ-torsionFree φ φ-cong φ-∙ φ-ε n x z =
    torsionFree-ℚ n (φ x) (Eq.trans (Eq.sym (φ-rep φ φ-∙ φ-ε (suc n) x)) (Eq.trans (φ-cong z) φ-ε))
