{-# OPTIONS --safe --without-K #-}
-- Complements of `Arithmetic.PositionProducts`: every position is deleted or surviving (`split`), a product over all positions
-- splits as `∏-split`, the unit mask marks exactly one position, and a product with a single factor different from 1.
module Arithmetic.PositionSplit where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Nat.Properties using (*-comm; *-assoc; *-identityʳ; *-identityˡ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.PositionProducts

split : ∀ {fs} (L : Mask fs) (i : Fin (length fs)) → maskAt fs L i ≡ true ⊎ Σ (Fin (length (Unsel fs L))) λ p → liftPos L p ≡ i
split {[]}     _            ()
split {d ∷ fs} (true  , L)  zero    = inj₁ refl
split {d ∷ fs} (false , L)  zero    = inj₂ (zero , refl)
split {d ∷ fs} (true  , L)  (suc i) with split L i
... | inj₁ e        = inj₁ e
... | inj₂ (p , e)  = inj₂ (p , cong suc e)
split {d ∷ fs} (false , L)  (suc i) with split L i
... | inj₁ e        = inj₁ e
... | inj₂ (p , e)  = inj₂ (suc p , cong suc e)

∏-split : ∀ {fs} (L : Mask fs) (f : Fin (length fs) → ℕ) → ∏ f ≡ ∏ (f ∘ liftPos L) * ∏-marked L f
∏-split {[]}     _            f = refl
∏-split {d ∷ fs} (true  , L)  f = trans (cong (f zero *_) (∏-split L (f ∘ suc))) (swap (f zero) (∏ ((f ∘ suc) ∘ liftPos L)) (∏-marked L (f ∘ suc)))
  where
  swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
  swap a b c = trans (sym (*-assoc a b c)) (trans (cong (_* c) (*-comm a b)) (*-assoc b a c))
∏-split {d ∷ fs} (false , L)  f = trans (cong (f zero *_) (∏-split L (f ∘ suc))) (sym (*-assoc (f zero) (∏ ((f ∘ suc) ∘ liftPos L)) (∏-marked L (f ∘ suc))))

noMask-at : ∀ fs (j : Fin (length fs)) → maskAt fs (noMask fs) j ≡ false
noMask-at []       ()
noMask-at (d ∷ fs) zero    = refl
noMask-at (d ∷ fs) (suc j) = noMask-at fs j

∏-marked-no : ∀ fs (f : Fin (length fs) → ℕ) → ∏-marked (noMask fs) f ≡ 1
∏-marked-no []       f = refl
∏-marked-no (d ∷ fs) f = ∏-marked-no fs (f ∘ suc)

unit-marked : ∀ fs (k j : Fin (length fs)) → maskAt fs (unitMask fs k) j ≡ true → j ≡ k
unit-marked []       ()
unit-marked (d ∷ fs) zero    zero    e = refl
unit-marked (d ∷ fs) zero    (suc j) e with trans (sym (noMask-at fs j)) e
... | ()
unit-marked (d ∷ fs) (suc k) zero    ()
unit-marked (d ∷ fs) (suc k) (suc j) e = cong suc (unit-marked fs k j e)

∏-marked-unit : ∀ fs (k : Fin (length fs)) (f : Fin (length fs) → ℕ) → ∏-marked (unitMask fs k) f ≡ f k
∏-marked-unit []       ()
∏-marked-unit (d ∷ fs) zero    f = trans (cong (f zero *_) (∏-marked-no fs (f ∘ suc))) (*-identityʳ (f zero))
∏-marked-unit (d ∷ fs) (suc k) f = ∏-marked-unit fs k (f ∘ suc)

-- A product of ones.
∏-ones : ∀ {m} (h : Fin m → ℕ) → (∀ j → h j ≡ 1) → ∏ h ≡ 1
∏-ones {ℕ.zero}  h _ = refl
∏-ones {ℕ.suc m} h o = trans (cong₂ _*_ (o zero) (∏-ones (h ∘ suc) (o ∘ suc))) refl

-- Only one factor differs from 1.
∏-single : ∀ {n} (B : Fin n) (g : Fin n → ℕ) → (∀ j → B ≡ j ⊎ g j ≡ 1) → ∏ g ≡ g B
∏-single {ℕ.zero}  ()
∏-single {ℕ.suc n} zero    g e = trans (cong (g zero *_) (∏-ones (g ∘ suc) (λ j → other (e (suc j))))) (*-identityʳ (g zero))
  where
  other : ∀ {j x} → _≡_ {A = Fin (ℕ.suc n)} zero (suc j) ⊎ x ≡ 1 → x ≡ 1
  other (inj₂ h) = h
∏-single {ℕ.suc n} (suc B) g e =
  trans (cong₂ _*_ g0 (∏-single B (g ∘ suc) (λ j → shift (e (suc j))))) (*-identityˡ (g (suc B)))
  where
  g0 : g zero ≡ 1
  g0 with e zero
  ... | inj₂ h = h
  shift : ∀ {j x} → _≡_ {A = Fin (ℕ.suc n)} (suc B) (suc j) ⊎ x ≡ 1 → B ≡ j ⊎ x ≡ 1
  shift (inj₁ refl) = inj₁ refl
  shift (inj₂ h)    = inj₂ h
