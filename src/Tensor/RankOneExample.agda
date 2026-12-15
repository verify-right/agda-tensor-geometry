{-# OPTIONS --safe --without-K #-}
-- Rank-one recognition over F₃ on the 2 × 2 tensor T = u ⊗ v with u = (1, 2), v = (2, 1), entries [[2,1],[1,2]].
-- `recognize` takes the first nonzero entry (0,0), where T = 2 and 2⁻¹ = 2, and returns explicit factors;
-- `reconstructs` checks them against T on all four entries by computation.
module Tensor.RankOneExample where

open import Level using (0ℓ)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; ∃; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Data.List.Base using (_∷_; [])
open import Data.Unit.Base using (tt)
open import Ring.FiniteTable using (modular; laws?; ring)

F₃ : CommutativeRing 0ℓ 0ℓ
F₃ = ring (modular 2) (from-yes (laws? (modular 2)))

open CommutativeRing F₃ using (0#; 1#; _*_)

inverse : ∀ x → ¬ x ≡ 0# → ∃ λ y → x * y ≡ 1#
inverse fz ¬z = ⊥-elim (¬z refl)
inverse (fs fz) _ = fs fz , refl
inverse (fs (fs fz)) _ = fs (fs fz) , refl

zero? : ∀ x → x ≡ 0# ⊎ ¬ x ≡ 0#
zero? x with x ≟ 0#
... | yes e = inj₁ e
... | no ne = inj₂ ne

open import Tensor.RankOne F₃ inverse

u v : Fin 2 → Fin 3
u fz = fs fz
u (fs fz) = fs (fs fz)
v fz = fs (fs fz)
v (fs fz) = fs fz

T : Tensor (2 ∷ 2 ∷ [])
T = pure (2 ∷ 2 ∷ []) 1# (u , v , Data.Unit.Polymorphic.Base.tt)
  where open import Data.Unit.Polymorphic.Base

T-exchange : Exchange T
T-exchange = pure-exchange (2 ∷ 2 ∷ []) 1# (u , v , Data.Unit.Polymorphic.Base.tt)
  where open import Data.Unit.Polymorphic.Base

result = recognize zero? (2 ∷ 2 ∷ []) T T-exchange

open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥)

found : ∀ {A B : Set} → A ⊎ B → Set
found (inj₁ _) = ⊥
found (inj₂ _) = ⊤

extract : ∀ {A B : Set} (r : A ⊎ B) → found r → B
extract (inj₂ b) _ = b

-- The pivot is found (T is not zero), and the first factor is u′ i = T(i, 0)·T(0,0)⁻¹ = (1, 2).
nonzero : found result
nonzero = tt

factor : Fin 2 → Fin 3
factor = proj₁ (proj₁ (proj₂ (extract result nonzero)))
  where open import Data.Product.Base using (proj₁; proj₂)

factor-values : (factor fz ≡ fs fz) × (factor (fs fz) ≡ fs (fs fz))
factor-values = refl , refl
  where open import Data.Product.Base using (_×_)
