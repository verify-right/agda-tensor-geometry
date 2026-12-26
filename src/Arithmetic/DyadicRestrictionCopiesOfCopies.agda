{-# OPTIONS --safe --without-K #-}
-- m·m′ direct copies of Z restrict to m copies of m′ copies of Z, by selector matrices (height 0):
--     copiesCopies : SelRestricts (copies (m · m′) Z) (copies m (copies m′ Z))
-- Proof: copies (a + b) Z ⪰ direct (copies a Z) (copies b Z) (`copies-add`, by induction on a with associativity of
-- the direct sum, `SelRestricts-assoc`), then induction on m using `SelRestricts-direct`.
module Arithmetic.DyadicRestrictionCopiesOfCopies where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc)
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionAssoc
open import Arithmetic.DyadicRestrictionCopies using (copiesMaps; copies-act)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct; left; right)

private variable
  ds : Shape

zipAB : ∀ (f g : ℕ → ℕ) ds → Zip _+ₙ_ (map f ds) (map g ds) (map (λ d → f d +ₙ g d) ds)
zipAB f g []       = end
zipAB f g (d ∷ ds) = leg (zipAB f g ds)

zipPre : ∀ (g : ℕ → ℕ) ds → Zip _+ₙ_ ds (map g ds) (map (λ d → d +ₙ g d) ds)
zipPre g []       = end
zipPre g (d ∷ ds) = leg (zipPre g ds)

------------------------------------------------------------------------
-- Zero copies are a unit

right-0 : ∀ b ds → right (zipAB (0 ×ₙ_) (b ×ₙ_) ds) ≋ᵐ idMaps (map (b ×ₙ_) ds)
right-0 b []       = []
right-0 b (d ∷ ds) = (λ i j → refl) ∷ right-0 b ds

left-0 : ∀ b ds (O : Tensor (map (0 ×ₙ_) ds)) → (∀ x → O x ≡ 0ℚ) →
  ∀ x → act (left (zipAB (0 ×ₙ_) (b ×ₙ_) ds)) O x ≡ 0ℚ
left-0 b []       O z tt       = z tt
left-0 b (d ∷ ds) O z (j , js) = refl

copies-unit : ∀ b (Z : Tensor ds) →
  SelRestricts (copies b Z) (direct (zipAB (0 ×ₙ_) (b ×ₙ_) _) (copies 0 Z) (copies b Z))
copies-unit {ds} b Z = restricts (idMaps _) eq , SelMaps-id _
  where
  eq : ∀ x → act (idMaps _) (copies b Z) x ≡ direct (zipAB (0 ×ₙ_) (b ×ₙ_) ds) (copies 0 Z) (copies b Z) x
  eq x = trans (act-id _ (copies b Z) x)
    (sym (trans (cong₂ ℚ._+_ (left-0 b ds (copies 0 Z) (λ _ → refl) x)
                 (trans (act-cong {As = right (zipAB (0 ×ₙ_) (b ×ₙ_) ds)} (right-0 b ds) (λ _ → refl) x) (act-id _ (copies b Z) x)))
                (QP.+-identityˡ _)))
