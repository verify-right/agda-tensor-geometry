{-# OPTIONS --safe --without-K #-}
-- Markov inequality for finite weighted sums of rationals, in
-- multiplied form: B · (mass of {vᵢ > B}) ≤ Σ wᵢvᵢ.
module Arithmetic.FiniteMarkov where

open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; _+_; _*_; _≤_; _<_; nonNegative)
import Data.Rational.Properties as R
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Arithmetic.FiniteAverage using (wdot; Nonneg)

-- Σ { wᵢ : vᵢ > B }
tailMass : ∀ {n} → ℚ → Vec ℚ n → Vec ℚ n → ℚ
tailMass B []       []       = 0ℚ
tailMass B (w ∷ ws) (v ∷ vs) with B R.<? v
... | yes _ = w + tailMass B ws vs
... | no  _ = tailMass B ws vs

private
  mulMono : ∀ {a x y} → 0ℚ ≤ a → x ≤ y → a * x ≤ a * y
  mulMono {a} 0≤a x≤y = R.*-monoˡ-≤-nonNeg a {{nonNegative 0≤a}} x≤y

  e₁ : ∀ B w T → B * (w + T) ≡ w * B + B * T
  e₁ = solve-∀

    -- x ≤ y + x when 0 ≤ y.
  ≤-addˡ : ∀ {x y} → 0ℚ ≤ y → x ≤ y + x
  ≤-addˡ {x} {y} 0≤y = R.≤-trans (R.≤-reflexive (sym (R.+-identityˡ x))) (R.+-monoˡ-≤ x 0≤y)

markov : ∀ {n} (B : ℚ) (w v : Vec ℚ n) → Nonneg w → Nonneg v →
         B * tailMass B w v ≤ wdot w v
markov B []       []       _ _ = R.≤-reflexive (R.*-zeroʳ B)
markov B (w ∷ ws) (v ∷ vs) (pw ∷ pws) (pv ∷ pvs) with B R.<? v
... | yes B<v = R.≤-trans (R.≤-reflexive (e₁ B w (tailMass B ws vs)))
                  (R.+-mono-≤ (mulMono pw (R.<⇒≤ B<v)) (markov B ws vs pws pvs))
... | no _ = R.≤-trans (markov B ws vs pws pvs)
               (≤-addˡ (R.≤-trans (R.≤-reflexive (sym (R.*-zeroʳ w))) (mulMono pw pv)))
