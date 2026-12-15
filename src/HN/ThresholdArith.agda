{-# OPTIONS --safe --without-K #-}
-- Integer cross-multiplication lemmas for slope comparison against a threshold P/Q.
--
-- X, T are the degree and rank increments of an element above the base of a step, (d, r) those of
-- the step itself, so  r·X ≤ d·T  says "slope(x) ≤ slope of the step".
--   le-bound    slope of the step ≤ P/Q   ⇒  Q·X ≤ P·T
--   le-bound<   same, strictly when slope < P/Q and T > 0
--   ge-increment slope of the step ≥ P/Q and T ≤ r  ⇒  Q·X − P·T ≤ Q·d − P·r
--   ge-increment< strictly when slope > P/Q and T < r
-- All are proved by multiplying by r > 0 and cancelling.
module HN.ThresholdArith where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; positive; nonNegative; +<+) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-reflexive; <-≤-trans; ≤-<-trans; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-monoˡ-<-pos; *-monoʳ-<-pos; *-cancelˡ-≤-pos; *-cancelˡ-<-nonNeg; i≤j⇒i-j≤0; i-j≤0⇒i≤j; ≤-<-trans; +-mono-≤; neg-mono-≤)
open import Data.Integer.Tactic.RingSolver
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

private
  ring₄ : ∀ Q r X P T → r * ((Q * X) - (P * T)) ≡ (Q * (r * X)) - (P * (r * T))
  ring₄ = solve-∀
  ring₅ : ∀ Q d T P r → (Q * (d * T)) - (P * (r * T)) ≡ T * ((Q * d) - (P * r))
  ring₅ = solve-∀
  ring₁ : ∀ r X Q → r * (X * Q) ≡ Q * (r * X)
  ring₁ = solve-∀
  ring₂ : ∀ d T Q → Q * (d * T) ≡ (d * Q) * T
  ring₂ = solve-∀
  ring₃ : ∀ P r T → (P * r) * T ≡ r * (P * T)
  ring₃ = solve-∀

-- Multiply an inequality through by r > 0 and cancel.
cancel-r : ∀ (r A B : ℤ) → 0ℤ <ᶻ r → r * A ≤ᶻ r * B → A ≤ᶻ B
cancel-r r A B 0<r h = *-cancelˡ-≤-pos A B r {{positive 0<r}} h

cancel-r< : ∀ (r A B : ℤ) → 0ℤ <ᶻ r → r * A <ᶻ r * B → A <ᶻ B
cancel-r< r A B 0<r h = *-cancelˡ-<-nonNeg r {{nonNegative (Data.Integer.Properties.<⇒≤ 0<r)}} h

le-bound : ∀ (d P X T r : ℤ) (Q : ℕ) → 0ℤ <ᶻ r → 0ℤ ≤ᶻ T → r * X ≤ᶻ d * T → d * (+ Q) ≤ᶻ P * r → X * (+ Q) ≤ᶻ P * T
le-bound d P X T r Q 0<r 0≤T h s = cancel-r r _ _ 0<r
  (≤-trans (≤-reflexive (ring₁ r X (+ Q))) (≤-trans (*-monoˡ-≤-nonNeg (+ Q) h)
    (≤-trans (≤-reflexive (ring₂ d T (+ Q))) (≤-trans (*-monoʳ-≤-nonNeg T {{nonNegative 0≤T}} s) (≤-reflexive (ring₃ P r T))))))

le-bound< : ∀ (d P X T r : ℤ) (Q : ℕ) → 0ℤ <ᶻ r → 0ℤ <ᶻ T → r * X ≤ᶻ d * T → d * (+ Q) <ᶻ P * r → X * (+ Q) <ᶻ P * T
le-bound< d P X T r Q 0<r 0<T h s = cancel-r< r _ _ 0<r
  (<-≤-trans (≤-<-trans (≤-trans (≤-reflexive (ring₁ r X (+ Q))) (≤-trans (*-monoˡ-≤-nonNeg (+ Q) h) (≤-reflexive (ring₂ d T (+ Q)))))
                        (*-monoʳ-<-pos T {{positive 0<T}} s))
             (≤-reflexive (ring₃ P r T)))

open import Data.Integer.Properties using (+-monoˡ-≤; +-monoʳ-≤; neg-mono-≤)
private
  minus-mono : ∀ {u v : ℤ} (w : ℤ) → u ≤ᶻ v → (u - w) ≤ᶻ (v - w)
  minus-mono w h = +-monoˡ-≤ (Data.Integer.Base.- w) h

ge-increment : ∀ (d P X T r : ℤ) (Q : ℕ) → 0ℤ <ᶻ r → r * X ≤ᶻ d * T → P * r ≤ᶻ d * (+ Q) → T ≤ᶻ r →
               ((+ Q) * X - P * T) ≤ᶻ ((+ Q) * d - P * r)
ge-increment d P X T r Q 0<r h s T≤r = cancel-r r _ _ 0<r
  (≤-trans (≤-reflexive (ring₄ (+ Q) r X P T))
    (≤-trans (minus-mono (P * (r * T)) (*-monoˡ-≤-nonNeg (+ Q) h))
      (≤-trans (≤-reflexive (ring₅ (+ Q) d T P r)) (*-monoʳ-≤-nonNeg′ T≤r))))
  where
  c : ℤ
  c = (+ Q) * d - P * r
  0≤c : 0ℤ ≤ᶻ c
  0≤c = Data.Integer.Properties.i≤j⇒0≤j-i (≤-trans s (≤-reflexive (ring₇ d (+ Q))))
    where ring₇ : ∀ d Q → d * Q ≡ Q * d
          ring₇ = solve-∀
  *-monoʳ-≤-nonNeg′ : T ≤ᶻ r → T * c ≤ᶻ r * c
  *-monoʳ-≤-nonNeg′ le = *-monoʳ-≤-nonNeg c {{nonNegative 0≤c}} le

ge-increment< : ∀ (d P X T r : ℤ) (Q : ℕ) → 0ℤ <ᶻ r → r * X ≤ᶻ d * T → P * r <ᶻ d * (+ Q) → T <ᶻ r →
                ((+ Q) * X - P * T) <ᶻ ((+ Q) * d - P * r)
ge-increment< d P X T r Q 0<r h s T<r = cancel-r< r _ _ 0<r
  (≤-<-trans (≤-trans (≤-reflexive (ring₄ (+ Q) r X P T))
    (≤-trans (minus-mono (P * (r * T)) (*-monoˡ-≤-nonNeg (+ Q) h)) (≤-reflexive (ring₅ (+ Q) d T P r))))
    (*-monoʳ-<-pos ((+ Q) * d - P * r) {{positive 0<c}} T<r))
  where
  0<c : 0ℤ <ᶻ ((+ Q) * d - P * r)
  0<c = PE.subst (_<ᶻ ((+ Q) * d - P * r)) (Data.Integer.Properties.+-inverseʳ (P * r))
            (Data.Integer.Properties.+-monoˡ-< (Data.Integer.Base.- (P * r)) (<-≤-trans s (≤-reflexive (ring₇ d (+ Q)))))
    where ring₇ : ∀ d Q → d * Q ≡ Q * d
          ring₇ = solve-∀
