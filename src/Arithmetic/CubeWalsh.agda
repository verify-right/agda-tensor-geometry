{-# OPTIONS --safe --without-K #-}
-- Walsh–Hadamard transform on the Boolean cube over ℚ: character
-- orthogonality, the inversion formula W∘W = 2ⁿ·id and Parseval.
-- χ_S(x) = (−1)^|S∩x|.  Reference: R. O'Donnell, Analysis of Boolean
-- Functions (2014), §1.2–1.4.
module Arithmetic.CubeWalsh where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeSums

pow2 : ℕ → ℚ
pow2 zero    = 1ℚ
pow2 (suc n) = (1ℚ + 1ℚ) * pow2 n

-- One coordinate of the character: −1 exactly when both bits are set.
sgn : Bool → Bool → ℚ
sgn true  true  = - 1ℚ
sgn true  false = 1ℚ
sgn false _     = 1ℚ

sgn-sym : ∀ s x → sgn s x ≡ sgn x s
sgn-sym true  true  = refl
sgn-sym true  false = refl
sgn-sym false true  = refl
sgn-sym false false = refl

χ : ∀ {n} → Cube n → Cube n → ℚ
χ []       []       = 1ℚ
χ (s ∷ S) (x ∷ X) = sgn s x * χ S X

χ-sym : ∀ {n} (S X : Cube n) → χ S X ≡ χ X S
χ-sym []       []       = refl
χ-sym (s ∷ S) (x ∷ X) = cong₂ _*_ (sgn-sym s x) (χ-sym S X)

private
  scale² : ∀ m (p q : ℚ) (f g : Cube m → ℚ) →
           sumV (λ x → (p * f x) * (q * g x)) ≡ (p * q) * sumV (λ x → f x * g x)
  scale² m p q f g = trans (sumV-cong {m} (λ x → ring p q (f x) (g x))) (sumV-scale m (p * q) (λ x → f x * g x))
    where ring : ∀ p q a b → (p * a) * (q * b) ≡ (p * q) * (a * b)
          ring = solve-∀
  lA : ∀ P d → (1ℚ * 1ℚ) * (P * d) + (1ℚ * 1ℚ) * (P * d) ≡ ((1ℚ + 1ℚ) * P) * d
  lA = solve-∀
  lB : ∀ P d → (1ℚ * 1ℚ) * (P * d) + ((- 1ℚ) * (- 1ℚ)) * (P * d) ≡ ((1ℚ + 1ℚ) * P) * d
  lB = solve-∀
  lC : ∀ O P → (1ℚ * 1ℚ) * O + (1ℚ * (- 1ℚ)) * O ≡ ((1ℚ + 1ℚ) * P) * 0ℚ
  lC = solve-∀
  lD : ∀ O P → (1ℚ * 1ℚ) * O + ((- 1ℚ) * 1ℚ) * O ≡ ((1ℚ + 1ℚ) * P) * 0ℚ
  lD = solve-∀

-- WA-2: Σₓ χ_S(x) χ_T(x) = 2ⁿ · [S = T].
orthogonality : ∀ {n} (S T : Cube n) → sumV (λ x → χ S x * χ T x) ≡ pow2 n * δ S T
orthogonality []       []       = refl
orthogonality {suc n} (s ∷ S) (t ∷ T) = go s t
  where
  O = sumV (λ x → χ S x * χ T x)
  two : ∀ s t → sumV (λ x → χ (s ∷ S) x * χ (t ∷ T) x)
                ≡ (sgn s false * sgn t false) * O + (sgn s true * sgn t true) * O
  two s t = cong₂ _+_ (scale² n (sgn s false) (sgn t false) (χ S) (χ T))
                      (scale² n (sgn s true) (sgn t true) (χ S) (χ T))
  rw : ∀ a b → a * O + b * O ≡ a * (pow2 n * δ S T) + b * (pow2 n * δ S T)
  rw a b = cong₂ _+_ (cong (a *_) (orthogonality S T)) (cong (b *_) (orthogonality S T))
  go : ∀ s t → sumV (λ x → χ (s ∷ S) x * χ (t ∷ T) x) ≡ pow2 (suc n) * δ (s ∷ S) (t ∷ T)
  go false false = trans (two false false) (trans (rw (1ℚ * 1ℚ) (1ℚ * 1ℚ)) (lA (pow2 n) (δ S T)))
  go true  true  = trans (two true true)   (trans (rw (1ℚ * 1ℚ) ((- 1ℚ) * (- 1ℚ))) (lB (pow2 n) (δ S T)))
  go false true  = trans (two false true)  (lC O (pow2 n))
  go true  false = trans (two true false)  (lD O (pow2 n))

-- The transform.
W : ∀ {n} → (Cube n → ℚ) → Cube n → ℚ
W f S = sumV (λ x → χ S x * f x)

-- WA-1 (inversion): W (W f) = 2ⁿ f.
W-W : ∀ {n} (f : Cube n → ℚ) (S : Cube n) → W (W f) S ≡ pow2 n * f S
W-W {n} f S =
  trans (sumV-cong {n} (λ T → sym (sumV-scale n (χ S T) (λ x → χ T x * f x))))
  (trans (sumV-swap n n (λ T x → χ S T * (χ T x * f x)))
  (trans (sumV-cong {n} (λ x →
            trans (sumV-cong {n} (λ T → trans (cong (λ u → χ S T * (u * f x)) (χ-sym T x)) (rearr (χ S T) (χ x T) (f x))))
            (trans (sumV-scale n (f x) (λ T → χ S T * χ x T))
                   (cong (f x *_) (orthogonality S x)))))
  (trans (sumV-cong {n} (λ x → shift (f x) (pow2 n) (δ S x)))
  (trans (sumV-scale n (pow2 n) (λ x → δ S x * f x)) (cong (pow2 n *_) (δ-apply f S))))))
  where
  rearr : ∀ a b c → a * (b * c) ≡ c * (a * b)
  rearr = solve-∀
  shift : ∀ c P d → c * (P * d) ≡ P * (d * c)
  shift = solve-∀

-- WA-3 (Parseval, polarized): Σ_S Ŵf(S)·Ŵg(S) = 2ⁿ Σₓ f(x)g(x).
parseval : ∀ {n} (f g : Cube n → ℚ) →
  sumV (λ S → W f S * W g S) ≡ pow2 n * sumV (λ x → f x * g x)
parseval {n} f g =
  trans (sumV-cong {n} (λ S → trans (QP.*-comm (W f S) (W g S)) (sym (sumV-scale n (W g S) (λ x → χ S x * f x)))))
  (trans (sumV-swap n n (λ S x → W g S * (χ S x * f x)))
  (trans (sumV-cong {n} (λ x →
            trans (sumV-cong {n} (λ S → trans (cong (λ u → W g S * (u * f x)) (χ-sym S x)) (rearr (W g S) (χ x S) (f x))))
            (trans (sumV-scale n (f x) (λ S → χ x S * W g S))
                   (cong (f x *_) (W-W g x)))))
  (trans (sumV-cong {n} (λ x → shift (f x) (pow2 n) (g x)))
         (sumV-scale n (pow2 n) (λ x → f x * g x)))))
  where
  rearr : ∀ a b c → a * (b * c) ≡ c * (b * a)
  rearr = solve-∀
  shift : ∀ c P d → c * (P * d) ≡ P * (c * d)
  shift = solve-∀
