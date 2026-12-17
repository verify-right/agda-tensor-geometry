{-# OPTIONS --safe --without-K #-}
-- Euler characteristic of a finite complex from rank–nullity data (corrected inclusion–exclusion).
-- Chain dimensions c₀,…,c_n, boundary ranks r₀,…,r_{n+1} with r₀ = r_{n+1} = 0, and homology dimensions h with
--   c_s = h_s + r_s + r_{s+1}                    (rank–nullity in degree s).
-- Then Σ_{s≤n} (−1)^s c_s = Σ_{s≤n} (−1)^s h_s   (`euler`).
-- For the subspace deletion complex of A₁,…,A_n ⊆ X (`Algebra.DeletionComplex`), c_s = Σ_{|U|=s} dim ∩_{i∈U} A_i,
-- so the left side is the inclusion–exclusion sum dim X − Σ dim A_i + Σ dim A_ij − ⋯ and the right side is its
-- homological correction.
module Algebra.EulerCharacteristic where

open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -_; _+_; 0ℤ)
open import Data.Integer.Properties using (+-assoc; +-comm; +-identityʳ; neg-distrib-+; +-inverseʳ; neg-involutive; pos-+)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- (−1)^s · x
signed : ℕ → ℤ → ℤ
signed zero x = x
signed (suc s) x = - signed s x

χ : ℕ → (ℕ → ℕ) → ℤ
χ zero f = + f 0
χ (suc n) f = χ n f + signed (suc n) (+ f (suc n))

private
  signed-+ : ∀ s x y → signed s (x + y) ≡ signed s x + signed s y
  signed-+ zero x y = refl
  signed-+ (suc s) x y = trans (cong -_ (signed-+ s x y)) (neg-distrib-+ (signed s x) (signed s y))

  χ-+ : ∀ n f g → χ n (λ s → f s N.+ g s) ≡ χ n f + χ n g
  χ-+ zero f g = pos-+ (f 0) (g 0)
  χ-+ (suc n) f g = trans (cong₂ _+_ (χ-+ n f g) (trans (cong (signed (suc n)) (pos-+ (f (suc n)) (g (suc n))))
    (signed-+ (suc n) (+ f (suc n)) (+ g (suc n))))) (swap (χ n f) (χ n g) _ _)
    where
    swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    swap = solve-∀

  -- Telescoping: χ n r + χ n (r ∘ suc) = r 0 + (−1)^n r (n+1).
  telescope : ∀ n (r : ℕ → ℕ) → χ n r + χ n (λ s → r (suc s)) ≡ + r 0 + signed n (+ r (suc n))
  telescope zero r = refl
  telescope (suc n) r = trans (step (χ n r) (χ n (λ s → r (suc s))) (signed (suc n) (+ r (suc n))) (signed (suc n) (+ r (suc (suc n)))))
    (trans (cong (λ t → t + signed (suc n) (+ r (suc n)) + signed (suc n) (+ r (suc (suc n)))) (telescope n r))
    (cancel (+ r 0) (signed n (+ r (suc n))) (signed (suc n) (+ r (suc (suc n))))))
    where
    step : ∀ a b x y → (a + x) + (b + y) ≡ (a + b) + x + y
    step = solve-∀
    cancel : ∀ a u y → a + u + (- u) + y ≡ a + y
    cancel = solve-∀

euler : ∀ n (c h r : ℕ → ℕ) → r 0 ≡ 0 → r (suc n) ≡ 0 →
  (∀ s → c s ≡ h s N.+ r s N.+ r (suc s)) → χ n c ≡ χ n h
euler n c h r r0 rn eq =
  trans (χ-cong n (λ s → eq s))
  (trans (χ-+ n (λ s → h s N.+ r s) (λ s → r (suc s)))
  (trans (cong (_+ χ n (λ s → r (suc s))) (χ-+ n h r))
  (trans (+-assoc (χ n h) (χ n r) _)
  (trans (cong (_+_ (χ n h)) (trans (telescope n r) (ends (r 0) (r (suc n)) r0 rn)))
  (+-identityʳ (χ n h))))))
  where
  χ-cong : ∀ n {f g : ℕ → ℕ} → (∀ s → f s ≡ g s) → χ n f ≡ χ n g
  χ-cong zero e = cong +_ (e 0)
  χ-cong (suc n) e = cong₂ _+_ (χ-cong n e) (cong (λ t → signed (suc n) (+ t)) (e (suc n)))
  ends : ∀ a b → a ≡ 0 → b ≡ 0 → + a + signed n (+ b) ≡ 0ℤ
  ends .0 .0 refl refl = cong (_+_ (+ 0)) (signed-zero n)
    where
    signed-zero : ∀ s → signed s (+ 0) ≡ 0ℤ
    signed-zero zero = refl
    signed-zero (suc s) = cong -_ (signed-zero s)
