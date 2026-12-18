{-# OPTIONS --safe --without-K #-}
-- Weighted Cauchy–Schwarz for double sums with natural weights:
--     (Σᵢⱼ mᵢⱼ aᵢⱼ)² ≤ (Σᵢⱼ mᵢⱼ)(Σᵢⱼ mᵢⱼ aᵢⱼ²).
-- Proof without square roots or induction: with W = Σ m, S = Σ m a, Q = Σ m a²,
--     0 ≤ Σ m (W a − S)² = W² Q − W S²  =  W (W Q − S²),
-- so S² ≤ W Q when W > 0; when W = 0 every mᵢⱼ = 0 and S = 0.
module Finite.WeightedCS where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; -[1+_]; +≤+) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-reflexive; *-monoˡ-≤-nonNeg; *-zeroʳ; *-cancelˡ-≤-pos; 0≤i-j⇒j≤i; i≤j⇒0≤j-i)
open import Data.Integer.Tactic.RingSolver
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ
open import Lattice.PolarizationZero using (sumZ-nonneg; sumZ-zero; square-nonneg)

private
  sum2 : ℕ → ℕ → (ℕ → ℕ → ℤ) → ℤ
  sum2 p q f = sumZ p (λ i → sumZ q (f i))

  sum2-cong : ∀ p q {f g} → (∀ i j → i <ₙ p → j <ₙ q → f i j ≡ g i j) → sum2 p q f ≡ sum2 p q g
  sum2-cong p q e = sumZ-cong p λ i i<p → sumZ-cong q λ j j<q → e i j i<p j<q

  sum2-add : ∀ p q f g → sum2 p q (λ i j → f i j + g i j) ≡ sum2 p q f + sum2 p q g
  sum2-add p q f g = PE.trans (sumZ-cong p (λ i _ → sumZ-add q (f i) (g i))) (sumZ-add p (λ i → sumZ q (f i)) (λ i → sumZ q (g i)))

  sum2-sub : ∀ p q f g → sum2 p q (λ i j → f i j - g i j) ≡ sum2 p q f - sum2 p q g
  sum2-sub p q f g = PE.trans (sumZ-cong p (λ i _ → sumZ-sub q (f i) (g i))) (sumZ-sub p (λ i → sumZ q (f i)) (λ i → sumZ q (g i)))

  sum2-scale : ∀ p q k f → sum2 p q (λ i j → k * f i j) ≡ k * sum2 p q f
  sum2-scale p q k f = PE.trans (sumZ-cong p (λ i _ → sumZ-scale q k (f i))) (sumZ-scale p k (λ i → sumZ q (f i)))

  zz : ∀ Q → 0ℤ * 0ℤ ≡ 0ℤ * Q
  zz = solve-∀

  core : ∀ (W S Q : ℤ) → 0ℤ ≤ᶻ W → 0ℤ ≤ᶻ W * (W * Q - S * S) → (W ≡ 0ℤ → S ≡ 0ℤ) → S * S ≤ᶻ W * Q
  core (+ zero) S Q _ _ z = PE.subst (λ s → s * s ≤ᶻ + 0 * Q) (PE.sym (z PE.refl)) (≤-reflexive (zz Q))
  core (+ suc n) S Q _ nn _ = 0≤i-j⇒j≤i (*-cancelˡ-≤-pos 0ℤ (+ suc n * Q - S * S) (+ suc n) (≤-trans (≤-reflexive (*-zeroʳ (+ suc n))) nn))
  core -[1+ n ] S Q () _ _

  expand : ∀ (W m a S : ℤ) → m * ((W * a - S) * (W * a - S)) ≡ (W * W) * (m * (a * a)) - ((+ 2) * W * S) * (m * a) + (S * S) * m
  expand = solve-∀

  final : ∀ W Q S → (W * W) * Q - ((+ 2) * W * S) * S + (S * S) * W ≡ W * (W * Q - S * S)
  final = solve-∀

  sum-zeros : ∀ n → sumZ n (λ _ → 0ℤ) ≡ 0ℤ
  sum-zeros zero = PE.refl
  sum-zeros (suc n) = PE.trans (PE.cong (λ t → t + 0ℤ) (sum-zeros n)) PE.refl

-- (Σ m a)² ≤ (Σ m)(Σ m a²), the double sums over i < p, j < q.
weighted-cs : ∀ p q (m : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℤ) →
  sum2 p q (λ i j → + m i j * a i j) * sum2 p q (λ i j → + m i j * a i j)
  ≤ᶻ sum2 p q (λ i j → + m i j) * sum2 p q (λ i j → + m i j * (a i j * a i j))
weighted-cs p q m a = core W S Q W≥0 nn W0
  where
  W S Q : ℤ
  W = sum2 p q (λ i j → + m i j)
  S = sum2 p q (λ i j → + m i j * a i j)
  Q = sum2 p q (λ i j → + m i j * (a i j * a i j))
  nonneg-m : ∀ i j → 0ℤ ≤ᶻ + m i j
  nonneg-m i j = +≤+ ℕ.z≤n
  W≥0 : 0ℤ ≤ᶻ W
  W≥0 = sumZ-nonneg p _ λ i _ → sumZ-nonneg q _ λ j _ → nonneg-m i j
  T : ℤ
  T = sum2 p q (λ i j → + m i j * ((W * a i j - S) * (W * a i j - S)))
  T≥0 : 0ℤ ≤ᶻ T
  T≥0 = sumZ-nonneg p _ λ i _ → sumZ-nonneg q _ λ j _ →
    ≤-trans (≤-reflexive (PE.sym (*-zeroʳ (+ m i j)))) (*-monoˡ-≤-nonNeg (+ m i j) (square-nonneg (W * a i j - S)))
  X Y Z : ℕ → ℕ → ℤ
  X i j = (W * W) * (+ m i j * (a i j * a i j))
  Y i j = ((+ 2) * W * S) * (+ m i j * a i j)
  Z i j = (S * S) * + m i j
  T-eq : T ≡ W * (W * Q - S * S)
  T-eq = PE.trans (sum2-cong p q (λ i j _ _ → expand W (+ m i j) (a i j) S))
    (PE.trans (sum2-add p q (λ i j → X i j - Y i j) Z)
      (PE.trans (PE.cong₂ _+_ (sum2-sub p q X Y) PE.refl)
        (PE.trans (PE.cong₂ (λ x y → x + y) (PE.cong₂ _-_ (sum2-scale p q (W * W) (λ i j → + m i j * (a i j * a i j)))
                                                          (sum2-scale p q ((+ 2) * W * S) (λ i j → + m i j * a i j)))
                                           (sum2-scale p q (S * S) (λ i j → + m i j)))
          (final W Q S))))
  nn : 0ℤ ≤ᶻ W * (W * Q - S * S)
  nn = PE.subst (0ℤ ≤ᶻ_) T-eq T≥0
  W0 : W ≡ 0ℤ → S ≡ 0ℤ
  W0 w0 = PE.trans (sumZ-cong p λ i i<p → PE.trans (sumZ-cong q λ j j<q → PE.cong (_* a i j) (cell i j i<p j<q)) (rowZ i)) (sum-zeros p)
    where
    row : ∀ i → i <ₙ p → sumZ q (λ j → + m i j) ≡ 0ℤ
    row = sumZ-zero p (λ i → sumZ q (λ j → + m i j)) (λ i _ → sumZ-nonneg q _ λ j _ → nonneg-m i j) w0
    cell : ∀ i j → i <ₙ p → j <ₙ q → + m i j ≡ 0ℤ
    cell i j i<p j<q = sumZ-zero q (λ j → + m i j) (λ j _ → nonneg-m i j) (row i i<p) j j<q
    rowZ : ∀ i → sumZ q (λ j → 0ℤ * a i j) ≡ 0ℤ
    rowZ i = PE.trans (sumZ-cong q λ j _ → z (a i j)) (sum-zeros q)
      where z : ∀ x → 0ℤ * x ≡ 0ℤ
            z = solve-∀
