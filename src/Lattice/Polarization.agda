{-# OPTIONS --safe --without-K #-}
-- Pairing and squared distance of two graded flags from a joint-grade table.
--
-- Data: a table m : ℕ → ℕ → ℕ (the joint multiplicities of `Lattice.JointGrade`) with row marginals
-- Σ_{j<q} mᵢⱼ = Rᵢ and column marginals Σ_{i<p} mᵢⱼ = Sⱼ, and integer grades h (rows) and g (columns). Put
--     pair = Σᵢⱼ mᵢⱼ hᵢ gⱼ,   D2 = Σᵢⱼ mᵢⱼ (hᵢ − gⱼ)²,   norm²(R,h) = Σᵢ Rᵢ hᵢ².
-- Polarization:   D2 = norm²(R,h) + norm²(S,g) − 2·pair.
-- It uses only linearity of finite sums and the marginals.
module Lattice.Polarization where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_; 0ℤ; -_)
open import Data.Integer.Properties using (pos-+; pos-*)
open import Data.Integer.Tactic.RingSolver
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ
open import Lattice.JointGrade using (sumN)

private
  sumZ-pos : ∀ n (f : ℕ → ℕ) → sumZ n (λ j → + f j) ≡ + sumN n f
  sumZ-pos zero f = PE.refl
  sumZ-pos (suc n) f = PE.trans (PE.cong (_+ + f n) (sumZ-pos n f)) (PE.sym (pos-+ (sumN n f) (f n)))

module _ (p q : ℕ) (m : ℕ → ℕ → ℕ) (R S : ℕ → ℕ) (h g : ℕ → ℤ) where

  sum2 : (ℕ → ℕ → ℤ) → ℤ
  sum2 f = sumZ p (λ i → sumZ q (f i))

  pair D2 : ℤ
  pair = sum2 (λ i j → + m i j * h i * g j)
  D2   = sum2 (λ i j → + m i j * ((h i - g j) * (h i - g j)))

  norm²ʳ norm²ᶜ : ℤ
  norm²ʳ = sumZ p (λ i → + R i * h i * h i)
  norm²ᶜ = sumZ q (λ j → + S j * g j * g j)

  sum2-add : ∀ f f′ → sum2 (λ i j → f i j + f′ i j) ≡ sum2 f + sum2 f′
  sum2-add f f′ = PE.trans (sumZ-cong p (λ i _ → sumZ-add q (f i) (f′ i))) (sumZ-add p (λ i → sumZ q (f i)) (λ i → sumZ q (f′ i)))

  sum2-scale : ∀ k f → sum2 (λ i j → k * f i j) ≡ k * sum2 f
  sum2-scale k f = PE.trans (sumZ-cong p (λ i _ → sumZ-scale q k (f i))) (sumZ-scale p k (λ i → sumZ q (f i)))

  module _ (rowM : ∀ i → i <ₙ p → sumN q (m i) ≡ R i) (colM : ∀ j → j <ₙ q → sumN p (λ i → m i j) ≡ S j) where

    rows : sum2 (λ i j → + m i j * h i * h i) ≡ norm²ʳ
    rows = sumZ-cong p λ i i<p →
      PE.trans (sumZ-cong q (λ j _ → ring₁ (+ m i j) (h i)))
        (PE.trans (sumZ-scale q (h i * h i) (λ j → + m i j))
          (PE.trans (PE.cong (λ t → (h i * h i) * t) (PE.trans (sumZ-pos q (m i)) (PE.cong +_ (rowM i i<p))))
            (ring₂ (h i) (+ R i))))
      where ring₁ : ∀ a b → a * b * b ≡ (b * b) * a
            ring₁ = solve-∀
            ring₂ : ∀ b r → (b * b) * r ≡ r * b * b
            ring₂ = solve-∀

    cols : sum2 (λ i j → + m i j * g j * g j) ≡ norm²ᶜ
    cols = PE.trans (sumZ-swap p q (λ i j → + m i j * g j * g j)) (sumZ-cong q λ j j<q →
      PE.trans (sumZ-cong p (λ i _ → ring₁ (+ m i j) (g j)))
        (PE.trans (sumZ-scale p (g j * g j) (λ i → + m i j))
          (PE.trans (PE.cong (λ t → (g j * g j) * t) (PE.trans (sumZ-pos p (λ i → m i j)) (PE.cong +_ (colM j j<q))))
            (ring₂ (g j) (+ S j)))))
      where ring₁ : ∀ a b → a * b * b ≡ (b * b) * a
            ring₁ = solve-∀
            ring₂ : ∀ b r → (b * b) * r ≡ r * b * b
            ring₂ = solve-∀

    -- Polarization identity.
    polarization : D2 ≡ norm²ʳ + norm²ᶜ - (+ 2) * pair
    polarization =
      PE.trans (sumZ-cong p λ i _ → sumZ-cong q λ j _ → expand (+ m i j) (h i) (g j))
        (PE.trans (sum2-add _ _)
          (PE.trans (PE.cong₂ _+_ rows (PE.trans (sum2-add _ _) (PE.cong₂ _+_ cols (sum2-scale (- + 2) (λ i j → + m i j * h i * g j)))))
            (final norm²ʳ norm²ᶜ pair)))
      where
      expand : ∀ a b c → a * ((b - c) * (b - c)) ≡ a * b * b + (a * c * c + (- (+ 2)) * (a * b * c))
      expand = solve-∀
      final : ∀ x y z → x + (y + (- (+ 2)) * z) ≡ x + y - (+ 2) * z
      final = solve-∀

-- D2 is symmetric under exchanging the two flags: transposing the table and swapping the grades.
D2-transpose : ∀ (p q : ℕ) (m : ℕ → ℕ → ℕ) (R S : ℕ → ℕ) (h g : ℕ → ℤ) →
               D2 p q m R S h g ≡ D2 q p (λ j i → m i j) S R g h
D2-transpose p q m R S h g =
  PE.trans (sumZ-swap p q (λ i j → + m i j * ((h i - g j) * (h i - g j))))
    (sumZ-cong q λ j _ → sumZ-cong p λ i _ → sym′ (+ m i j) (h i) (g j))
  where sym′ : ∀ a b c → a * ((b - c) * (b - c)) ≡ a * ((c - b) * (c - b))
        sym′ = solve-∀

-- The squared distance is nonnegative: it is a sum of nonnegative terms mᵢⱼ·(hᵢ − gⱼ)².
private
  open import Data.Integer.Base using (-[1+_]; +≤+) renaming (_≤_ to _≤ᶻ_)
  open import Data.Integer.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; *-monoˡ-≤-nonNeg; *-zeroʳ; +-identityʳ)
  open import Data.Nat.Base using (z≤n)
  open import Data.Nat.Properties using (m<n⇒m<1+n; n<1+n)

  sumZ-nonneg : ∀ n (f : ℕ → ℤ) → (∀ i → i <ₙ n → 0ℤ ≤ᶻ f i) → 0ℤ ≤ᶻ sumZ n f
  sumZ-nonneg zero f _ = ≤-refl
  sumZ-nonneg (suc n) f h = ≤-trans (≤-reflexive (PE.sym (+-identityʳ 0ℤ)))
    (+-mono-≤ (sumZ-nonneg n f (λ i lt → h i (m<n⇒m<1+n lt))) (h n (n<1+n n)))

  sq : ∀ x → 0ℤ ≤ᶻ x * x
  sq (+ n) = ≤-trans (+≤+ z≤n) (≤-reflexive (pos-* n n))
  sq -[1+ n ] = ≤-trans (+≤+ z≤n) (≤-reflexive (PE.trans (pos-* (suc n) (suc n)) (negsq n)))
    where negsq : ∀ n → + (suc n) * + (suc n) ≡ -[1+ n ] * -[1+ n ]
          negsq n = PE.refl

D2-nonneg : ∀ (p q : ℕ) (m : ℕ → ℕ → ℕ) (R S : ℕ → ℕ) (h g : ℕ → ℤ) → 0ℤ ≤ᶻ D2 p q m R S h g
D2-nonneg p q m R S h g = sumZ-nonneg p _ λ i _ → sumZ-nonneg q _ λ j _ →
  ≤-trans (≤-reflexive (PE.sym (*-zeroʳ (+ m i j)))) (*-monoˡ-≤-nonNeg (+ m i j) (sq (h i - g j)))
