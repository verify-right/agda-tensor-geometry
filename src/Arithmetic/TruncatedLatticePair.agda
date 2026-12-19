{-# OPTIONS --safe --without-K #-}
-- Pairs of diagonal lattices over R = F_q[t]/(t^n), with relative position and precision witnesses.
--
-- A diagonal lattice in R^k is Λ_f = ⊕ᵢ tᶠ⁽ⁱ⁾ R with exponents 0 ≤ f i ≤ n (the exponent n gives the zero module
-- tⁿR = 0). Λ_f ⊇ Λ_g iff f ≤ g pointwise, the intersection has exponents max, the sum min, and the
-- length of R^k / Λ_f is `total f` = Σ f i. For a pair (Λ_f, Λ_f′):
--     relative position   `rel f f′ i = f′ i − f i` ∈ ℤ   (the signed elementary divisors of Λ_f′ against Λ_f),
--     `rel-total`         Σ rel = total f′ − total f       (the Hodge degree of the pair),
--     `rel-split`         total f′ − total f = [Λ_f : Λ_f ∩ Λ_f′] − [Λ_f′ : Λ_f ∩ Λ_f′] (indices as lengths),
--     precision           if every exponent is ≤ n then total f ≤ k·n (`total-≤`) and the Hodge degree is at most k·n
--                         (`hodge-bounded`); the lower bound −k·n is the same statement for the exchanged pair.
-- Scope: this is the numerical model of lattice pairs given by diagonal bases, i.e. by the Smith type of the
-- change of basis. That an arbitrary pair of R-lattices has a common adapted basis (the Smith normal form over
-- R, an effective DVR quotient) is not proved here; `Arithmetic.SmithPAdic` supplies it for ℤ.
module Arithmetic.TruncatedLatticePair where

open import Data.Nat.Base using (ℕ; zero; suc; _⊔_; _⊓_) renaming (_≤_ to _≤ₙ_; _+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
import Data.Integer.Base
open import Data.Integer.Base using (ℤ; +_; _-_; +≤+) renaming (_+_ to _+ᶻ_; _≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.ExponentVectors 0 using (total)

module _ {k : ℕ} where

  -- relative position of the pair
  rel : (Fin k → ℕ) → (Fin k → ℕ) → Fin k → ℤ
  rel f f′ i = + f′ i - + f i

  -- signed total of a vector
  stotal : ∀ {m} → (Fin m → ℤ) → ℤ
  stotal {zero} g = + 0
  stotal {suc m} g = g fz +ᶻ stotal (λ i → g (fs i))

private
  sub-total : ∀ {m} (f f′ : Fin m → ℕ) → stotal {m} (rel {m} f f′) ≡ (+ (total f′)) - (+ (total f))
  sub-total {zero} f f′ = PE.refl
  sub-total {suc m} f f′ = PE.trans (PE.cong (λ u → (+ f′ fz - + f fz) +ᶻ u) (sub-total (λ i → f (fs i)) (λ i → f′ (fs i))))
    (alg (+ f′ fz) (+ f fz) (+ (total (λ i → f′ (fs i)))) (+ (total (λ i → f (fs i))))
      |> λ e → PE.trans e (PE.cong₂ (λ u v → u - v) (PE.sym (ZP.pos-+ (f′ fz) _)) (PE.sym (ZP.pos-+ (f fz) _))))
    where
    open import Function.Base using (_|>_)
    alg : ∀ a b c d → (a - b) +ᶻ (c - d) ≡ (a +ᶻ c) - (b +ᶻ d)
    alg = solve-∀

-- The Hodge degree of the pair is the difference of the total lengths.
rel-total : ∀ {k} (f f′ : Fin k → ℕ) → stotal {k} (rel {k} f f′) ≡ (+ (total f′)) - (+ (total f))
rel-total = sub-total

-- The two indices to the intersection (exponent max): their difference is the Hodge degree.
rel-split : ∀ {k} (f f′ : Fin k → ℕ) →
            ((+ (total (λ i → f i ⊔ f′ i))) - (+ (total f))) - ((+ (total (λ i → f i ⊔ f′ i))) - (+ (total f′))) ≡ (+ (total f′)) - (+ (total f))
rel-split f f′ = alg (+ (total (λ i → f i ⊔ f′ i))) (+ (total f)) (+ (total f′))
  where alg : ∀ m a b → (m - a) - (m - b) ≡ b - a
        alg = solve-∀

-- Precision: all exponents at most n.
total-≤ : ∀ {k} (n : ℕ) (f : Fin k → ℕ) → (∀ i → f i ≤ₙ n) → total f ≤ₙ k *ₙ n
total-≤ {zero} n f h = NP.≤-refl
total-≤ {suc k} n f h = NP.+-mono-≤ (h fz) (total-≤ n (λ i → f (fs i)) (λ i → h (fs i)))

hodge-bounded : ∀ {k} (n : ℕ) (f f′ : Fin k → ℕ) → (∀ i → f′ i ≤ₙ n) →
                ((+ (total f′)) - (+ (total f)) ≤ᶻ + (k *ₙ n))
hodge-bounded n f f′ h′ = ZP.≤-trans (sub-le (total f′) (total f)) (+≤+ (total-≤ n f′ h′))
  where
  sub-le : ∀ a b → + a - + b ≤ᶻ + a
  sub-le a b = ZP.≤-trans (ZP.+-monoʳ-≤ (+ a) (ZP.neg-≤-pos {b} {0})) (ZP.≤-reflexive (ZP.+-identityʳ (+ a)))

-- Example: R = F_q[t]/(t³), k = 2, Λ = t⁰R ⊕ t²R and Λ′ = t¹R ⊕ t⁰R. The relative position is (+1, −2)
-- and the Hodge degree of the pair is −1.
private
  ex : Fin 2 → ℕ
  ex fz = 0
  ex (fs fz) = 2

  ex′ : Fin 2 → ℕ
  ex′ fz = 1
  ex′ (fs fz) = 0

example-degree : stotal {2} (rel {2} ex ex′) ≡ Data.Integer.Base.-[1+ 0 ]
example-degree = PE.refl

example-position : rel {2} ex ex′ fz ≡ + 1
example-position = PE.refl
