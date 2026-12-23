{-# OPTIONS --safe --without-K #-}
-- Second-difference inversion of the transport cost (imports no ATG module).
--
-- A signed measure on ℤ is a finite list of (position, weight) pairs.  The transport cost to a centre s is
--   D s = Σ |j − s|·w          over the pairs (j, w).
-- The second difference of D recovers the mass at s:
--   D (s+1) − 2·D s + D (s−1) = 2·mass s                (`second-difference`),
-- because |a−1| − 2|a| + |a+1| is 2 at a = 0 and 0 for every other integer a (`second-abs`).
-- One cost value does not determine the measure: positions (−2,−1,1,2) with weights (−1,−1,1,1) and
-- (−2,0,0,2) both have D 0 = 0 (`single-cost-collision`), while D(−1) − 2D(−2) + D(−3) = −2 resp. −4.
-- Reference: discrete second derivative of the absolute value (the Green function of d²/dx²);
-- cf. Eto, "The integers we thought we knew", §13.2 for the use as a cost transform.
module Arithmetic.CostInversion where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _-_; _*_; -_; ∣_∣; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Relation.Nullary.Decidable using (does)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)

absℤ : ℤ → ℤ
absℤ a = + ∣ a ∣

Measure : Set
Measure = List (ℤ × ℤ)

D : ℤ → Measure → ℤ
D s [] = 0ℤ
D s ((j , w) ∷ m) = absℤ (j - s) * w + D s m

mass : ℤ → Measure → ℤ
mass s [] = 0ℤ
mass s ((j , w) ∷ m) = (if does (j ZP.≟ s) then w else 0ℤ) + mass s m

-- |a−1| − 2|a| + |a+1| = 2 at 0, and 0 elsewhere (`second-abs`).
private
  lhs : ℤ → ℤ
  lhs a = absℤ (a - + 1) - + 2 * absℤ a + absℤ (a + + 1)

  abs-neg : ∀ a → absℤ (- a) ≡ absℤ a
  abs-neg a = cong +_ (ZP.∣-i∣≡∣i∣ a)

  lhs-neg : ∀ a → lhs (- a) ≡ lhs a
  lhs-neg a = begin
    absℤ (- a - + 1) - + 2 * absℤ (- a) + absℤ (- a + + 1)
      ≡⟨ cong₂ _+_ (cong₂ (λ x y → x - + 2 * y) (trans (cong absℤ (e1 a)) (abs-neg (a + + 1))) (abs-neg a))
                   (trans (cong absℤ (e2 a)) (abs-neg (a - + 1))) ⟩
    absℤ (a + + 1) - + 2 * absℤ a + absℤ (a - + 1)
      ≡⟨ swap (absℤ (a + + 1)) (absℤ a) (absℤ (a - + 1)) ⟩
    lhs a ∎
    where
    open ≡-Reasoning
    e1 : ∀ x → - x - + 1 ≡ - (x + + 1)
    e1 = solve-∀
    e2 : ∀ x → - x + + 1 ≡ - (x - + 1)
    e2 = solve-∀
    swap : ∀ p q r → p - + 2 * q + r ≡ r - + 2 * q + p
    swap = solve-∀

  lem-pos : ∀ x → x - + 2 * (+ 1 + x) + (+ 2 + x) ≡ 0ℤ
  lem-pos = solve-∀

  up : ∀ n → absℤ (+ suc n + + 1) ≡ + suc (suc n)
  up n = cong +_ (ℕP.+-comm (suc n) 1)

  pos-case : ∀ n → lhs (+ suc n) ≡ 0ℤ
  pos-case n = trans (cong (λ t → + n - + 2 * + suc n + t) (up n)) (lem-pos (+ n))

second-abs : ∀ a → lhs a ≡ (if does (a ZP.≟ 0ℤ) then + 2 else 0ℤ)
second-abs (+ zero) = refl
second-abs (+ suc n) = pos-case n
second-abs -[1+ n ] = trans (lhs-neg (+ suc n)) (pos-case n)

private
  nonzero : ∀ a → a ≢ 0ℤ → lhs a ≡ 0ℤ
  nonzero a ne with a ZP.≟ 0ℤ | second-abs a
  ... | yes eq | _ = ⊥-elim (ne eq)
  ... | no _ | r = r

  scale : ∀ x y z w → x * w - + 2 * (y * w) + z * w ≡ (x - + 2 * y + z) * w
  scale = solve-∀

  shift₁ : ∀ j s → j - (s + + 1) ≡ (j - s) - + 1
  shift₁ = solve-∀

  shift₂ : ∀ j s → j - (s - + 1) ≡ (j - s) + + 1
  shift₂ = solve-∀

  entry : ∀ j s w → absℤ (j - (s + + 1)) * w - + 2 * (absℤ (j - s) * w) + absℤ (j - (s - + 1)) * w
                  ≡ + 2 * (if does (j ZP.≟ s) then w else 0ℤ)
  entry j s w = trans
    (cong₂ (λ x z → x * w - + 2 * (absℤ (j - s) * w) + z * w)
           (cong absℤ (shift₁ j s)) (cong absℤ (shift₂ j s)))
    (trans (scale (absℤ (j - s - + 1)) (absℤ (j - s)) (absℤ (j - s + + 1)) w) (case (j ZP.≟ s)))
    where
    case : (d : Dec (j ≡ s)) → lhs (j - s) * w ≡ + 2 * (if does d then w else 0ℤ)
    case (yes eq) = trans (cong (λ t → lhs t * w) (ZP.i≡j⇒i-j≡0 eq)) refl
    case (no ne) = trans (cong (_* w) (nonzero (j - s) (λ z → ne (ZP.i-j≡0⇒i≡j j s z)))) (sym (ZP.*-zeroʳ (+ 2)))

second-difference : ∀ s m → D (s + + 1) m - + 2 * D s m + D (s - + 1) m ≡ + 2 * mass s m
second-difference s [] = refl
second-difference s ((j , w) ∷ m) = begin
  (absℤ (j - (s + + 1)) * w + D (s + + 1) m) - + 2 * (absℤ (j - s) * w + D s m)
    + (absℤ (j - (s - + 1)) * w + D (s - + 1) m)
    ≡⟨ regroup (absℤ (j - (s + + 1)) * w) (D (s + + 1) m) (absℤ (j - s) * w) (D s m)
            (absℤ (j - (s - + 1)) * w) (D (s - + 1) m) ⟩
  (absℤ (j - (s + + 1)) * w - + 2 * (absℤ (j - s) * w) + absℤ (j - (s - + 1)) * w)
    + (D (s + + 1) m - + 2 * D s m + D (s - + 1) m)
    ≡⟨ cong₂ _+_ (entry j s w) (second-difference s m) ⟩
  + 2 * (if does (j ZP.≟ s) then w else 0ℤ) + + 2 * mass s m
    ≡⟨ sym (ZP.*-distribˡ-+ (+ 2) (if does (j ZP.≟ s) then w else 0ℤ) (mass s m)) ⟩
  + 2 * ((if does (j ZP.≟ s) then w else 0ℤ) + mass s m) ∎
  where
  open ≡-Reasoning
  regroup : ∀ a b c d e f → (a + b) - + 2 * (c + d) + (e + f) ≡ (a - + 2 * c + e) + (b - + 2 * d + f)
  regroup = solve-∀

-- Positions (−2,−1,1,2).
pos4 : List ℤ
pos4 = - + 2 ∷ - + 1 ∷ + 1 ∷ + 2 ∷ []

zip4 : List ℤ → List ℤ → Measure
zip4 (j ∷ js) (w ∷ ws) = (j , w) ∷ zip4 js ws
zip4 _ _ = []

μ₁ μ₂ : Measure
μ₁ = zip4 pos4 (- + 1 ∷ - + 1 ∷ + 1 ∷ + 1 ∷ [])
μ₂ = zip4 pos4 (- + 2 ∷ 0ℤ ∷ 0ℤ ∷ + 2 ∷ [])

-- A single cost value does not determine the measure.
single-cost-collision : D 0ℤ μ₁ ≡ D 0ℤ μ₂
single-cost-collision = refl

collision-value : D 0ℤ μ₁ ≡ 0ℤ
collision-value = refl

-- The second difference separates them: 2·mass(−2) = −2 versus −4.
mass-separates : (mass (- + 2) μ₁ ≡ - + 1) × (mass (- + 2) μ₂ ≡ - + 2)
mass-separates = refl , refl

recovered : D (- + 1) μ₁ - + 2 * D (- + 2) μ₁ + D (- + 3) μ₁ ≡ - + 2
recovered = trans (second-difference (- + 2) μ₁) refl
