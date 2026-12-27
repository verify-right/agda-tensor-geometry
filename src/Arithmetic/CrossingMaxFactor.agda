{-# OPTIONS --safe --without-K #-}
-- Sharp form of the cleared Corollary 3.3 (Chen–Yuan, arXiv:2611.28474v2, Theorem 3.2 and Corollary 3.3, as reported).
--
-- Let b mark a set I of positions in Fin n.  The factors of a family Q indexed by crossing pairs (i marked, j unmarked) number
-- |I|·|Iᶜ|.  If r ≤ ∏ over crossing pairs of Q i j and r ≥ 2, some crossing pair has r ≤ (Q i j)^(|I|·|Iᶜ|).
-- For |I| = 1 the exponent is n − 1, the exponent of the paper's Corollary 3.3; in general |I|·|Iᶜ| ≤ n²/4 improves
-- the exponent n·n of `Arithmetic.MaxFactorBound.max-factor` applied twice.  Plain ℕ arithmetic.
module Arithmetic.CrossingMaxFactor where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Arithmetic.FinProductPower using (∏; ∏-mono)
open import Arithmetic.MaxFactorBound using (argmax; ∏-const)

-- The number of marked positions.
cnt : ∀ {n} → (Fin n → Bool) → ℕ
cnt {zero}  b = 0
cnt {suc n} b = (if b zero then 1 else 0) + cnt (b ∘ suc)

private
  one-pow : ∀ n → 1 ^ n ≡ 1
  one-pow zero    = refl
  one-pow (suc n) = cong (1 *_) (one-pow n)

  step : ∀ (x : Bool) a rest M c → (x ≡ true → a ≤ M) → rest ≤ M ^ c →
    (if x then a else 1) * rest ≤ M ^ ((if x then 1 else 0) + c)
  step true  a rest M c h r = *-mono-≤ (h refl) r
  step false a rest M c h r = ≤-trans (≤-reflexive (*-identityˡ rest)) r

-- Unmarked factors are 1: the product of the marked factors is at most M^(number marked).
masked-bound : ∀ {n} (b : Fin n → Bool) (f : Fin n → ℕ) M → (∀ i → b i ≡ true → f i ≤ M) →
  ∏ (λ i → if b i then f i else 1) ≤ M ^ cnt b
masked-bound {zero}  b f M h = ≤-refl
masked-bound {suc n} b f M h = step (b zero) (f zero) _ M (cnt (b ∘ suc)) (h zero)
  (masked-bound (b ∘ suc) (f ∘ suc) M (λ i → h (suc i)))

inner : ∀ {n} (x : Bool) (g : Fin n → Bool) (f : Fin n → ℕ) M → (x ≡ true → ∀ j → g j ≡ true → f j ≤ M) →
  ∏ (λ j → if x ∧ g j then f j else 1) ≤ (if x then M ^ cnt g else 1)
inner true  g f M h = masked-bound g f M (h refl)
inner {n} false g f M h = ≤-trans (≤-reflexive (∏-const n 1)) (≤-reflexive (one-pow n))

-- If every crossing factor is at most M, the product of all crossing factors is at most M^(|I|·|Iᶜ|).
crossing-bound : ∀ {n} (b : Fin n → Bool) (Q : Fin n → Fin n → ℕ) M →
  (∀ i j → b i ≡ true → b j ≡ false → Q i j ≤ M) →
  ∏ (λ i → ∏ (λ j → if b i ∧ not (b j) then Q i j else 1)) ≤ M ^ (cnt b * cnt (not ∘ b))
crossing-bound {n} b Q M h =
  ≤-trans (∏-mono (λ i → inner (b i) (not ∘ b) (Q i) M (λ bi j nj → h i j bi (not-true nj))))
    (≤-trans (masked-bound b (λ _ → M ^ cnt (not ∘ b)) (M ^ cnt (not ∘ b)) (λ _ _ → ≤-refl))
      (≤-reflexive (trans (^-*-assoc M (cnt (not ∘ b)) (cnt b)) (cong (M ^_) (*-comm (cnt (not ∘ b)) (cnt b))))))
  where
  not-true : ∀ {x} → not x ≡ true → x ≡ false
  not-true {true}  ()
  not-true {false} _ = refl

private
  absurd : 2 ≤ 1 → ⊥
  absurd (s≤s ())

  crossing : ∀ (x y : Bool) (v k r : ℕ) → 2 ≤ r → r ≤ (if x ∧ not y then v else 1) ^ k → x ≡ true × y ≡ false
  crossing true  false v k r 2≤ h = refl , refl
  crossing true  true  v k r 2≤ h = ⊥-elim (absurd (≤-trans 2≤ (≤-trans h (≤-reflexive (one-pow k)))))
  crossing false y     v k r 2≤ h = ⊥-elim (absurd (≤-trans 2≤ (≤-trans h (≤-reflexive (one-pow k)))))

  -- A dominating factor of the whole table.
  argmax₂ : ∀ {n} (c : Fin (suc n) → Fin (suc n) → ℕ) → Σ (Fin (suc n)) λ i → Σ (Fin (suc n)) λ j → ∀ i′ j′ → c i′ j′ ≤ c i j
  argmax₂ c with argmax (λ i → c i (proj₁ (argmax (c i)))) 
  ... | i , dom = i , proj₁ (argmax (c i)) , λ i′ j′ →
    ≤-trans (proj₂ (argmax (c i′)) j′) (dom i′)

private
  cross-eq : ∀ {n} (b : Fin n → Bool) (Q : Fin n → Fin n → ℕ) {i j} → b i ≡ true → b j ≡ false →
    (if b i ∧ not (b j) then Q i j else 1) ≡ Q i j
  cross-eq b Q {i} {j} bi bj = trans (cong (λ x → if x ∧ not (b j) then Q i j else 1) bi)
    (cong (λ y → if true ∧ not y then Q i j else 1) bj)

-- Sharp Corollary 3.3, cleared form, for a table c with the crossing structure of b.
sharp-pick : ∀ {n} (b : Fin (suc n) → Bool) (Q : Fin (suc n) → Fin (suc n) → ℕ) r → 2 ≤ r →
  r ≤ ∏ (λ i → ∏ (λ j → if b i ∧ not (b j) then Q i j else 1)) →
  Σ (Fin (suc n)) λ i → Σ (Fin (suc n)) λ j → b i ≡ true × b j ≡ false × r ≤ Q i j ^ (cnt b * cnt (not ∘ b))
sharp-pick {n} b Q r 2≤ h with argmax₂ (λ i j → if b i ∧ not (b j) then Q i j else 1)
... | i , j , dom =
  i , j , proj₁ cr , proj₂ cr , ≤-trans le (≤-reflexive (cong (λ x → x ^ (cnt b * cnt (not ∘ b))) (cross-eq b Q (proj₁ cr) (proj₂ cr))))
  where
  c = λ i j → if b i ∧ not (b j) then Q i j else 1
  M = c i j
  le : r ≤ M ^ (cnt b * cnt (not ∘ b))
  le = ≤-trans h (crossing-bound b Q M (λ i′ j′ bi bj → ≤-trans (≤-reflexive (sym (cross-eq b Q bi bj))) (dom i′ j′)))
  cr = crossing (b i) (b j) (Q i j) (cnt b * cnt (not ∘ b)) r 2≤ le
