{-# OPTIONS --safe --without-K #-}
-- Appendix B of the arithmetic tensor geometry preprint assigns an integer score `t i` to each
-- of `n` exterior channels and scores a degree vector `k : ℕ → ℕ` by the weighted sum
-- `score n t k = Σ_{i<n} t i · k i`. Channels and degree vectors are indexed by `ℕ` and
-- summed up to a bound `n`, matching `Finite.SumZ.sumZ` (used already by `Arithmetic.AbelMajorization`
-- and `Finite.Abel` in this library); the sum is the usual finite sum, not a `Fin n`-indexed one,
-- since `Finite.SumZ` is already the ambient convention for this shape of statement. Scores `t i`
-- are signed integers: nothing here assumes `t i ≥ 0`, only an upper bound `t i ≤ M`.
--
-- `score-+` is the additivity of the weighted sum in the degree vector. `score-bound` is the
-- single-exponent bound: a uniform upper bound `M` on the scores of the first `n` channels bounds
-- the weighted sum by `M` times the (unweighted) total degree. `score-bound-uniform` specialises
-- this to a uniform degree vector `k i = r` for every `i < n`, whose total is `r·n`, giving the
-- bound `score n t (λ _ → r) ≤ M·(r·n)` referenced as the shape of appendix B.2's estimate.
module Arithmetic.ExteriorScore where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Data.Nat.Properties using (*-comm; +-comm; m<n⇒m<1+n; n<1+n)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _≤_)
open import Data.Integer.Properties
  using (pos-+; pos-*; *-distribˡ-+; *-monoʳ-≤-nonNeg; +-mono-≤; ≤-refl)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong; trans; subst)

open import Finite.SumZ using (sumZ; sumZ-cong; sumZ-add; sumZ-scale)

-- The unweighted total of a degree vector over the first `n` channels, by the same recursion as
-- `sumZ`.
totalN : ℕ → (ℕ → ℕ) → ℕ
totalN zero    k = 0
totalN (suc n) k = totalN n k ℕ.+ k n

-- The weighted score of a degree vector `k` under integer channel scores `t`, over the first `n`
-- channels.
score : ℕ → (ℕ → ℤ) → (ℕ → ℕ) → ℤ
score n t k = sumZ n (λ i → t i * (+ k i))

-- Additivity: the score of a pointwise sum of degree vectors is the sum of the scores.
score-+ : ∀ n t k l → score n t (λ i → k i ℕ.+ l i) ≡ score n t k + score n t l
score-+ n t k l =
  trans
    (sumZ-cong n (λ i _ →
      trans (cong (t i *_) (pos-+ (k i) (l i))) (*-distribˡ-+ (t i) (+ k i) (+ l i))))
    (sumZ-add n (λ i → t i * + k i) (λ i → t i * + l i))

-- `sumZ` is monotone in a pointwise bound on its first `n` terms. A general companion to
-- `Finite.SumZ.sumZ-add`/`sumZ-cong`, proved by the same induction on `n`.
sumZ-mono : ∀ n {f g : ℕ → ℤ} → (∀ i → i <ₙ n → f i ≤ g i) → sumZ n f ≤ sumZ n g
sumZ-mono zero    _ = ≤-refl
sumZ-mono (suc n) h =
  +-mono-≤ (sumZ-mono n (λ i i<n → h i (m<n⇒m<1+n i<n))) (h n (n<1+n n))

-- A uniform upper bound `M` on the first `n` channel scores bounds the weighted sum by `M` times
-- the unweighted total degree.
score-bound : ∀ n t k M → (∀ i → i <ₙ n → t i ≤ M) → score n t k ≤ M * (+ totalN n k)
score-bound n t k M bd = subst (score n t k ≤_) (cong (M *_) (pos-totalN n k)) step
  where
  pos-totalN : ∀ n k → sumZ n (λ i → + k i) ≡ + totalN n k
  pos-totalN zero    k = PE.refl
  pos-totalN (suc n) k =
    trans (cong (_+ + k n) (pos-totalN n k)) (PE.sym (pos-+ (totalN n k) (k n)))

  step : score n t k ≤ M * sumZ n (λ i → + k i)
  step = subst (score n t k ≤_) (sumZ-scale n M (λ i → + k i))
               (sumZ-mono n (λ i i<n → *-monoʳ-≤-nonNeg (+ k i) (bd i i<n)))

-- Appendix B.2 specialisation: a uniform degree vector `k i = r` for every channel has total
-- degree `r·n`, so the score bound reads `score n t (λ _ → r) ≤ M·(r·n)`.
score-bound-uniform :
  ∀ n t M r → (∀ i → i <ₙ n → t i ≤ M) → score n t (λ _ → r) ≤ M * (+ r * + n)
score-bound-uniform n t M r bd =
  subst (λ x → score n t (λ _ → r) ≤ M * x) total≡ (score-bound n t (λ _ → r) M bd)
  where
  total-const : totalN n (λ _ → r) ≡ n ℕ.* r
  total-const = aux n
    where
    aux : ∀ n → totalN n (λ _ → r) ≡ n ℕ.* r
    aux zero    = PE.refl
    aux (suc n) = trans (cong (ℕ._+ r) (aux n)) (+-comm (n ℕ.* r) r)

  total≡ : + totalN n (λ _ → r) ≡ + r * + n
  total≡ = trans (cong +_ (trans total-const (*-comm n r))) (pos-* r n)
