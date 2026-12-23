{-# OPTIONS --safe --without-K #-}
-- The p-adic valuation inequality for the simultaneous determinant exchange.
--
-- Write v(x) for the exponent of a nonzero integer x = p^e·u, p ∤ u (`Arithmetic.IntegerValuation`).
-- `Arithmetic.ValuatedExchange.exchange-nondivisible` gives, for q = p^k with k = v(D₁)+v(D₂)+1, an
-- index j such that p^k does not divide D(b_j,s)·D(a,B∖b_j), where D₁ = D(a,s), D₂ = D(B). Such a
-- product is nonzero, so both factors are nonzero, and p^k ∤ p^(e₃+e₄)·u₃u₄ forces e₃+e₄ < k. Hence
--     v(B₁−i+j) + v(B₂−j+i) ≤ v(B₁) + v(B₂)          (`valuation-exchange`),
-- the simultaneous exchange inequality for the minimising valuated matroid B ↦ v_p(det B).
-- The bases here are row vectors: B₁ = (a, s) and B₂ = B, with a exchanged against b_j.
-- The ground-set (subset) form of `Arithmetic.ValuatedMatroidLocal.Exchange` additionally needs the
-- reordering of rows into subset order (a sign change that does not affect valuations); it is not proved here.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.ValuatedExchangeInequality (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _<_; _^_; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Primality using (euclidsLemma; prime⇒nonZero; prime⇒nonTrivial)
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; _∷_; lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣⇒∣ᵤ; ∣ᵤ⇒∣)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Determinant ZP.+-*-commutativeRing using (D; Row)
open import Arithmetic.PluckerExchange ZP.+-*-commutativeRing using (del)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.DeterminantValuation using (pw-+)
open import Arithmetic.WeightedBasisOptimal using (module Lemmas)
open import Arithmetic.ValuatedExchange using (exchange-nondivisible-power)
open import Arithmetic.IntegerValuation q pp using (Decomposition; decomposition; decompose; p)
open Decomposition using (exponent′; cofactor; equation′; coprime′)
open Lemmas using (val-le)

open import Data.Integer.Divisibility.Signed using (∣-trans)
open import Data.Nat.Base using (s≤s)
open Lemmas using (pw-suc)

private
  euclid : ∀ a b → + p ∣ a ℤ.* b → (+ p ∣ a) ⊎ (+ p ∣ b)
  euclid a b d with euclidsLemma ℤ.∣ a ∣ ℤ.∣ b ∣ pp (subst (p ND.∣_) (ZP.abs-* a b) (∣⇒∣ᵤ d))
  ... | inj₁ x = inj₁ (∣ᵤ⇒∣ x)
  ... | inj₂ x = inj₂ (∣ᵤ⇒∣ x)

  ¬∣* : ∀ a b → ¬ + p ∣ a → ¬ + p ∣ b → ¬ + p ∣ a ℤ.* b
  ¬∣* a b na nb d with euclid a b d
  ... | inj₁ x = na x
  ... | inj₂ x = nb x

  prod : ∀ e₁ u₁ e₂ u₂ → (pw p e₁ ℤ.* u₁) ℤ.* (pw p e₂ ℤ.* u₂) ≡ pw p (e₁ ℕ.+ e₂) ℤ.* (u₁ ℤ.* u₂)
  prod e₁ u₁ e₂ u₂ = trans (rearr (pw p e₁) u₁ (pw p e₂) u₂) (cong (ℤ._* (u₁ ℤ.* u₂)) (pw-+ p e₁ e₂))
    where
    rearr : ∀ a b c d → (a ℤ.* b) ℤ.* (c ℤ.* d) ≡ (a ℤ.* c) ℤ.* (b ℤ.* d)
    rearr = solve-∀

  prodD : ∀ {x y} (d₁ : Decomposition x) (d₂ : Decomposition y) →
    x ℤ.* y ≡ pw p (exponent′ d₁ ℕ.+ exponent′ d₂) ℤ.* (cofactor d₁ ℤ.* cofactor d₂)
  prodD d₁ d₂ = trans (E.cong₂ ℤ._*_ (equation′ d₁) (equation′ d₂)) (prod (exponent′ d₁) (cofactor d₁) (exponent′ d₂) (cofactor d₂))

  pw-mono : ∀ k m → k ≤ m → pw p k ∣ pw p m
  pw-mono zero m z≤n = divides (pw p m) (sym (ZP.*-identityʳ (pw p m)))
  pw-mono (suc k) (suc m) (s≤s k≤m) with pw-mono k m k≤m
  ... | divides c eq = divides c
      (trans (pw-suc p m) (trans (cong (+ p ℤ.*_) eq) (trans (swap (+ p) c (pw p k)) (cong (c ℤ.*_) (sym (pw-suc p k))))))
    where
    swap : ∀ a c d → a ℤ.* (c ℤ.* d) ≡ c ℤ.* (a ℤ.* d)
    swap = solve-∀

module _ {n : ℕ} (s : Vec (Row (suc n)) n) where

  valuation-exchange : ∀ (a : Row (suc n)) (B : Vec (Row (suc n)) (suc n)) →
    (d₁ : Decomposition (D (a ∷ s))) (d₂ : Decomposition (D B)) →
    Σ (Fin (suc n)) λ j →
      Σ (Decomposition (D (lookup B j ∷ s))) λ d₃ → Σ (Decomposition (D (a ∷ del B j))) λ d₄ →
        exponent′ d₃ ℕ.+ exponent′ d₄ ≤ exponent′ d₁ ℕ.+ exponent′ d₂
  valuation-exchange a B d₁ d₂ = use (exchange-nondivisible-power s p k a B nd)
    where
    k = suc (exponent′ d₁ ℕ.+ exponent′ d₂)
    nd : ¬ + (p ^ k) ∣ D (a ∷ s) ℤ.* D B
    nd dv = NP.1+n≰n (val-le pp (cofactor d₁ ℤ.* cofactor d₂)
      (¬∣* _ _ (coprime′ d₁) (coprime′ d₂)) k _ (subst (pw p k ∣_) (prodD d₁ d₂) dv))
    use : (Σ (Fin (suc n)) λ j → ¬ + (p ^ k) ∣ D (lookup B j ∷ s) ℤ.* D (a ∷ del B j)) →
      Σ (Fin (suc n)) λ j →
        Σ (Decomposition (D (lookup B j ∷ s))) λ d₃ → Σ (Decomposition (D (a ∷ del B j))) λ d₄ →
          exponent′ d₃ ℕ.+ exponent′ d₄ ≤ exponent′ d₁ ℕ.+ exponent′ d₂
    use (j , nd′) = j , d₃ , d₄ , NP.<⇒≤pred (NP.≰⇒> small)
      where
      x = D (lookup B j ∷ s)
      y = D (a ∷ del B j)
      zero∣ : ∀ t → t ≡ ℤ.0ℤ → + (p ^ k) ∣ t
      zero∣ t t0 = divides ℤ.0ℤ (trans t0 (sym (ZP.*-zeroˡ (pw p k))))
      x≢0 : ¬ x ≡ ℤ.0ℤ
      x≢0 x0 = nd′ (zero∣ (x ℤ.* y) (trans (cong (ℤ._* y) x0) (ZP.*-zeroˡ y)))
      y≢0 : ¬ y ≡ ℤ.0ℤ
      y≢0 y0 = nd′ (zero∣ (x ℤ.* y) (trans (cong (x ℤ.*_) y0) (ZP.*-zeroʳ x)))
      d₃ = decompose x x≢0
      d₄ = decompose y y≢0
      small : ¬ k ≤ exponent′ d₃ ℕ.+ exponent′ d₄
      small ke = nd′ (subst (pw p k ∣_) (sym (prodD d₃ d₄))
        (∣-trans (pw-mono k (exponent′ d₃ ℕ.+ exponent′ d₄) ke) (divides (cofactor d₃ ℤ.* cofactor d₄) (ZP.*-comm (pw p (exponent′ d₃ ℕ.+ exponent′ d₄)) (cofactor d₃ ℤ.* cofactor d₄)))))
