{-# OPTIONS --safe --without-K #-}
-- Ultrametric exchange for integer determinants.
--
-- `Arithmetic.PluckerExchange.exchange` writes det(a,s)·det(B) as the signed sum
--   Σ_j ± det(b_j, s)·det(a, B∖b_j)
-- of the products of the two bases obtained by exchanging a with b_j. If a
-- modulus q divides every summand it divides the sum; contrapositively
--     ¬ q ∣ det(a,s)·det(B)  ⇒  ∃ j. ¬ q ∣ det(b_j,s)·det(a,B∖b_j).   (`exchange-nondivisible`)
-- With q = p^k this is the cleared form of the valuated-matroid exchange
-- inequality v_p(det B₁ · det B₂) ≥ min_j v_p(term_j): there is an exchange j
-- whose product of the exchanged bases has p-adic valuation at most that of
-- the original pair. No valuation of 0 (no ∞) is used. The witness j is found by
-- decidable search over Fin.
-- Convention: valuations are minimised (v = v_p ∘ det); for the maximising
-- convention of Murota–Tamura valuated matroids replace v by −v.
-- Reference: K. Murota, A. Tamura, "New characterizations of M-convex
--   functions and their applications to economic equilibrium models with
--   indivisibilities", Discrete Applied Math. 131 (2003), §2 (exchange axiom);
--   W. Fulton, Young Tableaux, §8.1 (Plücker relations).
module Arithmetic.ValuatedExchange where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (all?; ¬∀⇒∃¬)
open import Data.Vec.Base using (Vec; _∷_; lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; _∣?_; ∣m∣n⇒∣m+n)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid ZP.+-*-commutativeRing) using (sum)
open import Matrix.Determinant ZP.+-*-commutativeRing using (D; Row)
open import Arithmetic.PluckerExchange ZP.+-*-commutativeRing using (exchange; sgn; del)

private
  ∣-scale : ∀ {q n} m → q ∣ n → q ∣ m ℤ.* n
  ∣-scale {q} m (divides k refl) = divides (m ℤ.* k) (E.sym (ZP.*-assoc m k q))

  ∣-sum : ∀ {q} n (f : Fin n → ℤ) → (∀ i → q ∣ f i) → q ∣ sum {n} f
  ∣-sum zero f h = divides (+ 0) refl
  ∣-sum (suc n) f h = ∣m∣n⇒∣m+n (h Fin.zero) (∣-sum n (λ i → f (Fin.suc i)) (λ i → h (Fin.suc i)))

  sgn-∣ : ∀ {q} k {x} → q ∣ x → q ∣ sgn k ℤ.* x
  sgn-∣ k = ∣-scale (sgn k)

module _ {n : ℕ} (s : Vec (Row (suc n)) n) where

  -- The exchange step: if q does not divide det B₁·det B₂, some exchange
  -- term is not divisible by q either.
  exchange-nondivisible : ∀ (q : ℤ) (a : Row (suc n)) (B : Vec (Row (suc n)) (suc n)) →
    ¬ q ∣ D (a ∷ s) ℤ.* D B →
    Σ (Fin (suc n)) (λ j → ¬ q ∣ D (lookup B j ∷ s) ℤ.* D (a ∷ del B j))
  exchange-nondivisible q a B ndiv with all? (λ j → q ∣? (D (lookup B j ∷ s) ℤ.* D (a ∷ del B j)))
  ... | yes all-div = contradiction (E.subst (q ∣_) (E.sym (exchange s a B))
        (∣-sum (suc n) _ (λ j → sgn-∣ (toℕ j) (all-div j)))) ndiv
  ... | no ¬all = let (j , ¬d) = ¬∀⇒∃¬ (suc n) _ (λ j → q ∣? _) ¬all in j , ¬d

  -- Cleared p-adic form: q = p^k.
  exchange-nondivisible-power : ∀ (p k : ℕ) (a : Row (suc n)) (B : Vec (Row (suc n)) (suc n)) →
    ¬ (+ (p ^ k)) ∣ D (a ∷ s) ℤ.* D B →
    Σ (Fin (suc n)) (λ j → ¬ (+ (p ^ k)) ∣ D (lookup B j ∷ s) ℤ.* D (a ∷ del B j))
  exchange-nondivisible-power p k = exchange-nondivisible (+ (p ^ k))
