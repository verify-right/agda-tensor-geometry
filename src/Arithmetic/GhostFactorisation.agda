{-# OPTIONS --safe --without-K #-}
-- The ghost component w_m factors through residues modulo p, to precision p^L.
--
-- For p = n+1 let ρ x = x mod p ∈ {0,…,p−1} (`residue`) and
--     θ_m (u) = w_m (u)      for u : ℕ → ℕ  viewed as integer coordinates.
-- Then for every integer vector x and L ≤ m+1
--     p^L ∣ w_m(x) − θ_m(ρ ∘ x)                                   (`ghost-factors`),
-- and two integer vectors with the same residues in the first L coordinates have ghost
-- components congruent modulo p^L (`ghost-residue-invariant`). Hence
--     w_m mod p^L : (ℤ/p)^L → ℤ/p^L
-- is a well-defined map, given on a residue vector by any integer lift.
-- Both statements are corollaries of `Arithmetic.GhostLift.ghost-lift`.
-- Not proved here: additivity/multiplicativity of this map for the Witt operations on
-- W_L(ℤ/p). The Witt addition and multiplication polynomials are not formalised in the
-- repository (only the first carry, `Arithmetic.WittCarry`).
-- Reference: J.-P. Serre, Local Fields, Ch. II §6; M. Hazewinkel, Witt vectors I, §9.
module Arithmetic.GhostFactorisation where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_) renaming (_<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (_%ℕ_; _/ℕ_; a≡a%ℕn+[a/ℕn]*n)
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣m∣n⇒∣m-n)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.GhostLift using (ghost; ghost-lift)

residue : ℕ → ℤ → ℤ
residue n x = + (x %ℕ suc n)

-- p ∣ x − (x mod p).
residue-∣ : ∀ n x → pw (suc n) 1 ∣ (x - residue n x)
residue-∣ n x = divides (x /ℕ suc n) (trans (cong (λ t → t - residue n x) (a≡a%ℕn+[a/ℕn]*n x (suc n))) (trans cancel (cong (λ t → (x /ℕ suc n) * t) (sym p1))))
  where
  p1 : pw (suc n) 1 ≡ + suc n
  p1 = cong +_ (NP.^-identityʳ (suc n))
  cancel : (residue n x + (x /ℕ suc n) * + suc n) - residue n x ≡ (x /ℕ suc n) * + suc n
  cancel = aux (residue n x) ((x /ℕ suc n) * + suc n)
    where aux : ∀ r z → (r + z) - r ≡ z
          aux = solve-∀

-- w_m(x) ≡ w_m(ρ ∘ x) modulo p^L.
ghost-factors : ∀ n m L (x : ℕ → ℤ) → L ≤ suc m →
  pw (suc n) L ∣ (ghost (suc n) m x - ghost (suc n) m (λ i → residue n (x i)))
ghost-factors n m L x le = ghost-lift n m L x (λ i → residue n (x i)) le (λ i _ → residue-∣ n (x i))

-- Integer vectors with congruent first L coordinates mod p have congruent ghost components mod p^L.
ghost-residue-invariant : ∀ n m L (x y : ℕ → ℤ) → L ≤ suc m →
  (∀ i → i <ₙ L → residue n (x i) ≡ residue n (y i)) →
  pw (suc n) L ∣ (ghost (suc n) m x - ghost (suc n) m y)
ghost-residue-invariant n m L x y le h = ghost-lift n m L x y le (λ i i<L → step (x i) (y i) (h i i<L))
  where
  alg : ∀ a b r → (a - r) - (b - r) ≡ a - b
  alg = solve-∀
  step : ∀ a b → residue n a ≡ residue n b → pw (suc n) 1 ∣ (a - b)
  step a b e = subst (pw (suc n) 1 ∣_) (alg a b (residue n a))
    (∣m∣n⇒∣m-n (residue-∣ n a) (subst (λ t → pw (suc n) 1 ∣ (b - t)) (sym e) (residue-∣ n b)))
