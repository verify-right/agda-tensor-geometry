{-# OPTIONS --safe --without-K #-}
-- The price of a Kronecker power at two sites is the power of the rank.
--
-- Let s be a Smith result for the integer matrix X with pivot count r, and let
-- P be a normalized price of arity 2 (Arithmetic.NormalizedPrice) with an
-- antisymmetric comparison. Then for every k
--
--   price (ι (X^⊗(suc k)))  ≈  (r ^ suc k) × 1#,
--
-- where ι is the entrywise embedding ℤ → ℚ. Three steps:
--   1. ι commutes with the Kronecker product, so ι (X^⊗k) = (ι X)^⊗k (`ιM-power`);
--   2. the matrix power read as a tensor of arity 2 is the tensor power of the
--      matrix read as a tensor (`power-as-tensor`), both being iterated
--      `remQuot` pairings;
--   3. the product law of the price gives price (T^⊗m) ≈ (price T)^m
--      (Arithmetic.NormalizedPrice.Laws.price-power), and
--      Arithmetic.SmithRankPrice.Price.Of.rank-price gives price (ι X) ≈ r × 1#.
-- No rank formula for Kronecker products is used. Conversely, for a Smith
-- result sk of X^⊗(suc k), rank-price for sk gives
-- rank sk × 1# ≈ r^(suc k) × 1#, so on a price whose multiples of 1# are
-- injective the pivot count of the power is r^(suc k).
--
-- The product law is Eto, Theorem 3.5(a); the two-site use is Proposition 5.5.
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
module Arithmetic.TwoSitePowerPrice where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Nat.Base as N using (ℕ; zero; suc; _*_; _^_)
open import Data.Fin.Base using (Fin; remQuot)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; cong)
import Data.Integer.Properties as ℤP
import Data.Rational.Properties as Q
import Matrix.Base (CommutativeRing.semiring ℤP.+-*-commutativeRing) as MZ
import Matrix.Base (CommutativeSemiring.semiring (CommutativeRing.commutativeSemiring Q.+-*-commutativeRing)) as MQ
import Matrix.Kronecker (CommutativeRing.commutativeSemiring ℤP.+-*-commutativeRing) as KZ
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Q.+-*-commutativeRing) as KQ
open import Integer.Smith using (Result)
import Data.Rational.Base as QR
open import Arithmetic.IntegerRational using (ι; *-homo)
open import Arithmetic.SmithChangeOfScalars using (ιM)
open import Arithmetic.NatMultiplesOrder using (inj-from-reflect)
open import Arithmetic.SmithRankPrice using (QS; rank; module Price)
import Arithmetic.TwoSiteNormalForm QS as NF
import Arithmetic.TwoSiteTransfer as TST
open import Data.Nat.Base using (_∸_; _≤_; _<_)
open import Data.Integer.Base using (∣_∣)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Matrix.Frobenius (CommutativeRing.commutativeSemiring ℤP.+-*-commutativeRing) using (energy)
open import Arithmetic.PrimeBudget using (Primes; budget)
open import Arithmetic.MinorPrimePower using (Approximant)
import Tensor.Finite QS as TF
open import Tensor.Legwise using (power-step; module Ops)
open Ops QS using (power)

------------------------------------------------------------------------
-- ι commutes with Kronecker powers

private
  mul-cong : ∀ (a : QR.ℚ) {b c : QR.ℚ} → b ≡ c → a QR.* b ≡ a QR.* c
  mul-cong a refl = refl

ιM-⊗ : ∀ {m n p q} (A : MZ.Matrix m n) (B : MZ.Matrix p q) →
  ιM (A KZ.⊗ B) MQ.≋ ιM A KQ.⊗ ιM B
ιM-⊗ {m} {n} {p} {q} A B x y =
  *-homo (A (proj₁ (remQuot {m} p x)) (proj₁ (remQuot {n} q y)))
         (B (proj₂ (remQuot {m} p x)) (proj₂ (remQuot {n} q y)))

ιM-power : ∀ {m n} k (A : MZ.Matrix m n) → ιM (KZ.power k A) MQ.≋ KQ.power k (ιM A)
ιM-power zero A x y = refl
ιM-power {m} {n} (suc k) A x y =
  PE.trans (ιM-⊗ A (KZ.power k A) x y)
    (mul-cong (ι (A (proj₁ (remQuot {m} (m ^ k) x)) (proj₁ (remQuot {n} (n ^ k) y)))) (ιM-power k A (proj₂ (remQuot {m} (m ^ k) x)) (proj₂ (remQuot {n} (n ^ k) y))))

------------------------------------------------------------------------
-- The matrix power is the tensor power

power-as-tensor : ∀ {m n} k (A : MQ.Matrix m n) →
  (λ (i : TF.Index (m ^ k ∷ n ^ k ∷ [])) → NF.asTensor (KQ.power k A) i)
    TF.≈ᵗ power (NF.asTensor A) k
power-as-tensor zero A (i , j , tt) = refl
power-as-tensor {m} {n} (suc k) A (i , j , tt) =
  mul-cong (A (proj₁ (remQuot {m} (m ^ k) i)) (proj₁ (remQuot {n} (n ^ k) j))) (power-as-tensor k A (proj₂ (remQuot {m} (m ^ k) i) , proj₂ (remQuot {n} (n ^ k) j) , tt))

------------------------------------------------------------------------
-- The price of the power

module Price-of-power {cv ℓv o} (Pr : CommutativeSemiring cv ℓv)
  (_≤ᵥ_ : CommutativeSemiring.Carrier Pr → CommutativeSemiring.Carrier Pr → Set o)
  where

  open CommutativeSemiring Pr using (Carrier; _≈_; 1#; sym; trans; *-cong)
    renaming (refl to ≈refl)
  open import Algebra.Properties.Semiring.Mult (CommutativeSemiring.semiring Pr)
    using (_×_; ×1-homo-*; ×-homo-1)
  open import Algebra.Properties.Semiring.Exp (CommutativeSemiring.semiring Pr)
    using (^-congˡ) renaming (_^_ to _^ᵥ_)
  open import Arithmetic.NormalizedPrice QS Pr _≤ᵥ_ using (Normalized; module Laws)

  -- (m × 1#) ^ k ≈ (m ^ k) × 1#.
  ×-power : ∀ m k → (m × 1#) ^ᵥ k ≈ (m ^ k) × 1#
  ×-power m zero = sym (×-homo-1 1#)
  ×-power m (suc k) = trans (*-cong ≈refl (×-power m k)) (sym (×1-homo-* m (m ^ k)))

  module Of {m n} {X : MZ.Matrix m n} (s : Result X) (Pn : Normalized 2)
    (anti : ∀ {a b} → a ≤ᵥ b → b ≤ᵥ a → a ≈ b) where
    open Normalized Pn using (price)
    module RP = Price.Of Pr _≤ᵥ_ s Pn anti
    module L = Laws Pn anti

    -- price (ι X^⊗(suc k)) ≈ (r ^ suc k) × 1#.
    power-price : ∀ k →
      price (NF.asTensor (ιM (KZ.power (suc k) X))) ≈ ((rank s ^ suc k) × 1#)
    power-price k = trans
      (L.congruent PE.refl
        (λ { (i , j , tt) → PE.trans (ιM-power (suc k) X i j)
               (power-as-tensor (suc k) (ιM X) (i , j , tt)) }))
      (trans (L.price-power (NF.asTensor (ιM X)) PE.refl (suc k))
        (trans (^-congˡ (suc k) RP.rank-price) (×-power (rank s) (suc k))))

    -- For a Smith result sk of the power, rank-price for sk and power-price
    -- identify the pivot count with r ^ suc k, whenever natural-number
    -- multiples of 1# are injective in the value semiring.
    rank-power-inj : (inj : ∀ {a b} → (a × 1#) ≈ (b × 1#) → a ≡ b) →
      ∀ k (sk : Result (KZ.power (suc k) X)) → rank sk ≡ rank s ^ suc k
    rank-power-inj inj k sk = inj (trans (sym (RK.rank-price)) (power-price k))
      where module RK = Price.Of Pr _≤ᵥ_ sk Pn anti

    -- The same, from reflection of ≤ᵥ on multiples of 1#
    -- (Arithmetic.NatMultiplesOrder) instead of injectivity.
    rank-power : (reflexive : ∀ {a b} → a ≈ b → a ≤ᵥ b) →
      (reflect : ∀ {a b} → (a × 1#) ≤ᵥ (b × 1#) → a ≤ b) →
      ∀ k (sk : Result (KZ.power (suc k) X)) → rank sk ≡ rank s ^ suc k
    rank-power reflexive reflect =
      rank-power-inj (λ {a} {b} → inj-from-reflect (CommutativeSemiring.semiring Pr) _≤ᵥ_ reflexive (λ {m} {n} → reflect {m} {n}))

    -- The price hypothesis of Arithmetic.TwoSiteTransfer for the power is met
    -- by the price of the power itself.

    -- Arithmetic.TwoSiteTransfer for the power, with the price of the power
    -- itself as Pw: the equation Pw ≈ (r ^ suc k) × 1# is `power-price`.
    transfer-of-power :
      (resp : ∀ {x y z} → x ≤ᵥ y → y ≈ z → x ≤ᵥ z) →
      (reflect : ∀ {a b} → (a × 1#) ≤ᵥ (b × 1#) → a ≤ b) →
      1 ≤ rank s → ∀ k (sk : Result (KZ.power (suc k) X)) {qs}
      (e ρ : ℕ → ℕ) (D h a b : ℕ) → 0 < b → D * a ≤ h * b →
      Primes qs → Unique qs →
      All (λ q → ((ρ q * b) × 1#) ≤ᵥ (a × price (NF.asTensor (ιM (KZ.power (suc k) X))))) qs →
      All (λ q → Approximant sk q (e q) (ρ q)) qs →
      budget e qs ^ (2 * (D ∸ h)) ≤ ∣ energy X ∣ ^ (D * suc k)
    transfer-of-power resp reflect r≥1 k sk e ρ D h a b 0<b Da≤hb =
      TT.two-site-transfer resp reflect r≥1 k sk e ρ D h a b 0<b Da≤hb _ (power-price k)
      where module TT = TST.Transfer.Of Pr _≤ᵥ_ s
