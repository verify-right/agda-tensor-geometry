{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.FermionResolution {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Arithmetic.FermionBasis
open import Arithmetic.FermionOperators R using (act)
open import Arithmetic.FermionTransition R
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (_≟_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Data.Empty using (⊥-elim)
open import Matrix.Base semiring using (sum; I; delta-left; sum-zero; sum-cong-≋; *-distribˡ-sum)

private variable n k : ℕ

probe : ∀ k → Basis n k → State n → Carrier
probe k i x with degree x ≟ k
... | no _ = 0#
... | yes p with complete x p
...   | j , _ = I j i

entry : (i j : Basis n k) → probe k j (decode {n} {k} i) ≈ I i j
entry {n} {k} i j with degree (decode {n} {k} i) ≟ k
... | no ne = ⊥-elim (ne (weight {n} {k} i))
... | yes p with complete (decode {n} {k} i) p
...   | t , e rewrite unique {n} {k} t i e = refl

resolve : ∀ b (i : Fin n) x k → shift b (degree x) ≡ k → ∀ f →
  sum (λ j → act b i (probe k j) x * f (decode {n} {k} j)) ≈ act b i f x
resolve {n} b i x k h f with column b i x
... | blocked z = trans (sum-cong-≋ {choose n k} (λ j →
  trans (*-cong (z (probe k j)) refl) (zeroˡ _))) (trans (sum-zero (choose n k)) (sym (z f)))
... | single y e a p with complete y (E.trans (output b _ _ e) h)
...   | t , E.refl = trans (sum-cong-≋ {choose n k} term)
  (trans (sym (*-distribˡ-sum {choose n k} a _))
    (trans (*-cong refl (delta-left t (λ j → f (decode {n} {k} j)))) (sym (p f))))
  where
  term : ∀ j → act b i (probe k j) x * f (decode {n} {k} j) ≈
                 a * (I t j * f (decode {n} {k} j))
  term j = trans (*-cong (trans (p (probe k j)) (*-cong refl (entry {n} {k} t j))) refl)
    (*-assoc _ _ _)
