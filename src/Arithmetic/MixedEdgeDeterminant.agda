{-# OPTIONS --safe --without-K #-}
-- Different rows can use different edge dictionaries. Split the
-- coefficient index into (term,row) and put the coefficient only in
-- its own row. This does not change the ℓ¹ cost.
module Arithmetic.MixedEdgeDeterminant where

open import Arithmetic.IncidenceMixture using (volume; edges; incidence-mixture)
open import Arithmetic.MinorProductBound using (sumN)
open import Data.Nat.Base as Nat using (ℕ; _*_; _≤_)
import Data.Nat.Properties as N
open import Data.Integer.Base as Z using (ℤ; ∣_∣)
import Data.Integer.Properties as IP
open import Data.Fin.Base using (Fin; combine; remQuot; zero; suc)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Vec.Base using (tabulate)
open import Data.Product.Base using (_,_; uncurry)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
import Matrix.Base as Mat
open Mat IP.+-*-semiring using (Matrix; _·_; I; delta-right; sum; sum-cong-≋)
private module MN = Mat N.+-*-semiring
import Matrix.Kronecker as Kron
open import Matrix.IncidenceMinors using (Injection; δ)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong)

private
  variable n m r k : ℕ
  abs-I : ∀ (i j : Fin n) → ∣ I i j ∣ ≡ MN.I i j
  abs-I zero zero = refl
  abs-I zero (suc j) = refl
  abs-I (suc i) zero = refl
  abs-I (suc i) (suc j) = abs-I i j

  norm : (f : Fin m → ℕ) → sumN f ≡ MN.sum f
  norm {Nat.zero} f = refl
  norm {Nat.suc m} f = cong (f zero Nat.+_) (norm (λ j → f (suc j)))

  same : (A : Matrix n m) (B : Matrix n k) →
    (∀ i → MN.sum (λ j → ∣ A i j ∣) ≡ MN.sum (λ j → ∣ B i j ∣)) →
    volume (tabulate A) ≡ volume (tabulate B)
  same {Nat.zero} A B eq = refl
  same {Nat.suc n} A B eq = Relation.Binary.PropositionalEquality.Core.cong₂ _*_
    (trans (norm (λ j → ∣ A zero j ∣)) (trans (eq zero) (sym (norm (λ j → ∣ B zero j ∣)))))
    (same (λ i → A (suc i)) (λ i → B (suc i)) (λ i → eq (suc i)))

module _ {n m r : ℕ} (A : Matrix n m)
         (src dst : Fin m → Fin n → Fin r) (v : Fin n → Fin r) where

  mix : Matrix n n
  mix i l = sum (λ j → A i j Z.* (δ (v l) (dst j i) Z.- δ (v l) (src j i)))

  private
    pack : ∀ {a} {X : Set a} → (Fin m → Fin n → X) → Fin (m * n) → X
    pack f a = uncurry f (remQuot {m} n a)

    coeff : Matrix n (m * n)
    coeff i = pack (λ j h → A i j Z.* I h i)

    coeff-at : ∀ i j h → coeff i (combine j h) ≡ A i j Z.* I h i
    coeff-at i j h = cong (uncurry (λ a b → A i a Z.* I b i)) (remQuot-combine j h)

    basis = edges (pack src) (pack dst) v

    cost : ∀ i → MN.sum (λ j → ∣ coeff i j ∣) ≡ MN.sum (λ j → ∣ A i j ∣)
    cost i = trans (Kron.sum-combine N.+-*-commutativeSemiring m {n} (λ a → ∣ coeff i a ∣))
      (MN.sum-cong-≋ (λ j → trans (MN.sum-cong-≋ (each j)) (MN.delta-right i (λ _ → ∣ A i j ∣))))
      where
      each : ∀ j h → ∣ coeff i (combine j h) ∣ ≡ ∣ A i j ∣ * MN.I h i
      each j h = trans (cong ∣_∣ (coeff-at i j h))
        (trans (IP.abs-* (A i j) (I h i)) (cong (∣ A i j ∣ *_) (abs-I h i)))

    apply : ∀ i l → (coeff · basis) i l ≡ mix i l
    apply i l = trans (Kron.sum-combine IP.+-*-commutativeSemiring m {n} (λ a → coeff i a Z.* basis a l))
      (sum-cong-≋ (λ j → trans (sum-cong-≋ (each j)) (delta-right i (λ h → A i j Z.* entry j h))))
      where
      entry = λ j h → δ (v l) (dst j h) Z.- δ (v l) (src j h)
      each : ∀ j h → coeff i (combine j h) Z.* basis (combine j h) l ≡ (A i j Z.* entry j h) Z.* I h i
      each j h = trans (Relation.Binary.PropositionalEquality.Core.cong₂ Z._*_ (coeff-at i j h)
        (cong (uncurry entry) (remQuot-combine j h))) helper
        where
        helper : (A i j Z.* I h i) Z.* entry j h ≡ (A i j Z.* entry j h) Z.* I h i
        helper = trans (IP.*-assoc (A i j) (I h i) (entry j h))
          (trans (cong (A i j Z.*_) (IP.*-comm (I h i) (entry j h)))
                 (sym (IP.*-assoc (A i j) (entry j h) (I h i))))

  mixed-bound : Injection v → ∣ det mix ∣ ≤ volume (tabulate A)
  mixed-bound iv = N.≤-trans (N.≤-reflexive (cong ∣_∣ (sym (det-cong {M = coeff · basis} {N = mix} apply))))
    (N.≤-trans (incidence-mixture coeff (pack src) (pack dst) v iv)
      (N.≤-reflexive (same coeff A cost)))
