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
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong₂; refl; sym; trans; cong; subst)
import Matrix.Base as Mat
open Mat IP.+-*-semiring using (Matrix; _·_; I; delta-right; sum; sum-cong-≋; *-distribʳ-sum)
import Data.Fin.Properties as F
open import Relation.Nullary using (yes; no)
open import Algebra.Properties.Ring IP.+-*-ring using ([y-z]x≈yx-zx)
private module MN = Mat N.+-*-semiring
import Matrix.Kronecker as Kron
open import Matrix.IncidenceMinors using (Injection; δ)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong; ∏; det-column-scale)

private
  variable n m r k : ℕ

abs-I : ∀ (i j : Fin n) → ∣ I i j ∣ ≡ MN.I i j
abs-I zero zero = refl
abs-I zero (suc j) = refl
abs-I (suc i) zero = refl
abs-I (suc i) (suc j) = abs-I i j

sumN≡sum : (f : Fin m → ℕ) → sumN f ≡ MN.sum f
sumN≡sum {Nat.zero} f = refl
sumN≡sum {Nat.suc m} f = cong (f zero Nat.+_) (sumN≡sum (λ j → f (suc j)))

-- `volume` depends only on the ℓ¹ norms of the rows.
volume-cong-rows : (A : Matrix n m) (B : Matrix n k) →
  (∀ i → MN.sum (λ j → ∣ A i j ∣) ≡ MN.sum (λ j → ∣ B i j ∣)) →
  volume (tabulate A) ≡ volume (tabulate B)
volume-cong-rows {Nat.zero} A B eq = refl
volume-cong-rows {Nat.suc n} A B eq = Relation.Binary.PropositionalEquality.Core.cong₂ _*_
  (trans (sumN≡sum (λ j → ∣ A zero j ∣)) (trans (eq zero) (sym (sumN≡sum (λ j → ∣ B zero j ∣)))))
  (volume-cong-rows (λ i → A (suc i)) (λ i → B (suc i)) (λ i → eq (suc i)))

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
      (N.≤-reflexive (volume-cong-rows coeff A cost)))

module _ {n m r : ℕ} (A : Matrix n m)
         (src dst : Fin m → Fin n → Fin r) (v : Fin n → Fin r) where
  private
    original = mix A src dst v

  -- A separate integer scale a(j) belongs to each term, and w(l)
  -- to each selected vertex. They need agree only at visible endpoints.
  -- With a(j) a common multiple of the denominators divided by the
  -- corresponding row norm this clears the weighted minor inequality.
  module _ (a : Fin m → ℤ) (w : Fin n → ℤ)
           (left : ∀ i j l → v l ≡ src j i → w l ≡ a j)
           (right : ∀ i j l → v l ≡ dst j i → w l ≡ a j) where
    private
      scaled : Matrix n m
      scaled i j = A i j Z.* a j

      move : ∀ z l j → (v l ≡ z → w l ≡ a j) →
             δ (v l) z Z.* w l ≡ δ (v l) z Z.* a j
      move z l j h with v l F.≟ z
      ... | yes eq rewrite h eq = refl
      ... | no ne = trans (IP.*-zeroˡ (w l)) (sym (IP.*-zeroˡ (a j)))

      commute : ∀ b c d → (b Z.* c) Z.* d ≡ (b Z.* d) Z.* c
      commute b c d = trans (IP.*-assoc b c d)
        (trans (cong (b Z.*_) (IP.*-comm c d)) (sym (IP.*-assoc b d c)))

      rescale : ∀ i l → original i l Z.* w l ≡ mix scaled src dst v i l
      rescale i l = trans (*-distribʳ-sum (w l) (λ j → A i j Z.* entry j)) (sum-cong-≋ each)
        where
        entry = λ j → δ (v l) (dst j i) Z.- δ (v l) (src j i)
        across : ∀ j → entry j Z.* w l ≡ entry j Z.* a j
        across j = trans ([y-z]x≈yx-zx (w l) (δ (v l) (dst j i)) (δ (v l) (src j i)))
          (trans (cong₂ Z._-_ (move _ l j (right i j l)) (move _ l j (left i j l)))
            (sym ([y-z]x≈yx-zx (a j) (δ (v l) (dst j i)) (δ (v l) (src j i)))))
        each : ∀ j → (A i j Z.* entry j) Z.* w l ≡ scaled i j Z.* entry j
        each j = trans (IP.*-assoc (A i j) (entry j) (w l))
          (trans (cong (A i j Z.*_) (across j))
            (trans (sym (IP.*-assoc (A i j) (entry j) (a j))) (commute (A i j) (entry j) (a j))))

    weighted-bound : Injection v →
      ∣ det original ∣ * ∣ ∏ w ∣ ≤ volume (tabulate scaled)
    weighted-bound iv = N.≤-trans (N.≤-reflexive
      (trans (sym (IP.abs-* (det original) (∏ w)))
        (cong ∣_∣ (trans (sym (det-column-scale w original)) (det-cong rescale)))))
      (mixed-bound scaled src dst v iv)
