{-# OPTIONS --safe --without-K #-}
-- Eto, Lemma A.5, the three local coordinate selections.
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TriangleSelection {c e} (R : CommutativeSemiring c e) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; _≟_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Tensor.Finite R using (Tensor; I)
open import Tensor.Restriction R using (Restricts)
open import Arithmetic.CopyRestriction R using (unit; unit-entry)
open import Arithmetic.GroupedWordProjection R using (I-diag; I-off; select-restricts)

three : ℕ → Data.List.Base.List ℕ
three n = n ∷ n ∷ n ∷ []

-- The letters are (i,j), (j′,k), (i′,k′). Each wire tests one equality.
private
  wires : ∀ {n} → Fin n × Fin n → Fin n × Fin n → Fin n × Fin n → Carrier
  wires x y z = I (proj₁ x) (proj₁ z) * (I (proj₂ x) (proj₁ y) * I (proj₂ y) (proj₂ z))

triangle : ∀ n → Tensor (three (n · n))
triangle n (a , b , c , tt) = wires x y z
  where
  x = remQuot {n} n a
  y = remQuot {n} n b
  z = remQuot {n} n c

label : ∀ m → Tensor (three m)
label m = unit m (three 1)

module Select {m n} (i j k : Fin m → Fin n)
  (unique : ∀ a b c → i a ≡ i c → j a ≡ j b → k b ≡ k c → (a ≡ b) × (a ≡ c)) where

  private
    miss : ∀ a b c → ¬ ((a ≡ b) × (a ≡ c)) →
      I (i a) (i c) * (I (j a) (j b) * I (k b) (k c)) ≈ 0#
    miss a b c ne with i a ≟ i c | j a ≟ j b | k b ≟ k c
    ... | no f | _ | _ = trans (*-cong (I-off f) refl) (zeroˡ _)
    ... | yes _ | no f | _ = trans (*-cong refl (trans (*-cong (I-off f) refl) (zeroˡ _))) (zeroʳ _)
    ... | yes _ | yes _ | no f = trans (*-cong refl (trans (*-cong refl (I-off f)) (zeroʳ _))) (zeroʳ _)
    ... | yes x | yes y | yes z = ⊥-elim (ne (unique a b c x y z))

    compare : ∀ a b c →
      I (i a) (i c) * (I (j a) (j b) * I (k b) (k c)) ≈ I a b * (I a c * 1#)
    compare a b c with a ≟ b | a ≟ c
    ... | no f | _ = trans (miss a b c (λ p → f (proj₁ p)))
      (sym (trans (*-cong (I-off f) refl) (zeroˡ _)))
    ... | yes _ | no f = trans (miss a b c (λ p → f (proj₂ p)))
      (sym (trans (*-cong refl (trans (*-cong (I-off f) refl) (zeroˡ _))) (zeroʳ _)))
    ... | yes E.refl | yes E.refl = trans
      (*-cong (I-diag (i a)) (*-cong (I-diag (j a)) (I-diag (k a))))
      (sym (*-cong (I-diag a) (*-cong (I-diag a) refl)))

    entry : ∀ a b c → triangle n (combine (i a) (j a) , combine (j b) (k b) , combine (i c) (k c) , tt)
      ≈ label m (a , b , c , tt)
    entry a b c = trans (reflexive (E.cong₂ (λ x yz → wires x (proj₁ yz) (proj₂ yz))
      (remQuot-combine (i a) (j a))
      (E.cong₂ _,_ (remQuot-combine (j b) (k b)) (remQuot-combine (i c) (k c)))))
      (trans (compare a b c)
        (sym (unit-entry {m} {1} {1 ∷ 1 ∷ []} a (b , c , tt))))

  extract : Restricts (triangle n) (label m)
  extract = select-restricts {three m} {three (n · n)}
    ((λ a → combine (i a) (j a)) , (λ b → combine (j b) (k b)) ,
      (λ c → combine (i c) (k c)) , tt) (triangle n) (label m)
    (λ { (a , b , c , tt) → entry a b c })
