{-# OPTIONS --safe --without-K #-}
-- Evaluate the last leg of Eto's square on the supplied tensor.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareActionCentre {c ℓ} (R : CommutativeRing c ℓ) where

private module K = CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_*_ to _·_)
open import Data.Fin.Base using (Fin; combine)
open import Data.Product.Base using (_,_)
import Data.List.Base
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as E using (_≢_)
open import Polynomial.ListRing R using (polyRing; Poly; const; coeffs; cons-cong; *-congʳ)
private
  P = CommutativeRing.commutativeSemiring polyRing
  module M = CommutativeRing polyRing
open import Matrix.Base K.semiring using (Matrix; I)
open import Matrix.Base M.semiring using (sum; sum-cong-≋)
open import Matrix.Kronecker P using (sum-combine)
open import Arithmetic.SelectionScatter P using (sum-single)
open import Arithmetic.SquareActionPair P using (kill; vanish)
open import Arithmetic.SquareStar K.semiring using (centre; I-diag; I-off)
open import Arithmetic.SquareSupplyNodeOff K.semiring using (supply-node-off-left; supply-node-off-right)
import Arithmetic.SquareSupplyTensor K.commutativeSemiring as Supply

lift-zero : ∀ {a} → a K.≈ K.0# → const a M.≈ M.0#
lift-zero p = coeffs λ { zero → p ; (suc _) → K.refl }

module At (q L : ℕ) (C : Matrix q q) (O : Fin (L · L) → Poly) where
  open Supply.At q L
  private
    X = Fin (q · L)
    Z = Fin (L · L)
    term : X → X → X → X → Z → Poly
    term x y z t o = O o M.* const (S C (x , y , z , t , o , tt))

  last : X → X → X → X → Poly
  last x y z t = sum (term x y z t)

  private
    mismatch : ∀ h h′ {i j : Fin L} → i ≢ j → node (combine h i) ≢ node (combine h′ j)
    mismatch h h′ {i} {j} ne e = ne (E.trans (E.sym (node-combine h i))
      (E.trans e (node-combine h′ j)))

  right : ∀ k k′ x y i j → i ≢ j → last x y (combine k i) (combine k′ j) M.≈ M.0#
  right k k′ x y i j ne = vanish (term x y z t) λ o → kill (O o) (lift-zero
    (supply-node-off-right C (primary x) (primary y) (primary z) (primary t)
      (node x) (node y) (mismatch k k′ ne) (ℓ-part o) (m-part o)))
    where
    z = combine k i
    t = combine k′ j

  left : ∀ h h′ z t i j → i ≢ j → last (combine h i) (combine h′ j) z t M.≈ M.0#
  left h h′ z t i j ne = vanish (term x y z t) λ o → kill (O o) (lift-zero
    (supply-node-off-left C (primary x) (primary y) (primary z) (primary t)
      (mismatch h h′ ne) (node z) (node t) (ℓ-part o) (m-part o)))
    where
    x = combine h i
    y = combine h′ j

  diagonal : ∀ h h′ k k′ i j →
    last (combine h i) (combine h′ i) (combine k j) (combine k′ j) M.≈
    O (combine i j) M.* const (centre C h h′ k k′)
  diagonal h h′ k k′ i j =
    M.trans (sum-combine L {L} f)
    (M.trans (sum-single i (λ a → sum (λ b → f (combine a b)))
      (λ a ne → vanish (λ b → f (combine a b)) λ b →
        kill (O (combine a b)) (lift-zero (K.trans (decode a b) (off₁ a b ne)))))
    (M.trans (sum-single j (λ b → f (combine i b))
      (λ b ne → kill (O (combine i b)) (lift-zero (K.trans (decode i b) (off₂ b ne)))))
      (*-congʳ (O (combine i j))
        (cons-cong {p = Data.List.Base.[]} {q = Data.List.Base.[]} (K.trans (decode i j) hit) M.refl))))
    where
    f = term (combine h i) (combine h′ i) (combine k j) (combine k′ j)
    decode = combine-eq C h h′ k k′ i i j j
    open CommutativeRing R hiding (*-congʳ)
    d : Fin L → Fin L → Carrier
    d x y = I x y * I x y
    s = centre C h h′ k k′
    miss : ∀ x y → y ≢ x → d x y ≈ 0#
    miss x y ne = trans (*-cong (I-off (λ e → ne (E.sym e))) refl) (zeroˡ _)
    off₁ : ∀ a b → a ≢ i → s * (d i a * d j b) ≈ 0#
    off₁ a b ne = trans (*-cong refl (trans (*-cong (miss i a ne) refl) (zeroˡ _))) (zeroʳ _)
    off₂ : ∀ b → b ≢ j → s * (d i i * d j b) ≈ 0#
    off₂ b ne = trans (*-cong refl (trans (*-cong refl (miss j b ne)) (zeroʳ _))) (zeroʳ _)
    unit : ∀ x → d x x ≈ 1#
    unit x = trans (*-cong (I-diag x) (I-diag x)) (*-identityˡ _)
    hit : s * (d i i * d j j) ≈ s
    hit = trans (*-cong refl (trans (*-cong (unit i) (unit j)) (*-identityˡ _))) (*-identityʳ _)
