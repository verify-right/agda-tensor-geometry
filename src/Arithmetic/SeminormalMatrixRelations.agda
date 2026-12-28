{-# OPTIONS --safe --without-K #-}

-- The seminormal matrices satisfy the Coxeter relations of the symmetric group.
--
-- Let M_x be the matrix of the transposition σ_x = (x x+1) in Young's seminormal basis of a partition shape
-- (`Arithmetic.SeminormalMatrix`).  Then
--   * `matrix-involution`: M_x M_x = 1;
--   * `matrix-braid`:      M_x M_y M_x = M_y M_x M_y for y = x + 1;
--   * `matrix-commute`:    M_x M_u = M_u M_x if {x, x+1} and {u, u+1} are disjoint.
-- So x ↦ M_x defines a representation of the symmetric group by its Coxeter presentation.
--
-- The matrices are not multiplied out.  Both sides of a relation represent the same permutation of the entries, and
-- the basis is independent, so the matrices are equal (`Arithmetic.FunctionBasis.represents-unique`).
--
-- Reference: G. James, A. Kerber, The Representation Theory of the Symmetric Group (1981), §§3.2-3.3 (section titles only
-- checked).

module Arithmetic.SeminormalMatrixRelations where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Permutation.Components as PC
open import Data.Nat.Base using (suc)
import Data.Nat.Properties as ℕP
import Data.Rational.Properties as QP
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

open import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing) using (Matrix; _·_; _≋_; I)

open import Arithmetic.ColumnReadOrder using (Shape; size)
open import Arithmetic.FunctionBasis using (Represents; represents-id; represents-∘; represents-unique)
open import Arithmetic.JucysMurphyAdjacentTransposition using (conjugate-transpose)
open import Arithmetic.RowDescent using (Partition)
open import Arithmetic.SeminormalBasis using (dimension; basis; basis-independent; basis-extensional)
open import Arithmetic.SeminormalMatrix using (transpositionMatrix; matrix-represents; x≢y)
open import Arithmetic.TabloidDominanceGeneral using (module Swap)

private
  T : ∀ {n} → Fin n → Fin n → Fin n → Fin n
  T = PC.transpose

  fixed : ∀ {n} (x y : Fin n) {z} → z ≢ x → z ≢ y → T x y z ≡ z
  fixed {n} x y = Swap.T-other {n} {n} x y

  injective : ∀ {n} (x y : Fin n) {a b} → T x y a ≡ T x y b → a ≡ b
  injective {n} x y = Swap.T-inj {n} {n} x y

  involutive : ∀ {n} (x y : Fin n) z → T x y (T x y z) ≡ z
  involutive {n} x y = Swap.T-invol {n} {n} x y

-- (x y)(y z)(x y) = (x z) = (y z)(x y)(y z)
transpose-braid : ∀ {n} (x y z : Fin n) → x ≢ y → y ≢ z → x ≢ z → ∀ w →
  T x y (T y z (T x y w)) ≡ T y z (T x y (T y z w))
transpose-braid x y z x≢y y≢z x≢z w = trans
  (trans (conjugate-transpose (T x y) (injective x y) y z (T x y w))
    (cong₂ (λ u f → f u) (involutive x y w)
      (cong₂ T (PC.transpose[i,j,j]≡i x y) (fixed x y (x≢z ∘ sym) (y≢z ∘ sym)))))
  (sym (trans (conjugate-transpose (T y z) (injective y z) x y (T y z w))
    (cong₂ (λ u f → f u) (involutive y z w)
      (cong₂ T (fixed y z x≢y x≢z) (PC.transpose[i,j,i]≡j y z)))))

-- disjoint transpositions commute
transpose-commute : ∀ {n} (x y u v : Fin n) → u ≢ x → u ≢ y → v ≢ x → v ≢ y → ∀ w →
  T x y (T u v w) ≡ T u v (T x y w)
transpose-commute x y u v ux uy vx vy w = trans (conjugate-transpose (T x y) (injective x y) u v w)
  (cong₂ (λ a b → T a b (T x y w)) (fixed x y ux uy) (fixed x y vx vy))

module _ (cs : Shape) (P : Partition cs) where
  private
    n = size cs

    M : ∀ {x y : Fin n} → toℕ y ≡ suc (toℕ x) → Matrix (dimension cs P) (dimension cs P)
    M = transpositionMatrix cs P

    action : ∀ {x y : Fin n} (xy : toℕ y ≡ suc (toℕ x)) → Represents (basis cs P) (M xy) (λ r → r ∘ T x y)
    action = matrix-represents cs P

  matrix-involution : ∀ {x y : Fin n} (xy : toℕ y ≡ suc (toℕ x)) → M xy · M xy ≋ I
  matrix-involution {x} {y} xy = represents-unique (basis cs P) (basis-independent cs P)
    (represents-∘ (basis cs P) (action xy) (action xy)) (represents-id (basis cs P))
    (λ i r → basis-extensional cs P i (λ w → cong r (involutive x y w)))

  matrix-braid : ∀ {x y z : Fin n} (xy : toℕ y ≡ suc (toℕ x)) (yz : toℕ z ≡ suc (toℕ y)) →
    (M xy · M yz) · M xy ≋ (M yz · M xy) · M yz
  matrix-braid {x} {y} {z} xy yz = represents-unique (basis cs P) (basis-independent cs P)
    (represents-∘ (basis cs P) (represents-∘ (basis cs P) (action xy) (action yz)) (action xy))
    (represents-∘ (basis cs P) (represents-∘ (basis cs P) (action yz) (action xy)) (action yz))
    (λ i r → basis-extensional cs P i (λ w → cong r
      (transpose-braid x y z (x≢y cs P xy) (x≢y cs P yz) x≢z w)))
    where
    x≢z : x ≢ z
    x≢z e = ℕP.<-irrefl (trans (cong toℕ e) (trans yz (cong suc xy))) (ℕP.m<n⇒m<1+n (ℕP.n<1+n (toℕ x)))

  matrix-commute : ∀ {x y u v : Fin n} (xy : toℕ y ≡ suc (toℕ x)) (uv : toℕ v ≡ suc (toℕ u)) →
    u ≢ x → u ≢ y → v ≢ x → v ≢ y → M xy · M uv ≋ M uv · M xy
  matrix-commute {x} {y} {u} {v} xy uv ux uy vx vy = represents-unique (basis cs P) (basis-independent cs P)
    (represents-∘ (basis cs P) (action xy) (action uv)) (represents-∘ (basis cs P) (action uv) (action xy))
    (λ i r → basis-extensional cs P i (λ w → cong r (sym (transpose-commute x y u v ux uy vx vy w))))
