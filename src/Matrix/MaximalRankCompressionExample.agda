{-# OPTIONS --safe --without-K #-}
-- Examples for `Matrix.MaximalRankCompression`.
--  * Over 𝔽₂ every matrix of the space {diag(a, b, a+b)} is singular, A = diag(1,1,0) has rank 2 = r and
--    B = diag(1,0,1) lies in the space, yet B₃₃ = 1 ≠ 0: the 3×3 minor of A + τB vanishes at both points τ ∈ 𝔽₂
--    but the lower-right block of B is not zero. The evaluation step needs |K| ≥ r + 2.
--  * Over ℤ, r = 1: if the 2×2 minors of diag(1,0) + τB vanish at τ = 1 and τ = 2 then B₂₂ = 0.
--  * `blocks` over ℤ for r = s = t = 1.
module Matrix.MaximalRankCompressionExample where

open import Data.Nat.Base using (ℕ)
import Data.Nat.Base
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

module F2 where
  open import Freyd.F2 using (F; _⊕_; _⊗_; isField; all2; o; i)
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  open import Matrix.Base (CommutativeRing.semiring Fld) using (Matrix)
  open import Matrix.Determinant Fld using (det)

  diag3 : F → F → F → Matrix 3 3
  diag3 a b c zero zero = a
  diag3 a b c (suc zero) (suc zero) = b
  diag3 a b c (suc (suc zero)) (suc (suc zero)) = c
  diag3 a b c _ _ = o

  space-singular : ∀ a b → det (diag3 a b (a ⊕ b)) ≡ o
  space-singular = all2 (λ a → ∀ b → det (diag3 a b (a ⊕ b)) ≡ o) (all2 _ refl refl) (all2 _ refl refl)

  A B : Matrix 3 3
  A = diag3 i i o
  B = diag3 i o i

  evaluate-fails : (∀ τ → det (λ x y → A x y ⊕ (τ ⊗ B x y)) ≡ o) × (B (suc (suc zero)) (suc (suc zero)) ≢ o)
  evaluate-fails = all2 _ refl refl , λ ()

module Z where
  open import Data.Integer.Base using (ℤ; +_; -_; _+_; _*_)
  import Data.Integer.Properties as ℤP
  open import Data.Integer.Base using (NonZero)
  Zr : CommutativeRing _ _
  Zr = ℤP.+-*-commutativeRing
  open import Matrix.Base (CommutativeRing.semiring Zr) using (Matrix)
  open import Matrix.Determinant Zr using (det)
  open import Matrix.Determinant.Two Zr using (det-2)
  open import Ring.IntegerSolver Zr using (solve; _:=_; _:+_; _:*_; :-_; con)

  A₁ : Matrix 2 2
  A₁ zero zero = + 1
  A₁ _ _ = + 0

  _+τ_ : ℤ → Matrix 2 2 → Matrix 2 2
  (τ +τ B) x y = A₁ x y + τ * B x y

  identity : ∀ a b c d →
    + 2 * d ≡ - (((+ 1 + + 2 * a) * (+ 0 + + 2 * d) + - ((+ 0 + + 2 * b) * (+ 0 + + 2 * c)))
                 + - (+ 4 * ((+ 1 + + 1 * a) * (+ 0 + + 1 * d) + - ((+ 0 + + 1 * b) * (+ 0 + + 1 * c)))))
  identity = solve 4 (λ a b c d → con (+ 2) :* d :=
      :- (((con (+ 1) :+ con (+ 2) :* a) :* (con (+ 0) :+ con (+ 2) :* d) :+ :- ((con (+ 0) :+ con (+ 2) :* b) :* (con (+ 0) :+ con (+ 2) :* c)))
          :+ :- (con (+ 4) :* ((con (+ 1) :+ con (+ 1) :* a) :* (con (+ 0) :+ con (+ 1) :* d) :+ :- ((con (+ 0) :+ con (+ 1) :* b) :* (con (+ 0) :+ con (+ 1) :* c)))))) refl

  evaluate-r1 : ∀ (B : Matrix 2 2) → det ((+ 1) +τ B) ≡ + 0 → det ((+ 2) +τ B) ≡ + 0 → B (suc zero) (suc zero) ≡ + 0
  evaluate-r1 B h1 h2 = ℤP.*-cancelˡ-≡ (+ 2) _ _ (trans two-d (sym (ℤP.*-zeroʳ (+ 2))))
    where
    e1 = trans (sym (det-2 ((+ 1) +τ B))) h1
    e2 = trans (sym (det-2 ((+ 2) +τ B))) h2
    two-d : + 2 * B (suc zero) (suc zero) ≡ + 0
    two-d = trans (identity (B zero zero) (B zero (suc zero)) (B (suc zero) zero) (B (suc zero) (suc zero)))
              (cong₂ (λ x y → - (x + - (+ 4 * y))) e2 e1)

  -- [[2, 3], [5, 0]] = [1;0]·[2 3] + [0;5]·[1 0]: a factorization of inner size 1 + 1 with empty sparse part.
  open import Matrix.MaximalRankCompression Zr using (blocks; normal)
  open import Matrix.SparseFactor Zr using (SF)
  ex-blocks : SF (1 Data.Nat.Base.+ 1) 0 (normal {1} {1} {1} (λ _ _ → + 2) (λ _ _ → + 3) (λ _ _ → + 5))
  ex-blocks = blocks {1} {1} {1} (λ _ _ → + 2) (λ _ _ → + 3) (λ _ _ → + 5)
