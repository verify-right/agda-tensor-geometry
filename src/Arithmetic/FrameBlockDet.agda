{-# OPTIONS --safe --without-K #-}
-- Determinant of a block-diagonal frame matrix over ℤ (task D14, product formula).
--
-- For blocks F a : Matrix 2 2 (a : Fin r), the matrix `bdiag F` of `Arithmetic.FrameBlockMinor` satisfies
--     det (bdiag F) = Π_a det (F a),
-- where Π is the ordered product of `Π` below. The proof is induction on r: the first block splits off
-- as `bd (F 0) (bdiag (F ∘ suc))` (`Matrix.BlockDiagonal`), and `Matrix.DeterminantBlockDiagonal.det-bd`
-- applies.
--
-- Results.
--   (P1) `bdiag-det`: det (bdiag F) ≡ Π r (λ a → det (F a)).
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.8.5 (determinants of block matrices).
-- Only ℤ is treated.
module Arithmetic.FrameBlockDet where

open import Algebra.Bundles using (CommutativeRing)
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; combine)
open import Data.Fin.Properties using (combine-remQuot)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; I; _≋_)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong; det-identity)
open import Matrix.BlockDiagonal ZP.+-*-commutativeRing using (bd)
open import Matrix.DeterminantBlockDiagonal ZP.+-*-commutativeRing using (det-bd; bd-ll; bd-lr; bd-rl; bd-rr)
open import Arithmetic.FrameBlockMinor using (bdiag; blk; sub; bdiag-combine)

------------------------------------------------------------------------
-- The ordered product over Fin r

Π : ∀ r → (Fin r → ℤ) → ℤ
Π zero f = + 1
Π (suc r) f = f Fin.zero * Π r (λ a → f (Fin.suc a))

------------------------------------------------------------------------
-- Splitting off the first block

-- Every index is a combination of its block and its position inside the block.
x-split : ∀ {n} (x : Fin (n ℕ.* 2)) → combine (blk {n} x) (sub {n} x) ≡ x
x-split {n} x = combine-remQuot {n} 2 x

head-combine : ∀ {r} (F : Fin (suc r) → Matrix 2 2) (a b : Fin (suc r)) (s t : Fin 2) →
  bdiag F (combine a s) (combine b t) ≡
  bd (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) (combine a s) (combine b t)
head-combine {r} F Fin.zero Fin.zero s t =
  P.trans (bdiag-combine F Fin.zero Fin.zero s t)
  (P.trans (ZP.*-identityˡ (F Fin.zero s t))
           (P.sym (bd-ll (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) s t)))
head-combine {r} F Fin.zero (Fin.suc b) s t =
  P.trans (bdiag-combine F Fin.zero (Fin.suc b) s t)
  (P.trans (ZP.*-zeroˡ (F Fin.zero s t))
           (P.sym (bd-lr (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) s (combine b t))))
head-combine {r} F (Fin.suc a) Fin.zero s t =
  P.trans (bdiag-combine F (Fin.suc a) Fin.zero s t)
  (P.trans (ZP.*-zeroˡ (F (Fin.suc a) s t))
           (P.sym (bd-rl (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) (combine a s) t)))
head-combine {r} F (Fin.suc a) (Fin.suc b) s t =
  P.trans (bdiag-combine F (Fin.suc a) (Fin.suc b) s t)
  (P.sym (P.trans (bd-rr (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) (combine a s) (combine b t))
                  (bdiag-combine (λ c → F (Fin.suc c)) a b s t)))

bdiag-head : ∀ {r} (F : Fin (suc r) → Matrix 2 2) (x y : Fin (suc r ℕ.* 2)) →
  bdiag F x y ≡ bd (F Fin.zero) (bdiag (λ c → F (Fin.suc c))) x y
bdiag-head {r} F x y =
  P.trans (P.cong₂ (bdiag F) (P.sym (x-split {suc r} x)) (P.sym (x-split {suc r} y)))
  (P.trans (head-combine F (blk {suc r} x) (blk {suc r} y) (sub {suc r} x) (sub {suc r} y))
           (P.cong₂ (bd (F Fin.zero) (bdiag (λ c → F (Fin.suc c)))) (x-split {suc r} x) (x-split {suc r} y)))

------------------------------------------------------------------------
-- (P1) Product formula

bdiag-det : ∀ {r} (F : Fin r → Matrix 2 2) → det (bdiag F) ≡ Π r (λ a → det (F a))
bdiag-det {zero} F = P.trans (det-cong {M = bdiag F} {N = I {zero ℕ.* 2}} (λ ())) (det-identity (zero ℕ.* 2))
bdiag-det {suc r} F =
  P.trans (det-cong (bdiag-head F))
  (P.trans (det-bd (F Fin.zero) (bdiag (λ c → F (Fin.suc c))))
           (P.cong (det (F Fin.zero) *_) (bdiag-det (λ c → F (Fin.suc c)))))
