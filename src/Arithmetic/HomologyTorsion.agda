{-# OPTIONS --safe --without-K #-}
-- Torsion of the homology of a complex of free abelian groups, from its incoming matrix alone.
--
-- For integer matrices ℤⁿ –Q→ ℤᵐ –P→ ℤᵖ with P·Q = 0,
--
--     Tor(ker P / im Q) = Tor(coker Q).
--
-- If (k+1)·x = Q·y then (k+1)·P·x = P·Q·y = 0, so P·x = 0 because ℤᵖ is torsion-free: a torsion class of
-- coker Q is represented by a cycle. No splitting of coker Q is chosen. With `TorsionDeterminantalDivisor`, the
-- order is the gcd of the r×r minors of Q, r = rank Q.
--
--   `cycle`              torsion modulo im Q implies P·x = 0;
--   `homology-torsion`   |Tor(coker Q)| = h  gives  |Tor(ker P / im Q)| = h;
--   `transferred`        the same for any group isomorphic to ker P / im Q;
--   `homology-minors`    some r is the rank of Q, and |Tor(ker P / im Q)| = gcd of the r×r minors of Q.
--
-- Source: M. Tomov, Arithmetic tensor geometry and algebraic topology, proof of Theorem 6.1 (Appendix N.1),
-- https://hexagonmath.org/pdf/2612.06018v1, where the exact sequence 0 → H → coker Q → im P → 0 with im P free is used.
module Arithmetic.HomologyTorsion where

open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Arithmetic.Saturation using (scale; linear)
open import Arithmetic.MatrixIndex using (_⊞_; columns; action; module Quot)
open import Arithmetic.SmithTorsionDiagonal using () renaming (Torsion to Torsion-mod)
open import Arithmetic.TorsionSubgroup using (TorsionCount)
open import Arithmetic.TorsionDeterminantalDivisor using (minors-gcd; torsion-count)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank) renaming (unique to rank-unique)
open import Group.ExactIndex using (order; order-unique)
open import Group.Torsion using (Torsion; TorsionOrder; Iso; inverse; torsion-order)
open import Group.SubquotientHomology using (homology)
import Algebra.Properties.Monoid.Mult as Mult

private
  variable m n p : ℕ

  vanish : (y : Matrix n 1) → O {p} · y ≋ O
  vanish {n} y i j = trans (sum-cong-≋ (λ l → Z.*-zeroˡ (y l j))) (sum-zero n)

module _ (Q : Matrix m n) (P : Matrix p m) (complex : P · Q ≋ O) where

  H : AbelianGroup _ _
  H = homology (columns n) (columns m) (columns p) (action Q) (action P)

  cycle : ∀ x → Torsion-mod Q x → P · x ≋ O
  cycle x (k , y , e) i j = Z.*-cancelʳ-≡ ((P · x) i j) (+ 0) (+ suc k)
    (trans (sym (linear P (+ suc k) x i j))
      (trans (·-cong {A = P} ≋-refl (≋-sym e) i j)
        (trans (sym (·-assoc P Q y i j))
          (trans (·-cong {B = y} complex ≋-refl i j) (vanish y i j)))))

  private
    module M = Mult (AbelianGroup.monoid H)
    open Quot Q using (_∼_; class-zero; embed)
    module G = AbelianGroup H

    -- The n-fold sum in H is computed entrywise.
    multiple : ∀ k (x : G.Carrier) → proj₁ (k M.× x) ≋ scale (+ k) (proj₁ x)
    multiple zero x i j = sym (Z.*-zeroʳ (proj₁ x i j))
    multiple (suc k) x i j = trans (cong (λ z → proj₁ x i j + z) (multiple k x i j)) (sym (Z.*-suc (proj₁ x i j) (+ k)))

    into : (x : G.Carrier) → Torsion-mod Q (proj₁ x) → Torsion H x
    into x (k , y , e) = k , y ,
      λ i j → trans (multiple (suc k) x i j) (trans (sym (e i j)) (sym (Z.+-identityʳ _)))

    out : (x : G.Carrier) → Torsion H x → Torsion-mod Q (proj₁ x)
    out x (k , y , e) = k , y ,
      λ i j → trans (sym (Z.+-identityʳ _)) (trans (sym (e i j)) (multiple (suc k) x i j))

  homology-torsion : ∀ {h} → TorsionCount Q h → TorsionOrder H h
  homology-torsion (order rep covers unique) = order
    (λ b → point b , into (point b) (proj₂ (rep b)))
    (λ x → covers (proj₁ (proj₁ x) , out (proj₁ x) (proj₂ x)))
    unique
    where
    point = λ b → proj₁ (rep b) , cycle (proj₁ (rep b)) (proj₂ (rep b))

  homology-minors : ∃ λ r → Rank (λ i j → ι (Q i j)) r × TorsionOrder H (minors-gcd Q r)
  homology-minors = let r , ρ , t = torsion-count Q in r , ρ , homology-torsion t

  -- The same for every group isomorphic to ker P / im Q.
  module _ {a α} {G : AbelianGroup a α} (e : Iso G H) where

    transferred : ∃ λ r → Rank (λ i j → ι (Q i j)) r × TorsionOrder G (minors-gcd Q r)
    transferred = let r , ρ , t = homology-minors in r , ρ , torsion-order (inverse e) t

    transferred-minors : ∀ {r h} → Rank (λ i j → ι (Q i j)) r → TorsionOrder G h → h ≡ minors-gcd Q r
    transferred-minors ρ t = let s , σ , u = transferred in
      trans (order-unique t u) (cong (minors-gcd Q) (rank-unique σ ρ))
