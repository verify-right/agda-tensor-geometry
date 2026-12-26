{-# OPTIONS --safe --without-K #-}
-- The Specht vector of a rectangular tableau as a sum over its column group.
--
-- Setting (see `Arithmetic.SpechtVector`): a rectangular tableau t has k columns of height a; V = ℤ^a;
-- words w ∈ {1..a}^d, d = k·a, index the basis of V^{⊗d}. The column group C_t is the product of k
-- copies of S_a (one permutation per column). Reading the boxes column by column, an element of C_t is
-- a list of k permutation words p₁, …, p_k (`Arithmetic.PermutationWordSum`), and the concatenation
-- y = p₁ ++ … ++ p_k is the row word of the tableau σ·t, up to the fixed relabelling `act (inv t)`.
--
-- `colsum a k f = Σ_{(p₁,…,p_k) ∈ (S_a)^k} ε(p₁)⋯ε(p_k) f(p₁ ++ … ++ p_k)` is defined by recursion on k,
-- which is the factorisation of the sum over the product group C = S_a × C′ (`colsum-suc`).
-- Results:
--   * `column-vector-colsum`: the ε-column product of `Tensor.SpechtColumns` is the signed sum of
--     the basis coefficients, column-vector x = colsum (λ y → [x = y]), by the single-column Leibniz
--     identity `Arithmetic.PermutationWordSum.leibniz` and `gram` of a concatenation (`gram-++`);
--   * `v-eq-sum`: v_t(w) = Σ_{σ ∈ C_t} sgn(σ) [w = ρ_{σ·t}], with ρ_{σ·t} = act (inv t) y,
--     i.e. the coefficient of v_t = Σ sgn(σ) w_{σ·t} at w. For σ = 1, y is the row word and
--     ρ_t = `Arithmetic.SpechtVector.rho`.
-- Scope: S_a is represented by injective words, and the sign of a permutation is the word sign ε.
-- Source: Specht vectors in Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here);
-- James, The Representation Theory of the Symmetric Groups, LNM 682, Def. 8.2.
module Arithmetic.SpechtColumnGroup where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; take; drop)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

open import Matrix.Determinant Z.+-*-commutativeRing using (box; box-cong; box-scale)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:*_)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (I)
open import Tensor.WordBasis using (Word; gram; Perm; act; gram-act)
open import Tensor.WordPermutation using (inv; act-inv)
open import Tensor.SpechtColumns using (size; column-vector; tableau-vector)
open import Arithmetic.PermutationWordSum using (ind; leibniz)
open import Arithmetic.SpechtVector using (rect; v)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

------------------------------------------------------------------------
-- The Kronecker delta of a concatenation

gram-++ : ∀ {a} m {n} (x : Word a (m + n)) (u : Word a m) (r : Word a n) →
  gram x (u ++ r) ≡ gram (take m x) u ⊗ gram (drop m x) r
gram-++ zero x [] r = sym (Z.*-identityˡ (gram x r))
gram-++ (suc m) (y ∷ x) (z ∷ u) r = trans (cong (I y z ⊗_) (gram-++ m x u r)) (sym (Z.*-assoc (I y z) _ _))

------------------------------------------------------------------------
-- The sum over the column group

-- Σ over (p₁,…,p_k) of ε(p₁)⋯ε(p_k) f(p₁ ++ … ++ p_k), recursion on k.
colsum : ∀ a k → (Word a (size (rect a k)) → ℤ) → ℤ
colsum a zero f = f []
colsum a (suc k) f = box {d = a} (λ p → (ind p ⊗ ε p) ⊗ colsum a k (λ r → f (p ++ r)))

colsum-cong : ∀ a k {f g : Word a (size (rect a k)) → ℤ} → (∀ y → f y ≡ g y) → colsum a k f ≡ colsum a k g
colsum-cong a zero e = e []
colsum-cong a (suc k) e = box-cong {d = a} (λ p → cong ((ind p ⊗ ε p) ⊗_) (colsum-cong a k (λ r → e (p ++ r))))

colsum-scale : ∀ a k c (f : Word a (size (rect a k)) → ℤ) → colsum a k (λ y → c ⊗ f y) ≡ c ⊗ colsum a k f
colsum-scale a zero c f = refl
colsum-scale a (suc k) c f =
  trans (box-cong {d = a} (λ p → trans (cong ((ind p ⊗ ε p) ⊗_) (colsum-scale a k c (λ r → f (p ++ r))))
    (solve 4 (λ i e c s → (i :* e) :* (c :* s) := c :* ((i :* e) :* s)) refl (ind p) (ε p) c _)))
  (box-scale {d = a} c (λ p → (ind p ⊗ ε p) ⊗ colsum a k (λ r → f (p ++ r))))

------------------------------------------------------------------------
-- The ε-column product is the column-group sum

column-vector-colsum : ∀ a k (x : Word a (size (rect a k))) →
  column-vector a (rect a k) x ≡ colsum a k (λ y → gram x y)
column-vector-colsum a zero [] = refl
column-vector-colsum a (suc k) x =
  trans (cong (ε t ⊗_) (column-vector-colsum a k r))
  (trans (Z.*-comm (ε t) C)
  (trans (cong (C ⊗_) (leibniz t))
  (trans (sym (box-scale {d = a} C F))
         (sym (box-cong {d = a} pt)))))
  where
  t = take a x
  r = drop a x
  C = colsum a k (λ y → gram r y)
  F : Word a a → ℤ
  F p = (ind p ⊗ ε p) ⊗ gram t p
  pt : ∀ p → (ind p ⊗ ε p) ⊗ colsum a k (λ y → gram x (p ++ y)) ≡ C ⊗ F p
  pt p = trans (cong ((ind p ⊗ ε p) ⊗_)
           (trans (colsum-cong a k (λ y → gram-++ a x p y)) (colsum-scale a k (gram t p) (λ y → gram r y))))
         (solve 4 (λ i e g c → (i :* e) :* (g :* c) := c :* ((i :* e) :* g)) refl (ind p) (ε p) (gram t p) C)

-- v_t(w) = Σ_{σ ∈ C_t} sgn(σ) [w = ρ_{σ·t}], ρ_{σ·t} = act (inv t) y for y the concatenated permutation words.
v-eq-sum : ∀ a k (t : Perm (size (rect a k))) (w : Word a (size (rect a k))) →
  v a k t w ≡ colsum a k (λ y → gram w (act (inv t) y))
v-eq-sum a k t w = trans (column-vector-colsum a k (act t w)) (colsum-cong a k pt)
  where
  pt : ∀ y → gram (act t w) y ≡ gram w (act (inv t) y)
  pt y = trans (sym (gram-act (inv t) (act t w) y)) (cong (λ z → gram z (act (inv t) y)) (act-inv t w))
