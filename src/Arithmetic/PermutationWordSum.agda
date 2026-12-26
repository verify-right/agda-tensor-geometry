{-# OPTIONS --safe --without-K #-}
-- Leibniz expansion of the alternating sign on words, as a sum over permutation words.
--
-- A word u = (u₁, …, u_d) over Fin a is a permutation word when its letters are pairwise distinct
-- (`Inj`); for d = a these are the one-line notations of the permutations of Fin a. The sign ε of
-- `Matrix.Determinant.Sign` is zero on every word with a repeated letter (`ε-injective`) and is the
-- sign of the sorting permutation otherwise. The single-column Leibniz identity is
--     ε(u) = Σ_{p permutation word} ε(p) · [u = p]            (`leibniz`),
-- where [u = p] = `gram u p` is the Kronecker delta of the word basis (`Tensor.WordBasis`).
-- Both sides vanish when u has a repeated letter; otherwise the sum collapses to the term p = u
-- (`Matrix.Determinant.weighted-units`). The sum over permutation words is the sum over all
-- words (`box`) weighted by the decidable indicator `ind` of `Inj`.
-- Scope: permutations are represented by injective words, not by `Tensor.WordBasis.Perm`.
-- Source: Leibniz formula for the determinant, e.g. Lang, Algebra, Ch. XIII §4.
module Arithmetic.PermutationWordSum where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable.Core using (_→?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Matrix.Determinant Z.+-*-commutativeRing using (box; weighted-units)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε)
open import Tensor.WordBasis using (Word; gram)
open import Arithmetic.SpechtVector using (ε-injective)

-- The letters of u are pairwise distinct.
Inj : ∀ {a d} → Word a d → Set
Inj u = ∀ i j → lookup u i ≡ lookup u j → i ≡ j

inj? : ∀ {a d} (u : Word a d) → Dec (Inj u)
inj? u = all? (λ i → all? (λ j → (lookup u i ≟ lookup u j) →? (i ≟ j)))

-- 1 on permutation words, 0 on the others.
ind : ∀ {a d} → Word a d → ℤ
ind u = if does (inj? u) then + 1 else + 0

private
  ind-yes : ∀ {Q : Set} (q : Dec Q) → Q → (if does q then + 1 else + 0) ≡ + 1
  ind-yes (yes _) _ = refl
  ind-yes (no ¬q) q = Data.Empty.⊥-elim (¬q q) where import Data.Empty

  ind-ε : ∀ {a d} (u : Word a d) → ind u ZB.* ε u ≡ ε u
  ind-ε u with ε u Z.≟ + 0
  ... | yes z = trans (cong (ind u ZB.*_) z) (trans (Z.*-zeroʳ (ind u)) (sym z))
  ... | no nz = trans (cong (ZB._* ε u) (ind-yes (inj? u) (ε-injective u nz))) (Z.*-identityˡ (ε u))

-- ε(u) = Σ_{p permutation word} ε(p) [u = p].
leibniz : ∀ {a d} (u : Word a d) → ε u ≡ box (λ p → (ind p ZB.* ε p) ZB.* gram u p)
leibniz u = trans (sym (ind-ε u)) (sym (weighted-units (λ p → ind p ZB.* ε p) u))
