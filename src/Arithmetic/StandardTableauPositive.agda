{-# OPTIONS --safe --without-K #-}
-- Gram entries of polytabloids of related standard tableaux are positive.
--
-- For standard tableaux t and u of the a × k rectangle, ⟨v_u, v_t⟩ = Σ_w v_u(w)·v_t(w) is the sum over words w.
-- If u has the same entries as t, then ⟨v_u, v_t⟩ = ‖v_t‖² > 0 because v_t(ρ_t) = 1.  If u arises from t by an
-- exchange of two entries, every term is zero or a square, since a word in the support of both polytabloids is
-- fixed by the exchange (`Arithmetic.StandardTableauCommon.common`), and the term at the word of
-- `Arithmetic.StandardTableauWitness.witness` is a nonzero square.  A sum of nonnegative integers with a positive
-- term is positive (`Tensor.InvariantLeadingWord.box-term`).
module Arithmetic.StandardTableauPositive where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Integer.Base as ZB using (ℤ; +_; _≤_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Nullary.Decidable using ()
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Matrix.Determinant Z.+-*-commutativeRing using (box; box-cong)
open import Tensor.WordBasis using (Word; Perm; act; inner)
open import Tensor.SpechtColumns using (size; column-vector)
open import Tensor.InvariantLeadingWord using (box-term; norm-positive)
open import Arithmetic.KaramataEquality using (0≤i*i)
open import Arithmetic.SpechtVector using (rect; v; rho; v-pivot)
open import Arithmetic.SpechtStandard using (StdTab; tab)
open import Arithmetic.SpechtStandardBasis using (v-cong)
open import Arithmetic.StandardTableauPaths using (Exchange; Move)
open import Arithmetic.StandardTableauCommon using (common)
open import Arithmetic.StandardTableauWitness using (witness)

module _ (a k : ℕ) where

  private
    val : StdTab a k → Word a (size (rect a k)) → ℤ
    val t = v a k (tab t)

    act⇒val : ∀ t u w → act (tab t) w ≡ act (tab u) w → val t w ≡ val u w
    act⇒val t u w e = cong (column-vector a (rect a k)) e

    nonzero-square : ∀ {x : ℤ} → ¬ x ≡ + 0 → + 0 ZB.< x ZB.* x
    nonzero-square {x} nz = Z.≤∧≢⇒< (0≤i*i x) (λ e → zero (Z.i*j≡0⇒i≡0∨j≡0 x (sym e)))
      where
      zero : _ → _
      zero (inj₁ z) = nz z
      zero (inj₂ z) = nz z

    term-nonneg : ∀ t u → Exchange a k t u → ∀ w → + 0 ≤ val u w ZB.* val t w
    term-nonneg t u ex w = go (val u w Z.≟ + 0) (val t w Z.≟ + 0)
      where
      go : Dec (val u w ≡ + 0) → Dec (val t w ≡ + 0) → + 0 ≤ val u w ZB.* val t w
      go (yes z) _ = Z.≤-reflexive (sym (trans (cong (ZB._* val t w) z) (Z.*-zeroˡ (val t w))))
      go (no _) (yes z) = Z.≤-reflexive (sym (trans (cong (val u w ZB.*_) z) (Z.*-zeroʳ (val u w))))
      go (no nu) (no nt) = subst (λ x → + 0 ≤ x ZB.* val t w) (act⇒val t u w (common a k t u ex w nt nu)) (0≤i*i (val t w))

  positive : ∀ t u → Move a k t u → + 0 ZB.< inner (val u) (val t)
  positive t u (inj₁ same) = subst (+ 0 ZB.<_) (sym eq) (norm-positive (val t) (rho a k (tab t)) pivot-nz)
    where
    eq : inner (val u) (val t) ≡ inner (val t) (val t)
    eq = box-cong (λ w → cong (ZB._* val t w) (sym (v-cong t u same w)))
    pivot-nz : ¬ val t (rho a k (tab t)) ≡ + 0
    pivot-nz h = one≢zero (trans (sym (v-pivot a k (tab t))) h)
      where one≢zero : ¬ + 1 ≡ + 0
            one≢zero ()
  positive t u (inj₂ ex) with witness a k t u ex
  ... | w₀ , nt , acts = Z.<-≤-trans square (box-term (λ w → val u w ZB.* val t w) (term-nonneg t u ex) w₀)
    where
    eq : val t w₀ ≡ val u w₀
    eq = act⇒val t u w₀ acts
    square : + 0 ZB.< val u w₀ ZB.* val t w₀
    square = subst (λ x → + 0 ZB.< x ZB.* val t w₀) eq (nonzero-square nt)
