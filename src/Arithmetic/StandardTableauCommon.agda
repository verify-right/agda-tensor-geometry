{-# OPTIONS --safe --without-K #-}
-- Words in the support of two exchanged polytabloids give the same arrangement.
--
-- Let t and u be standard tableaux that differ by exchanging the entries x = t(p) and y = t(q) of boxes p = (c, r) and
-- q = (e, s) with c ≠ e.  If w is a word with v_t(w) ≠ 0 and v_u(w) ≠ 0, then w_x = w_y, and therefore t·w = u·w.
--
-- Proof.  By `Arithmetic.SpechtVector.v-columns` the letters of w on the entries of column c of t are distinct,
-- hence (a map Fin a → Fin a being injective) all letters occur.  So w_y occurs in column c of t, in some row r′.
-- If r′ ≠ r, the box (c, r′) is neither p nor q, so u has the same entry there.  In column c of u the rows r′ and r
-- then both carry the letter w_y (row r carries u(p) = y), contradicting v_u(w) ≠ 0.  Hence r′ = r and w_x = w_y.
module Arithmetic.StandardTableauCommon where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (lookup)
open import Data.Vec.Properties using (tabulate-cong)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Finite.Injection using (injective-surjective)
open import Tensor.WordBasis using (Word; Perm; act)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector using (rect; box; v; v-columns; rowword; lookup-rowword)
open import Arithmetic.SpechtStandard using (StdTab; tab; box-col-injective)
open import Arithmetic.StandardTableauPaths using (entry; Exchange)

module _ (a k : ℕ) where

  private
    box-row-injective : ∀ {c : Fin k} {r r′ : Fin a} → box {a} {k} c r ≡ box c r′ → r ≡ r′
    box-row-injective {c} {r} {r′} e₀ =
      trans (sym (lookup-rowword c r)) (trans (cong (lookup (rowword a k)) e₀) (lookup-rowword c r′))

    -- The letter at the exchanged entries agrees, once a row r′ of column c carries the letter w_y.
    letter-row : ∀ t u c e r s r′ → ¬ c ≡ e →
      entry a k u (box c r) ≡ entry a k t (box e s) →
      (∀ b → ¬ b ≡ box c r → ¬ b ≡ box e s → entry a k u b ≡ entry a k t b) →
      ∀ w → ¬ v a k (tab u) w ≡ + 0 →
      lookup w (entry a k t (box c r′)) ≡ lookup w (entry a k t (box e s)) → Dec (r′ ≡ r) →
      lookup w (entry a k t (box c r)) ≡ lookup w (entry a k t (box e s))
    letter-row t u c e r s r′ c≢e up rest w nu onto (yes refl) = onto
    letter-row t u c e r s r′ c≢e up rest w nu onto (no n) = ⊥-elim (n (v-columns a k (tab u) w nu c r′ r same))
      where
      not-p : ¬ box {a} {k} c r′ ≡ box c r
      not-p e₁ = n (box-row-injective e₁)
      not-q : ¬ box {a} {k} c r′ ≡ box e s
      not-q e₂ = c≢e (box-col-injective e₂)
      same : lookup w (entry a k u (box c r′)) ≡ lookup w (entry a k u (box c r))
      same = trans (cong (lookup w) (rest (box c r′) not-p not-q)) (trans onto (sym (cong (lookup w) up)))

  common-letter : ∀ t u c e r s → ¬ c ≡ e →
    entry a k u (box c r) ≡ entry a k t (box e s) →
    (∀ b → ¬ b ≡ box c r → ¬ b ≡ box e s → entry a k u b ≡ entry a k t b) →
    ∀ w → ¬ v a k (tab t) w ≡ + 0 → ¬ v a k (tab u) w ≡ + 0 →
    lookup w (entry a k t (box c r)) ≡ lookup w (entry a k t (box e s))
  common-letter t u c e r s c≢e up rest w nt nu = letter-row t u c e r s (proj₁ onto) c≢e up rest w nu (proj₂ onto) (proj₁ onto ≟ r)
    where
    onto = injective-surjective (λ r′ → lookup w (entry a k t (box c r′))) (λ {i} {j} → v-columns a k (tab t) w nt c i j)
      (lookup w (entry a k t (box e s)))

  common : ∀ t u → Exchange a k t u → ∀ w → ¬ v a k (tab t) w ≡ + 0 → ¬ v a k (tab u) w ≡ + 0 → act (tab t) w ≡ act (tab u) w
  common t u (c , e , r , s , c≢e , up , uq , rest) w nt nu = tabulate-cong at
    where
    same : lookup w (entry a k t (box c r)) ≡ lookup w (entry a k t (box e s))
    same = common-letter t u c e r s c≢e up rest w nt nu
    at : ∀ b → lookup w (entry a k t b) ≡ lookup w (entry a k u b)
    at b = go (b ≟ box c r) (b ≟ box e s)
      where
      go : Dec (b ≡ box c r) → Dec (b ≡ box e s) → lookup w (entry a k t b) ≡ lookup w (entry a k u b)
      go (yes refl) _ = trans same (sym (cong (lookup w) up))
      go (no _) (yes refl) = trans (sym same) (sym (cong (lookup w) uq))
      go (no n₁) (no n₂) = sym (cong (lookup w) (rest b n₁ n₂))
