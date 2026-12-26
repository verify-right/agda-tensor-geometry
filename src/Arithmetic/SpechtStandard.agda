{-# OPTIONS --safe --without-K #-}
-- Standard tableaux of rectangular shape, and the word ρ_t determines a standard tableau t.
--
-- A tableau of shape a × k is a bijection t from boxes to entries (`Arithmetic.SpechtVector`). It is
-- standard when the entries increase down every column and along every row. `StdTab` packages the
-- bijection with both increase conditions, so a nonstandard tableau is not a value of the type.
--
-- Theorem (`rho-injective`). If t, t′ are standard and ρ_t = ρ_{t′}, then t and t′ have the same entry
-- in every box.
-- Proof. ρ_t(e) is the row of the box holding e, so ρ_t = ρ_{t′} says that every entry lies in the same
-- row of both tableaux. Fix a row r and induct on the column c: assume the boxes (c₀, r), c₀ < c, agree.
-- Suppose e = t(c, r) < e′ = t′(c, r). Then e lies in row r of t′, in a column c″. Rows increase in t′,
-- so c″ < c is forced (c″ = c gives e = e′; c″ > c gives e > e′). By induction t(c″, r) = t′(c″, r) = e =
-- t(c, r), so c″ = c, a contradiction. The case e′ < e is symmetric.
-- This is the standard fact that a standard tableau is recovered from its Yamanouchi (lattice) word; see
-- Fulton, Young Tableaux, §7.2, or James, LNM 682, Lemma 8.2 and Theorem 8.4.
-- Source: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.SpechtStandard where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; toℕ; _<_)
open import Data.Fin.Properties using (<-cmp; <-irrefl; <-asym; toℕ-↑ˡ; toℕ-↑ʳ; ↑ʳ-injective; toℕ<n; toℕ-injective)
open import Data.Fin.Induction using (<-wellFounded)
open import Data.Vec.Base using (lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Induction.WellFounded using (Acc; acc)

open import Tensor.WordBasis using (Word; Perm)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector

RowIncreasing : ∀ a k → Perm (size (rect a k)) → Set
RowIncreasing a k t = ∀ (r : Fin a) (c c′ : Fin k) → c < c′ → Perm.π t (box c r) < Perm.π t (box c′ r)

record StdTab (a k : ℕ) : Set where
  field
    tab     : Perm (size (rect a k))
    col-inc : ColumnIncreasing a k tab
    row-inc : RowIncreasing a k tab

open StdTab public

-- Two tableaux with the same entry in every box.
_≈π_ : ∀ {a k} → StdTab a k → StdTab a k → Set
s ≈π t = ∀ b → Perm.π (tab s) b ≡ Perm.π (tab t) b

------------------------------------------------------------------------
-- Boxes of one row lie in different columns

private
  small : ∀ {a k} (r : Fin a) → toℕ (box {a} {suc k} zero r) ℕ.< a
  small {a} {k} r = NP.≤-trans (NP.≤-reflexive (cong suc (toℕ-↑ˡ r (size (rect a k))))) (toℕ<n r)

  large : ∀ {a k} (c : Fin k) (r : Fin a) → a ℕ.≤ toℕ (box {a} {suc k} (suc c) r)
  large {a} c r = NP.≤-trans (NP.m≤m+n a (toℕ (box c r))) (NP.≤-reflexive (sym (toℕ-↑ʳ a (box c r))))

box-col-injective : ∀ {a k} {c c′ : Fin k} {r r′ : Fin a} → box c r ≡ box c′ r′ → c ≡ c′
box-col-injective {a} {suc k} {zero} {zero} _ = refl
box-col-injective {a} {suc k} {zero} {suc c′} {r} {r′} e =
  ⊥-elim (NP.<⇒≱ (small {a} {k} r) (subst (a ℕ.≤_) (sym (cong toℕ e)) (large {a} {k} c′ r′)))
box-col-injective {a} {suc k} {suc c} {zero} {r} {r′} e =
  ⊥-elim (NP.<⇒≱ (small {a} {k} r′) (subst (a ℕ.≤_) (cong toℕ e) (large {a} {k} c r)))
box-col-injective {a} {suc k} {suc c} {suc c′} e = cong suc (box-col-injective (↑ʳ-injective a _ _ e))

------------------------------------------------------------------------
-- ρ determines a standard tableau

private
  ρ-at : ∀ {a k} (u : StdTab a k) (c : Fin k) (r : Fin a) → lookup (rho a k (tab u)) (Perm.π (tab u) (box c r)) ≡ r
  ρ-at {a} {k} u c r = trans (lookup∘tabulate (λ i → lookup (rowword a k) (Perm.π⁻¹ (tab u) i)) _)
    (trans (cong (lookup (rowword a k)) (Perm.π⁻¹π (tab u) (box c r))) (lookup-rowword c r))

  -- With equal words, every entry of row r of u lies in row r of v.
  same-row : ∀ {a k} (u v : StdTab a k) → rho a k (tab u) ≡ rho a k (tab v) → ∀ (c : Fin k) (r : Fin a) →
    Σ (Fin k) (λ c″ → Perm.π (tab v) (box c″ r) ≡ Perm.π (tab u) (box c r))
  same-row {a} {k} u v same c r with box-surjective {a} k (Perm.π⁻¹ (tab v) (Perm.π (tab u) (box c r)))
  ... | c″ , r″ , eq = c″ , trans (cong (Perm.π (tab v)) (cong (box c″) r≡r″)) (trans (cong (Perm.π (tab v)) eq) (Perm.ππ⁻¹ (tab v) _))
    where
    e = Perm.π (tab u) (box c r)
    r≡r″ : r ≡ r″
    r≡r″ = trans (sym (ρ-at u c r))
      (trans (cong (λ w → lookup w e) same)
      (trans (lookup∘tabulate (λ i → lookup (rowword a k) (Perm.π⁻¹ (tab v) i)) e)
      (trans (cong (lookup (rowword a k)) (sym eq)) (lookup-rowword c″ r″))))

  π-injective : ∀ {a k} (u : StdTab a k) {b b′} → Perm.π (tab u) b ≡ Perm.π (tab u) b′ → b ≡ b′
  π-injective u e = trans (sym (Perm.π⁻¹π (tab u) _)) (trans (cong (Perm.π⁻¹ (tab u)) e) (Perm.π⁻¹π (tab u) _))

  -- If the earlier columns agree in row r, then u(c, r) < v(c, r) is impossible.
  no-less : ∀ {a k} (u v : StdTab a k) → rho a k (tab u) ≡ rho a k (tab v) → ∀ (c : Fin k) (r : Fin a) →
    (∀ c₀ → c₀ < c → Perm.π (tab u) (box c₀ r) ≡ Perm.π (tab v) (box c₀ r)) →
    ¬ Perm.π (tab u) (box c r) < Perm.π (tab v) (box c r)
  no-less u v uv c r ih lt with same-row u v uv c r
  ... | c″ , eq with <-cmp c″ c
  ...   | tri≈ _ ceq _ = <-irrefl (sym (trans (cong (λ x → Perm.π (tab v) (box x r)) (sym ceq)) eq)) lt
  ...   | tri> _ _ c<c″ = <-asym lt (subst (Perm.π (tab v) (box c r) <_) eq (row-inc v r c c″ c<c″))
  ...   | tri< c″<c _ _ = <-irrefl (box-col-injective (π-injective u (trans (ih c″ c″<c) eq))) c″<c
    where open import Relation.Binary.PropositionalEquality using (subst)

-- Standard tableaux with the same word have the same entry in every box.
rho-injective : ∀ {a k} (s t : StdTab a k) → rho a k (tab s) ≡ rho a k (tab t) → s ≈π t
rho-injective {a} {k} s t same b with box-surjective {a} k b
... | c₀ , r , refl = <-rec′ (<-wellFounded c₀) r
  where
  open import Relation.Binary.PropositionalEquality using (subst)
  go : ∀ c → (∀ c₀ → c₀ < c → ∀ r → Perm.π (tab s) (box c₀ r) ≡ Perm.π (tab t) (box c₀ r)) → ∀ r →
    Perm.π (tab s) (box c r) ≡ Perm.π (tab t) (box c r)
  go c ih r with <-cmp (Perm.π (tab s) (box c r)) (Perm.π (tab t) (box c r))
  ... | tri< lt _ _ = ⊥-elim (no-less s t same c r (λ c₀ lt₀ → ih c₀ lt₀ r) lt)
  ... | tri≈ _ e _ = e
  ... | tri> _ _ gt = ⊥-elim (no-less t s (sym same) c r (λ c₀ lt₀ → sym (ih c₀ lt₀ r)) gt)
  <-rec′ : ∀ {c} → Acc _<_ c → ∀ r → Perm.π (tab s) (box c r) ≡ Perm.π (tab t) (box c r)
  <-rec′ (acc rs) = go _ (λ c₀ lt₀ → <-rec′ (rs lt₀))
