{-# OPTIONS --safe --without-K #-}

-- Tableau layer for the Garnir vanishing theorem (Arithmetic.GarnirAssemblySetoid).
--
-- A filling of a shape with n cells is given by `pos : Fin n → Fin ℓ × Col`, the position
-- (row, column) of each entry; `pos` is injective, and its image is the shape.
-- A signed permutation k acts on entries as `actS` does, (k·f) x = f (k⁻¹ x), so the row of
-- entry x in the tableau k·t is `rowIn k x = row (pos (k⁻¹ x))`.  The function
-- `rowIn k : Fin n → Fin ℓ` is the tabloid {k t}.
--
--   * InColumnGroup k : k maps every entry to an entry of the same column.
--   * rowIn-inj-column : on entries of one column, rowIn k is injective.
--   * mixed-row-column : if A lies in one column, B in one column, and |A| + |B| > ℓ, every
--     k in the column group has an A-entry and a B-entry in a common row of k t
--     (Arithmetic.GarnirPigeonhole.garnir-pigeonhole).
--   * swap-tabloid : the transposition of two entries in a common row of k t fixes {k t};
--     swap-fixes-tabloid : hence it fixes any v₀ that depends only on rows.
-- References: James, LNM 682, §3 and §7 (Garnir relations); Fulton, Young Tableaux, §7.4.

module Arithmetic.GarnirTableau where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (ℕ; _+_; _<_)
open import Data.Product.Base using (∃; ∃₂; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)
import Data.Fin.Permutation as FP
import Data.Fin.Permutation.Components as PC

open import Arithmetic.SignedPermutationAction using (SPerm; transposition)
open import Arithmetic.GarnirPigeonhole using (garnir-pigeonhole)

open SPerm

module _ {n ℓ : ℕ} {Col : Set} (pos : Fin n → Fin ℓ × Col) where

  -- k⁻¹ x, the entry that k moves to x
  src : SPerm (Fin n) → Fin n → Fin n
  src k x = Inverse.from (π k) x

  rowOf : Fin n → Fin ℓ
  rowOf x = proj₁ (pos x)

  colOf : Fin n → Col
  colOf x = proj₂ (pos x)

  -- the row of entry x in the tableau k·t
  rowIn : SPerm (Fin n) → Fin n → Fin ℓ
  rowIn k x = rowOf (src k x)

  -- k preserves columns
  InColumnGroup : SPerm (Fin n) → Set
  InColumnGroup k = ∀ x → colOf (src k x) ≡ colOf x

  -- Inverse.from is injective
  src-inj : ∀ k {x y} → src k x ≡ src k y → x ≡ y
  src-inj k {x} {y} e = trans (sym (FP.inverseʳ (π k) {x})) (trans (cong (λ z → Inverse.to (π k) z) e) (FP.inverseʳ (π k) {y}))

  module _ (pos-inj : ∀ {x y} → pos x ≡ pos y → x ≡ y) where

    -- entries of one column have distinct rows in k t
    rowIn-inj-column : ∀ {a} (ι : Fin a → Fin n) c₀ → (∀ i {j} → ι i ≡ ι j → i ≡ j) →
      (∀ i → colOf (ι i) ≡ c₀) → ∀ k → InColumnGroup k →
      ∀ {i j} → rowIn k (ι i) ≡ rowIn k (ι j) → i ≡ j
    rowIn-inj-column {a} ι c₀ ι-inj col k kc {i} {j} eq =
      ι-inj i (src-inj k (pos-inj (cong₂ _,_ eq
        (trans (kc (ι i)) (trans (col i) (sym (trans (kc (ι j)) (col j))))))))

    -- Garnir sets A ⊆ column cA, B ⊆ column cB, |A| + |B| > ℓ: every column-preserving k
    -- has an A-entry and a B-entry in one row of k t
    mixed-row-column : ∀ {a b} (ιA : Fin a → Fin n) (ιB : Fin b → Fin n) cA cB →
      (∀ i {j} → ιA i ≡ ιA j → i ≡ j) → (∀ i {j} → ιB i ≡ ιB j → i ≡ j) →
      (∀ i → colOf (ιA i) ≡ cA) → (∀ i → colOf (ιB i) ≡ cB) → ℓ < a + b →
      ∀ k → InColumnGroup k → ∃₂ λ (i : Fin a) (j : Fin b) → rowIn k (ιA i) ≡ rowIn k (ιB j)
    mixed-row-column ιA ιB cA cB injA injB colA colB lt k kc =
      garnir-pigeonhole (λ i → rowIn k (ιA i)) (λ j → rowIn k (ιB j))
        (rowIn-inj-column ιA cA injA colA k kc) (rowIn-inj-column ιB cB injB colB k kc) lt

    -- the same for every member of a list of column-preserving permutations
    mixed-row-All : ∀ {a b} (ιA : Fin a → Fin n) (ιB : Fin b → Fin n) cA cB →
      (∀ i {j} → ιA i ≡ ιA j → i ≡ j) → (∀ i {j} → ιB i ≡ ιB j → i ≡ j) →
      (∀ i → colOf (ιA i) ≡ cA) → (∀ i → colOf (ιB i) ≡ cB) → ℓ < a + b →
      ∀ C → All InColumnGroup C →
      All (λ k → ∃ λ i → ∃ λ j → rowIn k (ιA i) ≡ rowIn k (ιB j)) C
    mixed-row-All ιA ιB cA cB injA injB colA colB lt C =
      All.map (λ {k} kc → let i , j , e = mixed-row-column ιA ιB cA cB injA injB colA colB lt k kc
                          in i , j , e)

------------------------------------------------------------------------
-- The transposition (u w) on entries

module _ {n} (u w : Fin n) (ne : u ≢ w) where
  private τ = transposition u w ne

  src-τ-u : Inverse.from (π τ) u ≡ w
  src-τ-u with u ≟ w
  ... | yes p = ⊥-elim (ne p)
  ... | no _ with u ≟ u
  ...   | yes _ = refl
  ...   | no q = ⊥-elim (q refl)

  src-τ-w : Inverse.from (π τ) w ≡ u
  src-τ-w with w ≟ w
  ... | yes _ = refl
  ... | no q = ⊥-elim (q refl)

  src-τ-other : ∀ x → x ≢ u → x ≢ w → Inverse.from (π τ) x ≡ x
  src-τ-other x xu xw with x ≟ w
  ... | yes p = ⊥-elim (xw p)
  ... | no _ with x ≟ u
  ...   | yes p = ⊥-elim (xu p)
  ...   | no _ = refl

  -- the transposition of two entries in a common row of k t fixes the tabloid {k t}
  module _ {ℓ} {Col : Set} (pos : Fin n → Fin ℓ × Col) (k : SPerm (Fin n))
           (same : rowIn pos k u ≡ rowIn pos k w) where

    private
      go : ∀ x → Dec (x ≡ u) → Dec (x ≡ w) →
           rowIn pos k (Inverse.from (π τ) x) ≡ rowIn pos k x
      go x (yes p) _ = trans (cong (λ y → rowIn pos k (Inverse.from (π τ) y)) p)
                         (trans (cong (rowIn pos k) src-τ-u) (trans (sym same) (cong (rowIn pos k) (sym p))))
      go x (no _) (yes p) = trans (cong (λ y → rowIn pos k (Inverse.from (π τ) y)) p)
                         (trans (cong (rowIn pos k) src-τ-w) (trans same (cong (rowIn pos k) (sym p))))
      go x (no xu) (no xw) = cong (rowIn pos k) (src-τ-other x xu xw)

    swap-tabloid : ∀ x → rowIn pos k (Inverse.from (π τ) x) ≡ rowIn pos k x
    swap-tabloid x = go x (x ≟ u) (x ≟ w)

    -- consequently (u w) fixes every row-dependent vector: the `swap-fixes` field of
    -- GarnirDataₛ is, pointwise, v₀ (k⁻¹ (τ⁻¹ x)) = v₀ (k⁻¹ x)
    swap-fixes-tabloid : ∀ {M : Set} (_≈_ : M → M → Set) (v₀ : Fin n → M) →
      (∀ y z → rowOf pos y ≡ rowOf pos z → v₀ y ≈ v₀ z) →
      ∀ x → v₀ (src pos k (Inverse.from (π τ) x)) ≈ v₀ (src pos k x)
    swap-fixes-tabloid _≈_ v₀ row-dep x = row-dep _ _ (swap-tabloid x)
