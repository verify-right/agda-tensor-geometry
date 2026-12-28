{-# OPTIONS --safe --without-K #-}

-- The product formula for the squared norms of the seminormal vectors of a partition shape.
--
-- For a standard tableau t let R(t) be the product of 1 − 1/D(a, b)² over the pairs of cells a, b with a above and to
-- the right of b and t(a) < t(b), where D(a, b) = (col a − col b) + (row b − row a) is the difference of the
-- contents (`inversionProduct`).  Let t_c be the column-filled tableau, whose entries 0, 1, 2, … go down the
-- columns from left to right.  Results:
--   * `inversionProduct-exchange`: if x is above and to the right of y = x + 1 in t_i, and t_j is t_i with x and y
--     exchanged, then R(t_i) = (1 − 1/D²) R(t_j), D the distance of the two cells;
--   * `inversionProduct-columnFilled`: R(t_c) = 1;
--   * `norm-product`: ‖v_i‖² = ‖v_c‖² R(t_i);
--   * `norm-columnFilled`: ‖v_c‖² = |C|, the order of the column group of t_c;
--   * `columnGroup-factorials`: |C| = ∏_c h_c!, where h_c are the column lengths of the shape;
--   * `norm-formula`: ‖v_i‖² = |C| R(t_i);
--   * `norm-closed`: ‖v_i‖² = ∏_c h_c! · R(t_i).
--
-- An exchange moves one pair of cells into the product and keeps the order of every other pair; the norm changes
-- by the same factor (`Arithmetic.SeminormalTabloidNorm.norm-raise`).  No standard tabloid lies below {t_c}, so v_c is
-- the polytabloid of t_c.
--
-- Example.  Shape (2,1): t_c = 1 3 / 2 has ‖v_c‖² = 2.  In 1 2 / 3 the entry 2 is above and to the right of 3, D = 2,
-- and ‖v‖² = 2 · 3/4 = 3/2.
--
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996), 581-605, revised version https://arxiv.org/abs/math/0503040, Prop. 6.1
-- (the matrices; the norms follow from them and from orthogonality);
-- G. James, A. Kerber, The Representation Theory of the Symmetric Group (1981), §3.2 (section title only checked).

module Arithmetic.SeminormalNormProduct where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base as Fin using (Fin; toℕ)
import Data.Fin.Permutation as FP
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (+_)
import Data.Integer.Properties as ℤP
import Data.Integer.Tactic.RingSolver as ZRing
open import Data.List.Base using (List; []; _∷_; length; map; product)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; suc; _∸_; _!) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_)

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Algebra.RationalAMGM using (ν; qprod)
open import Arithmetic.ColumnGroup using (ColumnGroup)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.PolytabloidContentTriangular using (tabloidOf)
open import Arithmetic.PolytabloidNorm using (polytabloid-norm)
open import Arithmetic.PolytabloidTriangular using (coef)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound)
open import Arithmetic.SeminormalBasis using (dimension; tableauAt; cellAt; basis; index; index-cell)
open import Arithmetic.SeminormalMatrix using (ExchangedAt; inverseDistance; inverseDistance-inverse)
open import Arithmetic.SeminormalProduct using
  (recip; ν-recip; weight; value; value-yes; value-no; qprod-cong; qprod-ones; qprod-change)
open import Arithmetic.SeminormalTabloidNorm using (norm; norm-raise)
open import Arithmetic.SeminormalVector using (seminormal-vector; rationalCombination)
open import Arithmetic.StandardExchangeInduction using
  (ColumnFilled; columnFilled-mono; columnFilled-unique; columnFilled-minimal; columnFilled-exists; exchange-induction; transpose-mono)
open import Arithmetic.StandardPolytabloidBasis using (polytabloid-coordinate)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.YoungSubgroupOrder using
  (columnGroup-order; multiplicity-permute; column-multiplicity; column-bound; productBelow-cong; columnFactorials)
open import Arithmetic.TabloidDominance using (_◁_; ◁-cong)
open import Arithmetic.TabloidDominanceGeneral using (module Swap)
open import Arithmetic.TabloidInnerProduct using (form-cong)

private
  module ∏ = Sum QP.*-1-commutativeMonoid

  value-cong : ∀ {A B : Set} (d : Dec A) (e : Dec B) → (A → B) → (B → A) → ∀ q → value d q ≡ value e q
  value-cong (yes a) e f g q = sym (value-yes e q (f a))
  value-cong (no ¬a) e f g q = sym (value-no e q (¬a ∘ g))

  value-one : ∀ {A : Set} (d : Dec A) → value d 1ℚ ≡ 1ℚ
  value-one (yes _) = refl
  value-one (no _)  = refl

  inverse-unique : ∀ z a b → z ℚ.* a ≡ 1ℚ → z ℚ.* b ≡ 1ℚ → a ≡ b
  inverse-unique z a b p q = begin
    a                  ≡⟨ QP.*-identityʳ a ⟨
    a ℚ.* 1ℚ           ≡⟨ cong (a ℚ.*_) q ⟨
    a ℚ.* (z ℚ.* b)    ≡⟨ QP.*-assoc a z b ⟨
    (a ℚ.* z) ℚ.* b    ≡⟨ cong (ℚ._* b) (trans (QP.*-comm a z) p) ⟩
    1ℚ ℚ.* b           ≡⟨ QP.*-identityˡ b ⟩
    b                  ∎
    where open ≡-Reasoning

  ∸-pos : ∀ {m n} → n ℕ.≤ m → + (m ∸ n) ≡ + m ℤ.- + n
  ∸-pos {m} {n} le = trans (sym (ℤP.⊖-≥ le)) (sym (ℤP.m-n≡m⊖n m n))

  rearrange : ∀ a b c d → (a ℤ.- b) ℤ.+ (c ℤ.- d) ≡ (a ℤ.- d) ℤ.+ ℤ.- (b ℤ.- c)
  rearrange = ZRing.solve-∀

module _ (cs : Shape) (P : Partition cs) where
  open Tableaux (cell cs)

  private
    n = size cs
    ℓ = colLen cs 0
    N = dimension cs P

    rowBound : ∀ i → proj₂ (cell cs i) <ℕ ℓ
    rowBound i = ℕP.<-≤-trans (cell-bound cs i) (colLen-mono cs P 0 (proj₁ (cell cs i)))

    at : Fin N → Fin n → Fin n
    at = cellAt cs P

  -- a is above and to the right of b
  UpperRight : Fin n → Fin n → Set
  UpperRight a b = row a <ℕ row b × col b <ℕ col a

  upperRight? : ∀ a b → Dec (UpperRight a b)
  upperRight? a b = (row a ℕP.<? row b) ×? (col b ℕP.<? col a)

  -- the difference of the contents
  cellDistance : Fin n → Fin n → ℕ
  cellDistance a b = (col a ∸ col b) ℕ.+ (row b ∸ row a)

  pairFactor : Fin n → Fin n → ℚ
  pairFactor a b = value (upperRight? a b) (weight (cellDistance a b))

  private
    factor : (Fin n → Fin n) → Fin n → Fin n → ℚ
    factor f z w = value (z FinP.<? w) (pairFactor (f z) (f w))

  -- R(t_i), as a product over the pairs of entries z < w
  inversionProduct : Fin N → ℚ
  inversionProduct i = qprod (λ z → qprod (λ w →
    value (z FinP.<? w) (pairFactor (cellAt cs P i z) (cellAt cs P i w))))

  inversionProduct-columnFilled : ∀ c → ColumnFilled cs P c → inversionProduct c ≡ 1ℚ
  inversionProduct-columnFilled c fc = qprod-ones (λ z → qprod-ones (λ w → one z w (z FinP.<? w)))
    where
    one : ∀ z w (d : Dec (z Fin.< w)) → value d (pairFactor (at c z) (at c w)) ≡ 1ℚ
    one z w (no _)   = refl
    one z w (yes lt) = value-no (upperRight? (at c z) (at c w)) _
      (λ (_ , left) → ℕP.<⇒≱ left (columnFilled-mono cs P c fc z w (ℕP.<⇒≤ lt)))

  module _ {x y : Fin n} (xy : toℕ y ≡ suc (toℕ x)) where
    private
      T : Fin n → Fin n
      T = PC.transpose x y

      TT : ∀ z → T (T z) ≡ z
      TT = Swap.T-invol {n} {n} x y

      Tx : T x ≡ y
      Tx = PC.transpose[i,j,i]≡j x y

      Ty : T y ≡ x
      Ty = PC.transpose[i,j,j]≡i x y

      x<y : x Fin.< y
      x<y = subst (toℕ x <ℕ_) (sym xy) (ℕP.n<1+n (toℕ x))

    inversionProduct-exchange : ∀ i j → ExchangedAt cs P xy i j → UpperRight (cellAt cs P i x) (cellAt cs P i y) →
      inversionProduct i ≡ weight (cellDistance (cellAt cs P i x) (cellAt cs P i y)) ℚ.* inversionProduct j
    inversionProduct-exchange i j ex upper = trans
      (qprod-change (λ z → qprod (F z)) (λ z → qprod (G z)) x W (qprod-change (F x) (G x) y W at-xy off-y) off-x)
      (cong (W ℚ.*_) (sym reindex))
      where
      W : ℚ
      W = weight (cellDistance (at i x) (at i y))

      F G : Fin n → Fin n → ℚ
      F = factor (at i)
      G z w = value (T z FinP.<? T w) (pairFactor (at i z) (at i w))

      reindex : inversionProduct j ≡ qprod (λ z → qprod (G z))
      reindex = trans (∏.sum-permute (λ z → qprod (factor (at j) z)) (FP.transpose x y))
        (qprod-cong (λ z → trans (∏.sum-permute (factor (at j) (T z)) (FP.transpose x y))
          (qprod-cong (λ w → cong₂ (λ a b → value (T z FinP.<? T w) (pairFactor a b))
            (trans (ex (T z)) (cong (at i) (TT z))) (trans (ex (T w)) (cong (at i) (TT w)))))))

      at-xy : F x y ≡ W ℚ.* G x y
      at-xy = trans (value-yes (x FinP.<? y) _ x<y)
        (trans (value-yes (upperRight? (at i x) (at i y)) W upper)
          (sym (trans (cong (W ℚ.*_) (value-no (T x FinP.<? T y) _ back)) (QP.*-identityʳ W))))
        where
        back : ¬ (T x Fin.< T y)
        back lt = ℕP.<-asym x<y (subst (λ p → toℕ p <ℕ toℕ x) Tx (subst (λ p → toℕ (T x) <ℕ toℕ p) Ty lt))

      -- the order of every other pair is kept
      keep : ∀ z w → ¬ (z ≡ x × w ≡ y) → ¬ (z ≡ y × w ≡ x) → F z w ≡ G z w
      keep z w a b = value-cong (z FinP.<? w) (T z FinP.<? T w)
        (λ lt → transpose-mono xy lt a) back (pairFactor (at i z) (at i w))
        where
        back : T z Fin.< T w → z Fin.< w
        back lt = subst (λ p → toℕ p <ℕ toℕ w) (TT z) (subst (λ p → toℕ (T (T z)) <ℕ toℕ p) (TT w)
          (transpose-mono xy lt (λ (p , q) → b (trans (sym (TT z)) (trans (cong T p) Tx)
                                              , trans (sym (TT w)) (trans (cong T q) Ty)))))

      -- the cell of y is not above that of x
      at-yx : F y x ≡ G y x
      at-yx = trans (cong (value (y FinP.<? x)) lower) (trans (value-one (y FinP.<? x))
        (sym (trans (cong (value (T y FinP.<? T x)) lower) (value-one (T y FinP.<? T x)))))
        where
        lower : pairFactor (at i y) (at i x) ≡ 1ℚ
        lower = value-no (upperRight? (at i y) (at i x)) _ (λ (r , _) → ℕP.<-asym r (proj₁ upper))

      off-y : ∀ w → ¬ w ≡ y → F x w ≡ G x w
      off-y w ne = keep x w (ne ∘ proj₂) (λ (p , _) → FinP.<⇒≢ x<y p)

      off-x : ∀ z → ¬ z ≡ x → qprod (F z) ≡ qprod (G z)
      off-x z ne = qprod-cong (λ w → row-of w (z FinP.≟ y) (w FinP.≟ x))
        where
        row-of : ∀ w → Dec (z ≡ y) → Dec (w ≡ x) → F z w ≡ G z w
        row-of w (yes refl) (yes refl) = at-yx
        row-of w (no z≢y)   _          = keep z w (ne ∘ proj₁) (z≢y ∘ proj₁)
        row-of w (yes _)    (no w≢x)   = keep z w (ne ∘ proj₁) (w≢x ∘ proj₂)

    private
      exchange-back : ∀ i j → ExchangedAt cs P xy i j → ExchangedAt cs P xy j i
      exchange-back i j ex z = sym (trans (ex (T z)) (cong (at i) (TT z)))

      at-x : ∀ i j → ExchangedAt cs P xy i j → at j x ≡ at i y
      at-x i j ex = trans (ex x) (cong (at i) Tx)

      at-y : ∀ i j → ExchangedAt cs P xy i j → at j y ≡ at i x
      at-y i j ex = trans (ex y) (cong (at i) Ty)

      weight-distance : ∀ i j → ExchangedAt cs P xy i j → UpperRight (at i x) (at i y) →
        weight (cellDistance (at i x) (at i y)) ≡
        1ℚ ℚ.+ ℚ.- (inverseDistance cs P xy j ℚ.* inverseDistance cs P xy j)
      weight-distance i j ex (higher , right) = cong (λ ρ → 1ℚ ℚ.+ ℚ.- (ρ ℚ.* ρ))
        (inverse-unique (ν D) (recip D) (inverseDistance cs P xy j) (reciprocal-of D positive)
          (trans (cong (λ z → ι z ℚ.* inverseDistance cs P xy j) distance) (inverseDistance-inverse cs P xy j)))
        where
        a b : Fin n
        a = at i x
        b = at i y
        D : ℕ
        D = cellDistance a b
        positive : 0 <ℕ D
        positive = ℕP.<-≤-trans (ℕP.m<n⇒0<n∸m right) (ℕP.m≤m+n (col a ∸ col b) (row b ∸ row a))
        reciprocal-of : ∀ D → 0 <ℕ D → ν D ℚ.* recip D ≡ 1ℚ
        reciprocal-of (suc m) _ = ν-recip m
        content : Fin n → ℤ.ℤ
        content k = + col k ℤ.- + row k
        distance : + D ≡ content (at j y) ℤ.+ ℤ.- content (at j x)
        distance = trans (ℤP.pos-+ (col a ∸ col b) (row b ∸ row a))
          (trans (cong₂ ℤ._+_ (∸-pos (ℕP.<⇒≤ right)) (∸-pos (ℕP.<⇒≤ higher)))
            (trans (rearrange (+ col a) (+ col b) (+ row b) (+ row a))
              (cong₂ (λ p q → content p ℤ.+ ℤ.- content q) (sym (at-y i j ex)) (sym (at-x i j ex)))))

    norm-lower : ∀ i j → ExchangedAt cs P xy i j → UpperRight (cellAt cs P i x) (cellAt cs P i y) →
      norm cs P i ≡ weight (cellDistance (cellAt cs P i x) (cellAt cs P i y)) ℚ.* norm cs P j
    norm-lower i j ex upper = trans
      (norm-raise cs P xy j i (exchange-back i j ex) (subst (λ k → row (at j y) <ℕ row k) (sym (at-x i j ex))
        (subst (λ k → row k <ℕ row (at i y)) (sym (at-y i j ex)) (proj₁ upper))))
      (cong (ℚ._* norm cs P j) (sym (weight-distance i j ex upper)))

  -- ‖v_i‖² = ‖v_c‖² R(t_i)
  norm-product : ∀ c → ColumnFilled cs P c → ∀ i → norm cs P i ≡ norm cs P c ℚ.* inversionProduct i
  norm-product c fc = exchange-induction cs P (λ i → norm cs P i ≡ norm cs P c ℚ.* inversionProduct i) base step
    where
    base : ∀ i → ColumnFilled cs P i → norm cs P i ≡ norm cs P c ℚ.* inversionProduct i
    base i fi = trans (cong (norm cs P) (columnFilled-unique cs P i c fi fc))
      (sym (trans (cong (norm cs P c ℚ.*_) (inversionProduct-columnFilled i fi)) (QP.*-identityʳ (norm cs P c))))

    exchange : ∀ w a b → w ℚ.* (a ℚ.* b) ≡ a ℚ.* (w ℚ.* b)
    exchange w a b = trans (sym (QP.*-assoc w a b)) (trans (cong (ℚ._* b) (QP.*-comm w a)) (QP.*-assoc a w b))

    step : ∀ i j {x y} (xy : toℕ y ≡ suc (toℕ x)) → ExchangedAt cs P xy i j → row (at i x) <ℕ row (at i y) →
      col (at i y) <ℕ col (at i x) → norm cs P j ≡ norm cs P c ℚ.* inversionProduct j →
      norm cs P i ≡ norm cs P c ℚ.* inversionProduct i
    step i j {x} {y} xy ex higher right h = begin
      norm cs P i                                   ≡⟨ norm-lower xy i j ex (higher , right) ⟩
      W ℚ.* norm cs P j                             ≡⟨ cong (W ℚ.*_) h ⟩
      W ℚ.* (norm cs P c ℚ.* inversionProduct j)    ≡⟨ exchange W (norm cs P c) (inversionProduct j) ⟩
      norm cs P c ℚ.* (W ℚ.* inversionProduct j)    ≡⟨ cong (norm cs P c ℚ.*_) (inversionProduct-exchange xy i j ex (higher , right)) ⟨
      norm cs P c ℚ.* inversionProduct i            ∎
      where
      open ≡-Reasoning
      W : ℚ
      W = weight (cellDistance (at i x) (at i y))

  ----------------------------------------------------------------------
  -- The column-filled tableau

  -- the position (row, column) of an entry of t_i
  positionAt : Fin N → Fin n → Fin (colLen cs 0) × ℕ
  positionAt i = TPB.pos (cell cs) rowBound (cell-inj cs) (proj₁ (proj₁ (tableauAt cs P i)))

  private
    -- without standard tabloids below, there are no lower terms
    no-lower : ∀ c → ColumnFilled cs P c → (l : List (ℚ × CT)) →
      All (λ p → Standard (proj₁ (proj₂ p))) l →
      All (λ p → tabloidOf cs P (proj₂ p) ◁ tabloidOf cs P (proj₁ (tableauAt cs P c))) l →
      ∀ r → rationalCombination cs P l r ≡ 0ℚ
    no-lower c fc []            _        _       r = refl
    no-lower c fc ((q , t) ∷ l) (st ∷ _) (b ∷ _) r = ⊥-elim (columnFilled-minimal cs P c fc (index cs P (t , st))
      (◁-cong (λ z → FinP.toℕ-injective (trans (FinP.toℕ-fromℕ< _)
        (trans (sym (cong row (index-cell cs P (t , st) z))) (sym (FinP.toℕ-fromℕ< _))))) (λ _ → refl) b))

  basis-columnFilled : ∀ c → ColumnFilled cs P c → ∀ r → basis cs P c r ≡ ι (coef (positionAt c) r)
  basis-columnFilled c fc r = trans
    (cong₂ ℚ._+_ (cong ι (polytabloid-coordinate (positionAt c) r))
      (no-lower c fc (proj₁ terms) (proj₁ (proj₁ (proj₂ terms))) (proj₂ (proj₁ (proj₂ terms))) r))
    (QP.+-identityʳ (ι (coef (positionAt c) r)))
    where
    terms = seminormal-vector cs P (proj₁ (tableauAt cs P c)) (proj₂ (tableauAt cs P c))

  norm-columnFilled : ∀ c → ColumnFilled cs P c → norm cs P c ≡ ν (length (ColumnGroup ℕP._≟_ (positionAt c)))
  norm-columnFilled c fc = trans (form-cong (basis-columnFilled c fc) (basis-columnFilled c fc))
    (polytabloid-norm (positionAt c) (TPB.pos-inj (cell cs) rowBound (cell-inj cs) (proj₁ (proj₁ (tableauAt cs P c)))))

  norm-formula : ∀ c → ColumnFilled cs P c → ∀ i →
    norm cs P i ≡ ν (length (ColumnGroup ℕP._≟_ (positionAt c))) ℚ.* inversionProduct i
  norm-formula c fc i = trans (norm-product c fc i) (cong (ℚ._* inversionProduct i) (norm-columnFilled c fc))

  -- |C| = ∏_c h_c!, for the positions of the entries in any t_i
  columnGroup-factorials : ∀ i → length (ColumnGroup ℕP._≟_ (positionAt i)) ≡ product (map _! cs)
  columnGroup-factorials i = trans
    (columnGroup-order (positionAt i) (length cs) (λ x → column-bound cs (at i x)))
    (trans (productBelow-cong (length cs) (λ c → cong _! (trans
        (multiplicity-permute (λ k → proj₁ (cell cs k)) cells c) (column-multiplicity cs c))))
      (columnFactorials cs))
    where
    t : Tableau
    t = proj₁ (proj₁ (tableauAt cs P i))
    cells : FP.Permutation n n
    cells = FP.permutation (at i) (entry t)
      (λ a → TPB.at-unique (cell cs) rowBound (cell-inj cs) t a (entry t a) refl)
      (TPB.at-entry (cell cs) rowBound (cell-inj cs) t)

  -- ‖v_i‖² = ∏_c h_c! · R(t_i)
  norm-closed : ∀ i → norm cs P i ≡ ν (product (map _! cs)) ℚ.* inversionProduct i
  norm-closed i = from (columnFilled-exists cs P i)
    where
    from : (∃ λ c → ColumnFilled cs P c) → norm cs P i ≡ ν (product (map _! cs)) ℚ.* inversionProduct i
    from (c , fc) = trans (norm-formula c fc i) (cong (λ k → ν k ℚ.* inversionProduct i) (columnGroup-factorials c))
