{-# OPTIONS --safe --without-K #-}

-- Two models of the standard tableaux of a rectangle, and the equality of their products of 1 − 1/D².
--
-- Shape with a rows and k columns.  A tableau of `Arithmetic.SpechtStandard` (`StdTab a k`) is a bijection from boxes to
-- entries, with the boxes numbered down each column.  A tableau of `Arithmetic.ColumnReadOrder` is a word of
-- entries, with the cells of each column numbered from the bottom.  `position` and `boxOf` are the inverse bijections between
-- boxes and cells that keep the column and the row.  The two models define the number of cells by separate
-- recursions; `toBox` and `toCell` cast between the two index types and keep the value of an entry.
--
-- `Matches f t` says that the cell f(z) of every entry z is the box of z in t.  Results:
--   * `toStd`, `toStd-matches`: a standard word tableau has a matching `StdTab`;
--   * `fromStd`, `fromStd-standard`, `fromStd-matches`: a `StdTab` has a matching standard word tableau;
--   * `matches-unique`, `matches-cells`: each side of a match determines the other;
--   * `cellProduct≡R`: if f matches t, the products of 1 − 1/D² over the pairs of entries z < w with z above and to
--     the right of w are equal; the second one is R(t) of `Arithmetic.SeminormalProduct`.
--
-- Reference: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682 (1978), §3 and Definitions 8.1
-- (standard tableaux).

module Arithmetic.RectangularTableauComparison where

open import Data.Fin.Base using (Fin; toℕ; fromℕ<; cast)
import Data.Fin.Permutation as FP
import Data.Fin.Properties as FinP
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; z≤n; s≤s) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; map₁)
open import Data.Rational.Base using (ℚ)
import Data.Rational.Properties as QP
open import Data.Vec.Base using (lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_)

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Algebra.RationalAMGM using (qprod)
import Arithmetic.ColumnReadOrder as Read
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.RowDescent using (Partition; cell-bound; cellAt; cell-cellAt)
open import Arithmetic.SeminormalProduct
  using (R; col; row; box-col-row; col-box; row-box; counted?; Counted; distance; weight; value; value-yes; value-no; qprod-cong)
open import Arithmetic.SpechtStandard using (StdTab; tab; col-inc; row-inc; _≈π_)
open import Arithmetic.SpechtVector using (rect; box)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as Bridge
import Tensor.SpechtColumns as Columns
open import Tensor.WordBasis using (Perm)

private
  module ∏ = Sum QP.*-1-commutativeMonoid

  -- the two conditions may be tested one after the other
  value-nested : ∀ {A B C : Set} (d : Dec A) (e : Dec B) (c : Dec C) (q : ℚ) →
    (A → B → C) → (C → A × B) → value d (value e q) ≡ value c q
  value-nested (yes a) (yes b) c q f g = sym (value-yes c q (f a b))
  value-nested (yes a) (no ¬b) c q f g = sym (value-no c q (λ h → ¬b (proj₂ (g h))))
  value-nested (no ¬a) e       c q f g = sym (value-no c q (λ h → ¬a (proj₁ (g h))))

  qprod-cast : ∀ {m n} (e : m ≡ n) (f : Fin n → ℚ) → qprod f ≡ qprod (λ i → f (cast e i))
  qprod-cast refl f = qprod-cong (λ i → cong f (sym (FinP.cast-is-id refl i)))

------------------------------------------------------------------------
-- The shape

-- both definitions of the number of cells agree
size-agree : ∀ cs → Read.size cs ≡ Columns.size cs
size-agree []       = refl
size-agree (h ∷ cs) = cong (h ℕ.+_) (size-agree cs)

-- (c, r) is a cell of the rectangle exactly when c < k and r < a
inside : ∀ a k {c r} → r <ℕ colLen (rect a k) c → c <ℕ k × r <ℕ a
inside a zero    ()
inside a (suc k) {zero}  lt = s≤s z≤n , lt
inside a (suc k) {suc c} lt = map₁ s≤s (inside a k {c} lt)

cell-inside : ∀ a k {c r} → c <ℕ k → r <ℕ a → r <ℕ colLen (rect a k) c
cell-inside a (suc k) {zero}  _        lt = lt
cell-inside a (suc k) {suc c} (s≤s le) lt = cell-inside a k {c} le lt

rect-partition : ∀ a k → Partition (rect a k)
rect-partition a zero          c       = z≤n
rect-partition a (suc zero)    zero    = z≤n
rect-partition a (suc (suc k)) zero    = ℕP.≤-refl
rect-partition a (suc k)       (suc c) = rect-partition a k c

------------------------------------------------------------------------
-- The product over cells, for any shape

module _ (cs : Read.Shape) where
  private
    module C = Read.Tableaux (Read.cell cs)
    n = Read.size cs

  cellFactor : Fin n → Fin n → ℚ
  cellFactor p q = value ((C.row p ℕP.<? C.row q) ×? (C.col q ℕP.<? C.col p))
    (weight ((C.col p ∸ C.col q) ℕ.+ (C.row q ∸ C.row p)))

  -- f z is the cell of the entry z
  cellProduct : (Fin n → Fin n) → ℚ
  cellProduct f = qprod (λ z → qprod (λ w → value (z FinP.<? w) (cellFactor (f z) (f w))))

------------------------------------------------------------------------
-- Boxes and cells of a rectangle

module _ {a k : ℕ} where
  private
    cs = rect a k
    n = Read.size cs
    d = Columns.size cs
    module C = Read.Tableaux (Read.cell cs)

    column : Fin d → Fin k
    column = col {a} {k}

    line : Fin d → Fin a
    line = row {a} {k}

    within : ∀ p → C.col p <ℕ k × C.row p <ℕ a
    within p = inside a k (cell-bound cs p)

  toBox : Fin n → Fin d
  toBox = cast (size-agree cs)

  toCell : Fin d → Fin n
  toCell = cast (sym (size-agree cs))

  toBox-toCell : ∀ z → toBox (toCell z) ≡ z
  toBox-toCell = FinP.cast-involutive (size-agree cs) (sym (size-agree cs))

  toCell-toBox : ∀ z → toCell (toBox z) ≡ z
  toCell-toBox = FinP.cast-involutive (sym (size-agree cs)) (size-agree cs)

  private
    toBox-< : ∀ {y z} → toℕ y <ℕ toℕ z → toℕ (toBox y) <ℕ toℕ (toBox z)
    toBox-< {y} {z} = subst₂ _<ℕ_ (sym (FinP.toℕ-cast (size-agree cs) y)) (sym (FinP.toℕ-cast (size-agree cs) z))

    toBox-<⁻¹ : ∀ {y z} → toℕ (toBox y) <ℕ toℕ (toBox z) → toℕ y <ℕ toℕ z
    toBox-<⁻¹ {y} {z} = subst₂ _<ℕ_ (FinP.toℕ-cast (size-agree cs) y) (FinP.toℕ-cast (size-agree cs) z)

    toCell-< : ∀ {y z} → toℕ y <ℕ toℕ z → toℕ (toCell y) <ℕ toℕ (toCell z)
    toCell-< {y} {z} = subst₂ _<ℕ_ (sym (FinP.toℕ-cast (sym (size-agree cs)) y)) (sym (FinP.toℕ-cast (sym (size-agree cs)) z))

  position : Fin d → Fin n
  position b = cellAt cs (toℕ (column b)) (toℕ (line b)) (cell-inside a k (FinP.toℕ<n (column b)) (FinP.toℕ<n (line b)))

  boxOf : Fin n → Fin d
  boxOf p = box {a} {k} (fromℕ< (proj₁ (within p))) (fromℕ< (proj₂ (within p)))

  position-cell : ∀ b → Read.cell cs (position b) ≡ (toℕ (column b) , toℕ (line b))
  position-cell b = cell-cellAt cs (toℕ (column b)) (toℕ (line b)) (cell-inside a k (FinP.toℕ<n (column b)) (FinP.toℕ<n (line b)))

  boxOf-col : ∀ p → toℕ (column (boxOf p)) ≡ C.col p
  boxOf-col p = trans (cong toℕ (col-box {a} {k} (fromℕ< (proj₁ (within p))) (fromℕ< (proj₂ (within p))))) (FinP.toℕ-fromℕ< (proj₁ (within p)))

  boxOf-row : ∀ p → toℕ (line (boxOf p)) ≡ C.row p
  boxOf-row p = trans (cong toℕ (row-box {a} {k} (fromℕ< (proj₁ (within p))) (fromℕ< (proj₂ (within p))))) (FinP.toℕ-fromℕ< (proj₂ (within p)))

  position-boxOf : ∀ p → position (boxOf p) ≡ p
  position-boxOf p = cell-inj cs (trans (position-cell (boxOf p)) (cong₂ _,_ (boxOf-col p) (boxOf-row p)))

  boxOf-position : ∀ b → boxOf (position b) ≡ b
  boxOf-position b = trans (sym (box-col-row {a} {k} (boxOf (position b))))
    (trans (cong₂ (box {a} {k})
        (FinP.toℕ-injective (trans (boxOf-col (position b)) (cong proj₁ (position-cell b))))
        (FinP.toℕ-injective (trans (boxOf-row (position b)) (cong proj₂ (position-cell b)))))
      (box-col-row {a} {k} b))

  private
    position-col : ∀ c r → C.col (position (box {a} {k} c r)) ≡ toℕ c
    position-col c r = trans (cong proj₁ (position-cell (box {a} {k} c r))) (cong toℕ (col-box {a} {k} c r))

    position-row : ∀ c r → C.row (position (box {a} {k} c r)) ≡ toℕ r
    position-row c r = trans (cong proj₂ (position-cell (box {a} {k} c r))) (cong toℕ (row-box {a} {k} c r))

  ----------------------------------------------------------------------
  -- Matching tableaux

  Matches : (Fin n → Fin n) → StdTab a k → Set
  Matches f t = ∀ z → boxOf (f z) ≡ Perm.π⁻¹ (tab t) (toBox z)

  matches-unique : ∀ {f} s t → Matches f s → Matches f t → s ≈π t
  matches-unique {f} s t ms mt b = trans (sym (Perm.ππ⁻¹ (tab t) e)) (cong (Perm.π (tab t)) back)
    where
    e : Fin d
    e = Perm.π (tab s) b
    z : Fin n
    z = toCell e
    back : Perm.π⁻¹ (tab t) e ≡ b
    back = trans (cong (Perm.π⁻¹ (tab t)) (sym (toBox-toCell e)))
      (trans (sym (mt z)) (trans (ms z) (trans (cong (Perm.π⁻¹ (tab s)) (toBox-toCell e)) (Perm.π⁻¹π (tab s) b))))

  matches-cells : ∀ {f g} t → Matches f t → Matches g t → ∀ z → f z ≡ g z
  matches-cells {f} {g} t mf mg z =
    trans (sym (position-boxOf (f z))) (trans (cong position (trans (mf z) (sym (mg z)))) (position-boxOf (g z)))

  private
    at : C.Tableau → Fin n → Fin n
    at = Bridge.at {n} {a} (Read.cell cs) (λ p → proj₂ (within p)) (cell-inj cs)

    at-entry : ∀ t x → C.entry t (at t x) ≡ x
    at-entry = Bridge.at-entry {n} {a} (Read.cell cs) (λ p → proj₂ (within p)) (cell-inj cs)

    at-unique : ∀ t i x → C.entry t i ≡ x → at t x ≡ i
    at-unique = Bridge.at-unique {n} {a} (Read.cell cs) (λ p → proj₂ (within p)) (cell-inj cs)

  toStd : (t : C.Tableau) → C.Standard t → StdTab a k
  toStd t (down , along) = record
    { tab = record
      { π    = λ b → toBox (C.entry t (position b))
      ; π⁻¹  = λ z → boxOf (at t (toCell z))
      ; π⁻¹π = λ b → trans (cong boxOf (at-unique t (position b) _ (sym (toCell-toBox (C.entry t (position b)))))) (boxOf-position b)
      ; ππ⁻¹ = λ z → trans (cong (λ p → toBox (C.entry t p)) (position-boxOf (at t (toCell z))))
          (trans (cong toBox (at-entry t (toCell z))) (toBox-toCell z))
      }
    ; col-inc = λ c r r′ lt → toBox-< (down (position (box c r)) (position (box c r′))
        (trans (position-col c r) (sym (position-col c r′)))
        (subst₂ _<ℕ_ (sym (position-row c r)) (sym (position-row c r′)) lt))
    ; row-inc = λ r c c′ lt → toBox-< (along (position (box c r)) (position (box c′ r))
        (trans (position-row c r) (sym (position-row c′ r)))
        (subst₂ _<ℕ_ (sym (position-col c r)) (sym (position-col c′ r)) lt))
    }

  toStd-matches : ∀ t st → Matches (at t) (toStd t st)
  toStd-matches t st z = cong (λ x → boxOf (at t x)) (sym (toCell-toBox z))

  fromStd : StdTab a k → C.Tableau
  fromStd t = C.tableau (tabulate g) (λ i j e → g-injective i j (trans (sym (lookup∘tabulate g i)) (trans e (lookup∘tabulate g j))))
    where
    g : Fin n → Fin n
    g p = toCell (Perm.π (tab t) (boxOf p))
    recover : ∀ p → position (Perm.π⁻¹ (tab t) (toBox (g p))) ≡ p
    recover p = trans (cong (λ x → position (Perm.π⁻¹ (tab t) x)) (toBox-toCell (Perm.π (tab t) (boxOf p))))
      (trans (cong position (Perm.π⁻¹π (tab t) (boxOf p))) (position-boxOf p))
    g-injective : ∀ i j → g i ≡ g j → i ≡ j
    g-injective i j e = trans (sym (recover i)) (trans (cong (λ x → position (Perm.π⁻¹ (tab t) (toBox x))) e) (recover j))

  fromStd-entry : ∀ t p → C.entry (fromStd t) p ≡ toCell (Perm.π (tab t) (boxOf p))
  fromStd-entry t p = lookup∘tabulate (λ q → toCell (Perm.π (tab t) (boxOf q))) p

  fromStd-standard : ∀ t → C.Standard (fromStd t)
  fromStd-standard t = down , along
    where
    Below : Fin d → Fin d → Set
    Below b b′ = toℕ (Perm.π (tab t) b) <ℕ toℕ (Perm.π (tab t) b′)
    entries : ∀ i j → Below (boxOf i) (boxOf j) → toℕ (C.entry (fromStd t) i) <ℕ toℕ (C.entry (fromStd t) j)
    entries i j lt = subst₂ (λ x y → toℕ x <ℕ toℕ y) (sym (fromStd-entry t i)) (sym (fromStd-entry t j)) (toCell-< lt)
    down : C.ColumnStandard (fromStd t)
    down i j same lt = entries i j (subst (λ c → Below (boxOf i) (box c (fromℕ< (proj₂ (within j)))))
      (FinP.fromℕ<-cong _ _ same (proj₁ (within i)) (proj₁ (within j)))
      (col-inc t (fromℕ< (proj₁ (within i))) _ _
        (subst₂ _<ℕ_ (sym (FinP.toℕ-fromℕ< (proj₂ (within i)))) (sym (FinP.toℕ-fromℕ< (proj₂ (within j)))) lt)))
    along : C.RowStandard (fromStd t)
    along i j same lt = entries i j (subst (λ r → Below (boxOf i) (box (fromℕ< (proj₁ (within j))) r))
      (FinP.fromℕ<-cong _ _ same (proj₂ (within i)) (proj₂ (within j)))
      (row-inc t (fromℕ< (proj₂ (within i))) _ _
        (subst₂ _<ℕ_ (sym (FinP.toℕ-fromℕ< (proj₁ (within i)))) (sym (FinP.toℕ-fromℕ< (proj₁ (within j)))) lt)))

  fromStd-matches : ∀ t → Matches (at (fromStd t)) t
  fromStd-matches t z = trans (cong boxOf (at-unique (fromStd t) (position b) z found)) (boxOf-position b)
    where
    b : Fin d
    b = Perm.π⁻¹ (tab t) (toBox z)
    found : C.entry (fromStd t) (position b) ≡ z
    found = trans (fromStd-entry t (position b)) (trans (cong (λ x → toCell (Perm.π (tab t) x)) (boxOf-position b))
      (trans (cong toCell (Perm.ππ⁻¹ (tab t) (toBox z))) (toCell-toBox z)))

  ----------------------------------------------------------------------
  -- The products

  private
    term : StdTab a k → Fin d → Fin d → ℚ
    term t p q = value (counted? t p q) (weight (distance {a} {k} p q))

    boxes : StdTab a k → FP.Permutation d d
    boxes t = FP.permutation (Perm.π⁻¹ (tab t)) (Perm.π (tab t)) (Perm.π⁻¹π (tab t)) (Perm.ππ⁻¹ (tab t))

  -- R(t) as a product over pairs of entries
  R-entries : ∀ t → R t ≡ qprod (λ z → qprod (λ w → term t (Perm.π⁻¹ (tab t) (toBox z)) (Perm.π⁻¹ (tab t) (toBox w))))
  R-entries t = trans (reindex (λ p → qprod (term t p)))
    (qprod-cong (λ z → reindex (term t (Perm.π⁻¹ (tab t) (toBox z)))))
    where
    reindex : (f : Fin d → ℚ) → qprod f ≡ qprod (λ z → f (Perm.π⁻¹ (tab t) (toBox z)))
    reindex f = trans (∏.sum-permute f (boxes t)) (qprod-cast (size-agree cs) (λ z → f (Perm.π⁻¹ (tab t) z)))

  cellProduct≡R : ∀ f t → Matches f t → cellProduct cs f ≡ R t
  cellProduct≡R f t m = trans (qprod-cong (λ z → qprod-cong (λ w → same z w))) (sym (R-entries t))
    where
    b : Fin n → Fin d
    b z = Perm.π⁻¹ (tab t) (toBox z)
    cols : ∀ z → C.col (f z) ≡ toℕ (column (b z))
    cols z = trans (sym (boxOf-col (f z))) (cong (λ x → toℕ (column x)) (m z))
    rows : ∀ z → C.row (f z) ≡ toℕ (line (b z))
    rows z = trans (sym (boxOf-row (f z))) (cong (λ x → toℕ (line x)) (m z))
    entry : ∀ z → Perm.π (tab t) (b z) ≡ toBox z
    entry z = Perm.ππ⁻¹ (tab t) (toBox z)
    distances : ∀ z w → (C.col (f z) ∸ C.col (f w)) ℕ.+ (C.row (f w) ∸ C.row (f z)) ≡ distance {a} {k} (b z) (b w)
    distances z w = cong₂ ℕ._+_ (cong₂ _∸_ (cols z) (cols w)) (cong₂ _∸_ (rows w) (rows z))
    same : ∀ z w → value (z FinP.<? w) (cellFactor cs (f z) (f w)) ≡ term t (b z) (b w)
    same z w = trans
      (value-nested (z FinP.<? w) ((C.row (f z) ℕP.<? C.row (f w)) ×? (C.col (f w) ℕP.<? C.col (f z))) (counted? t (b z) (b w)) _ forth back)
      (cong (λ D → value (counted? t (b z) (b w)) (weight D)) (distances z w))
      where
      forth : toℕ z <ℕ toℕ w → C.row (f z) <ℕ C.row (f w) × C.col (f w) <ℕ C.col (f z) → Counted t (b z) (b w)
      forth lt (up , right) = subst₂ _<ℕ_ (cols w) (cols z) right , subst₂ _<ℕ_ (rows z) (rows w) up ,
        subst₂ (λ x y → toℕ x <ℕ toℕ y) (sym (entry z)) (sym (entry w)) (toBox-< lt)
      back : Counted t (b z) (b w) → toℕ z <ℕ toℕ w × (C.row (f z) <ℕ C.row (f w) × C.col (f w) <ℕ C.col (f z))
      back (right , up , lt) = toBox-<⁻¹ (subst₂ (λ x y → toℕ x <ℕ toℕ y) (entry z) (entry w) lt) ,
        (subst₂ _<ℕ_ (sym (rows z)) (sym (rows w)) up , subst₂ _<ℕ_ (sym (cols w)) (sym (cols z)) right)
