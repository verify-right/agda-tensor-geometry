{-# OPTIONS --safe --without-K #-}

-- The two formulas for the seminormal norms agree on rectangles.
--
-- Shape with a rows and k columns.  `Arithmetic.SeminormalNormProduct` computes the squared norm of the seminormal vector v_i
-- as a function on tabloids, for every partition shape.  `Arithmetic.SeminormalNorm` computes the squared norm of the
-- eigenvector F̂_j as an integer tensor divided by its leading coefficient, for rectangles, and
-- `Arithmetic.SeminormalPathNorm` indexes the same norms by growth paths.  All three vectors have leading coefficient 1.
-- Results, for tableaux with the same entries:
--   * `inversionProduct≡R`: the products of 1 − 1/D² are equal;
--   * `norm≡monic-norm`, `norm≡path-norm`: the squared norms are equal, with no change of normalisation;
--   * `tableauIndex`, `tableauIndex-norm`: every i has such a j, so ‖v_i‖² = ‖F̂_j‖²;
--   * `pathIndex`, `pathIndex-norm`: every growth path t has such an i.
-- The common value is (a!)ᵏ · R(t).
--
-- The equality is one of numbers.  An isometry between the two models of the Specht module is not constructed.
--
-- References: the two closed formulas are `SeminormalNormProduct.norm-closed` and `SeminormalNorm.seminormal-norm`; see
-- A. Vershik, A. Okounkov, https://arxiv.org/abs/math/0503040, Prop. 6.1, for the matrices that they follow from.

module Arithmetic.SeminormalRectangleNorm where

open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (map; product)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _!)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RectangularGrowthPath using (toTableau)
open import Arithmetic.RectangularSYT using () renaming (rect to partition)
open import Arithmetic.RectangularTableauComparison
  using (rect-partition; toBox; boxOf; Matches; toStd; toStd-matches; fromStd; fromStd-standard; fromStd-matches; cellProduct≡R)
open import Arithmetic.SeminormalBasis using (dimension; tableauAt; cellAt; index; index-cell)
open import Arithmetic.SeminormalNorm using (module SeminormalNorms)
open import Arithmetic.SeminormalNormProduct using (inversionProduct; norm-closed)
open import Arithmetic.SeminormalPathNorm using (module Rectangle)
open import Arithmetic.SeminormalProduct using (R)
open import Arithmetic.SeminormalTabloidNorm using (norm)
open import Arithmetic.SeminormalTelescope using (telescoped)
open import Arithmetic.SpechtStandard using (StdTab; tab; _≈π_)
open import Arithmetic.SpechtStandardBasis using (module Basis)
open import Arithmetic.SpechtVector using (rect)
open import Arithmetic.StandardTableauList using (standardTableaux; distinct; complete)
open import Arithmetic.YoungDiagram using (SYT)
import Tensor.SpechtColumns as Columns
open import Tensor.WordBasis using (Perm)

-- ∏_c h_c! = (a!)ᵏ for k columns of length a
rect-factorials : ∀ a k → product (map _! (rect a k)) ≡ (a !) ^ k
rect-factorials a zero    = refl
rect-factorials a (suc k) = cong (a ! ℕ.*_) (rect-factorials a k)

module _ (a k : ℕ) where
  private
    cs = rect a k
    P = rect-partition a k
    N = dimension cs P
    module B = Basis a k (standardTableaux a k) (distinct a k) (complete a k)
    module S = SeminormalNorms a k (standardTableaux a k) (distinct a k) (complete a k)
    module Path = Rectangle a k

  -- t has the entries of the tableau with index i
  SameTableau : Fin N → StdTab a k → Set
  SameTableau i t = Matches {a} {k} (cellAt cs P i) t

  same-cong : ∀ i s t → s ≈π t → SameTableau i s → SameTableau i t
  same-cong i s t e m z = trans (m z) (inverse-cong z)
    where
    inverse-cong : ∀ z → Perm.π⁻¹ (tab s) (toBox {a} {k} z) ≡ Perm.π⁻¹ (tab t) (toBox {a} {k} z)
    inverse-cong z = trans (sym (Perm.π⁻¹π (tab t) (Perm.π⁻¹ (tab s) (toBox {a} {k} z))))
      (cong (Perm.π⁻¹ (tab t)) (trans (sym (e (Perm.π⁻¹ (tab s) (toBox {a} {k} z)))) (Perm.ππ⁻¹ (tab s) (toBox {a} {k} z))))

  inversionProduct≡R : ∀ i t → SameTableau i t → inversionProduct cs P i ≡ R t
  inversionProduct≡R i t = cellProduct≡R {a} {k} (cellAt cs P i) t

  norm≡R : ∀ i t → SameTableau i t → norm cs P i ≡ ι (+ ((a !) ^ k)) ℚ.* R t
  norm≡R i t same = trans (norm-closed cs P i)
    (cong₂ ℚ._*_ (cong (λ m → ι (+ m)) (rect-factorials a k)) (inversionProduct≡R i t same))

  norm≡monic-norm : ∀ i j → SameTableau i (S.standard j) → norm cs P i ≡ S.monic-norm j
  norm≡monic-norm i j same = trans (norm≡R i (S.standard j) same) (sym (S.seminormal-norm j))

  norm≡path-norm : ∀ i t → SameTableau i (toTableau t) → norm cs P i ≡ Path.norm t
  norm≡path-norm i t same = trans (norm≡R i (toTableau t) same)
    (trans (telescoped (toTableau t)) (sym (Path.path-norm t)))

  ----------------------------------------------------------------------
  -- Matching indices exist

  private
    filling : Fin N → StdTab a k
    filling i = toStd {a} {k} (proj₁ (proj₁ (tableauAt cs P i))) (proj₂ (tableauAt cs P i))

  tableauIndex : Fin N → Fin B.m
  tableauIndex i = proj₁ (B.position (filling i))

  tableauIndex-same : ∀ i → SameTableau i (S.standard (tableauIndex i))
  tableauIndex-same i = same-cong i (filling i) (S.standard (tableauIndex i)) (proj₂ (B.position (filling i)))
    (toStd-matches {a} {k} (proj₁ (proj₁ (tableauAt cs P i))) (proj₂ (tableauAt cs P i)))

  tableauIndex-norm : ∀ i → norm cs P i ≡ S.monic-norm (tableauIndex i)
  tableauIndex-norm i = norm≡monic-norm i (tableauIndex i) (tableauIndex-same i)

  -- the index of a standard filling
  fillingIndex : StdTab a k → Fin N
  fillingIndex t = index cs P ((fromStd {a} {k} t , proj₁ (fromStd-standard {a} {k} t)) , fromStd-standard {a} {k} t)

  fillingIndex-same : ∀ t → SameTableau (fillingIndex t) t
  fillingIndex-same t z = trans
    (cong (boxOf {a} {k}) (index-cell cs P ((fromStd {a} {k} t , proj₁ (fromStd-standard {a} {k} t)) , fromStd-standard {a} {k} t) z))
    (fromStd-matches {a} {k} t z)

  pathIndex : SYT (Columns.size cs) (partition a k) → Fin N
  pathIndex t = fillingIndex (toTableau t)

  pathIndex-norm : ∀ t → norm cs P (pathIndex t) ≡ Path.norm t
  pathIndex-norm t = norm≡path-norm (pathIndex t) t (fillingIndex-same (toTableau t))
