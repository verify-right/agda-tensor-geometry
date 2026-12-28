{-# OPTIONS --safe --without-K #-}
-- Seminormal norms on the growth paths of a rectangle.
--
-- Shape a × k with d boxes.  For a growth path t : SYT d (rect a k) let norm t be the squared norm ‖F̂‖² of the monic orthogonal
-- eigenvector of the standard tableau with the entries of t (`Arithmetic.RectangularGrowthPath.toTableau`), and
--   product t = ∏_q ∏_{r < row q} Δ(r, q)/(Δ(r, q) − 1),
-- the product `ratios` of `Arithmetic.SeminormalTelescope` for this tableau.
--
-- Theorems, over ℚ.
--   * `swap-formula`:  norm and product satisfy `Arithmetic.SeminormalDet.SwapFormula Swap`, the hypothesis of
--     `Arithmetic.SeminormalDet.norm≡R`, for the legal swaps of growth paths.
--   * `path-norm`:  norm t = product t for every growth path t.
-- They are stated for any list of all standard tableaux without repetition (`PathNorms`); `Rectangle` takes the list
-- `Arithmetic.StandardTableauList.standardTableaux`, so no hypothesis remains.
-- Proof.  A legal swap changes nothing or is a raising exchange in one of the two directions, and the cross-multiplied formula is
-- symmetric in the direction.  `norm≡R` propagates the equality from the path of the column-filled tableau.  Its value there is
-- taken from `Arithmetic.SeminormalNorm.seminormal-norm`, which already covers all tableaux; `path-norm` restates that theorem
-- on growth paths and is not an independent proof of it.
-- Only rectangles are covered, because the eigenvectors are constructed for rectangles only.
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605, revised version https://arxiv.org/abs/math/0503040,
-- Prop. 6.1.  The ratio 1 − 1/D² of the squared norms follows from it and from orthogonality; the product is not stated there.
-- G. E. Murphy, J. Algebra 69 (1981) 287–297 (not checked against the text).
-- Setting: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.SeminormalPathNorm where

open import Data.Nat.Base using (ℕ; _^_; _!)
open import Data.Fin.Base using (Fin; _<_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _*_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; cong₂; subst₂)
open import Algebra.RationalAMGM using (qprod)
open import Arithmetic.IntegerRational using (ι)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.AdjacentSwap using (swap)
open import Arithmetic.SpechtVector using () renaming (rect to columns)
open import Arithmetic.SpechtStandard using (StdTab; _≈π_)
open import Arithmetic.SpechtStandardBasis using (module Basis)
open import Arithmetic.StandardTableauList using (standardTableaux; distinct; complete)
open import Arithmetic.SeminormalProduct using (R; Raising; column-filled; counted?; weight; distance; value; value-cong; qprod-cong)
open import Arithmetic.SeminormalNorm using (module SeminormalNorms; Raising-cong)
open import Arithmetic.SeminormalTelescope using (ratios; telescoped)
open import Arithmetic.SeminormalDet using (SwapFormula; norm≡R)
open import Arithmetic.YoungDiagram using (SYT)
open import Arithmetic.SYTConnect using (Swap)
open import Arithmetic.RectangularSYT using (rect)
open import Arithmetic.RectangularGrowthPath using (toTableau; fromTableau; swap⇒raising)

-- R depends only on the entries.
R-cong : ∀ {a k} (s t : StdTab a k) → s ≈π t → R s ≡ R t
R-cong {a} {k} s t h = qprod-cong {d} {λ p → qprod (term s p)} {λ p → qprod (term t p)} (λ p → qprod-cong {d} {term s p} {term t p} (same-term p))
  where
  d = size (columns a k)
  term : StdTab a k → Fin d → Fin d → ℚ
  term u p q = value (counted? u p q) (weight (distance {a} {k} p q))
  same-term : ∀ p q → term s p q ≡ term t p q
  same-term p q = value-cong (counted? s p q) (counted? t p q) (weight (distance {a} {k} p q))
    (λ (i , j , l) → i , j , subst₂ _<_ (h p) (h q) l)
    (λ (i , j , l) → i , j , subst₂ _<_ (sym (h p)) (sym (h q)) l)

-- A raising exchange depends only on the entries of its source; `Raising-cong` is the same for the target.
Raising-source : ∀ {a k} {s t u : StdTab a k} → s ≈π t → Raising s u → Raising t u
Raising-source h E = record { x = x ; y = y ; next = next ; c = c ; e = e ; r = r ; s = s ; right = right ; above = above
  ; at-x = trans (sym (h _)) at-x ; at-y = trans (sym (h _)) at-y ; entries = λ b → trans (entries b) (cong (swap x y) (h b)) }
  where open Raising E

-- A swap formula for _~_ on X gives one on Y along f : Y → X, if every step of Y is trivial or a step of X in one direction.
pull-back : ∀ {X Y : Set} {_~_ : X → X → Set} {_≈_ : Y → Y → Set} {norm formula : X → ℚ} → SwapFormula _~_ norm formula →
  (f : Y → X) (product : Y → ℚ) → (∀ y → formula (f y) ≡ product y) → (∀ {y z} → y ≈ z → y ≡ z ⊎ (f y ~ f z) ⊎ (f z ~ f y)) →
  SwapFormula _≈_ (λ y → norm (f y)) product
pull-back {_~_ = _~_} {norm = norm} {formula} F f product h steps = record
  { R⁻¹ = λ y → F.R⁻¹ (f y)
  ; R⁻¹-R = λ y → trans (cong (F.R⁻¹ (f y) *_) (sym (h y))) (F.R⁻¹-R (f y))
  ; cross = λ {y} {z} s → go y z (steps s) }
  where
  module F = SwapFormula F
  one-way : ∀ y z → f y ~ f z → norm (f z) * product y ≡ norm (f y) * product z
  one-way y z s = subst₂ (λ p q → norm (f z) * p ≡ norm (f y) * q) (h y) (h z) (F.cross s)
  go : ∀ y z → y ≡ z ⊎ (f y ~ f z) ⊎ (f z ~ f y) → norm (f z) * product y ≡ norm (f y) * product z
  go y z (inj₁ e) = cong₂ (λ p q → norm (f p) * product q) (sym e) e
  go y z (inj₂ (inj₁ s)) = one-way y z s
  go y z (inj₂ (inj₂ s)) = sym (one-way z y s)

-- ts is a list of all standard tableaux without repetition, for example `Arithmetic.StandardTableauList.standardTableaux a k`.
module PathNorms (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts)
  (all : ∀ s → Any (s ≈π_) ts) where
  open Basis a k ts nodup all using (position) renaming (m to n)
  private module N = SeminormalNorms a k ts nodup all

  private
    Path : Set
    Path = SYT (size (columns a k)) (rect a k)

    -- The index of the tableau of a path in the sorted list.
    index : Path → Fin n
    index t = proj₁ (position (toTableau t))

    same : ∀ t → toTableau t ≈π N.standard (index t)
    same t = proj₂ (position (toTableau t))

  norm : Path → ℚ
  norm t = N.monic-norm (index t)

  product : Path → ℚ
  product t = ratios (toTableau t)

  -- The product is the formula of `SeminormalNorm` at the index of the path.
  formula-product : ∀ t → N.formula (index t) ≡ product t
  formula-product t = trans (cong (ι (+ ((a !) ^ k)) *_) (sym (R-cong (toTableau t) (N.standard (index t)) (same t)))) (telescoped (toTableau t))

  private
    raising-index : ∀ t u → Raising (toTableau t) (toTableau u) → index t N.~ index u
    raising-index t u E = Raising-cong (same u) (Raising-source (same t) E)

    steps : ∀ t u → Swap t u → t ≡ u ⊎ (index t N.~ index u) ⊎ (index u N.~ index t)
    steps t u S = Sum.map₂ (Sum.map (raising-index t u) (raising-index u t)) (swap⇒raising {a} {k} {t} {u} S)

  swap-formula : SwapFormula Swap norm product
  swap-formula = pull-back N.swap-formula index product formula-product (λ {t} {u} → steps t u)

  path-norm : ∀ t → norm t ≡ product t
  path-norm = norm≡R swap-formula base (trans (N.seminormal-norm (index base)) (formula-product base))
    where
    base : Path
    base = fromTableau (column-filled a k)

module Rectangle (a k : ℕ) = PathNorms a k (standardTableaux a k) (distinct a k) (complete a k)
