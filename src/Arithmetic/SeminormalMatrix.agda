{-# OPTIONS --safe --without-K #-}

-- The matrix of an adjacent transposition in Young's seminormal basis.
--
-- Let t_0, …, t_{N−1} be the standard tableaux of a partition shape, v_i their seminormal vectors, σ = (x y) with
-- y = x + 1, and d_i the content of y minus the content of x in t_i.  The matrix `transpositionMatrix` has the entries
--   * M_ii = 1/d_i (`matrix-diagonal`); this is 1 if x and y are in one row of t_i and −1 if they are in one
--     column (`matrix-row`, `matrix-column`);
--   * M_ij = 1 if t_j is t_i with x and y exchanged and y is in a higher row than x in t_i (`matrix-raise`);
--   * M_ij = 1 − 1/d_i² if t_j is t_i with x and y exchanged and y is in a lower row (`matrix-lower`);
--   * M_ij = 0 otherwise (`matrix-zero`).
-- `matrix-action`: σ v_i = Σ_j M_ij v_j.  By independence of the v_j, row i is the coordinate vector of σ v_i
-- (`matrix-coordinates`).
--
-- Example.  Shape (2,1), σ = (2 3), t_0 = 1 3 / 2, t_1 = 1 2 / 3: M = (1/2, 1 ; 3/4, −1/2).
--
-- References: A. Okounkov, A. Vershik, A new approach to representation theory of symmetric groups,
-- Selecta Math. 2 (1996), 581-605, revised version https://arxiv.org/abs/math/0503040, Prop. 6.1;
-- G. James, A. Kerber, The Representation Theory of the Symmetric Group (1981), §3.3 (section title only checked).

module Arithmetic.SeminormalMatrix where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Tactic.RingSolver as ZRing
open import Data.Nat.Base using (suc) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary using (¬_; Dec; yes; no)

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Algebra.FinSumSupport QP.+-0-monoid using (sum-zeros; sum-single)
open import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing) using (Matrix)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.FunctionBasis using (Represents; represents; combine)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound)
open import Arithmetic.SeminormalBasis using
  (dimension; tableauAt; cellAt; basis; cells-injective; index; index-cell; index-value;
   seminormalCoordinates; seminormalCoordinates-unique)
open import Arithmetic.SeminormalSpan using (seminormal; transpose-spanned)
open import Arithmetic.SeminormalVector using (monic; seminormal-vector)
open import Arithmetic.JointEigenvectorProjection using (Spanned; spanned-term)
open import Arithmetic.StandardConsecutiveEntries using (row-adjacent; column-adjacent)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.TabloidDominance using (Tabloid)
open import Arithmetic.YoungSeminormalForm using
  (axialDistance; Exchanged; axial-inverse; Action; row-neighbours; column-neighbours; raise; lower;
   seminormal-form)

private
  module Q = Sum QP.+-0-commutativeMonoid

  -- x if the condition holds, 0 otherwise
  guard : ∀ {A : Set} → Dec A → ℚ → ℚ
  guard (yes _) x = x
  guard (no _)  x = 0ℚ

  guard-yes : ∀ {A : Set} (d : Dec A) → A → ∀ x → guard d x ≡ x
  guard-yes (yes _) _ x = refl
  guard-yes (no ¬a) a x = ⊥-elim (¬a a)

  guard-no : ∀ {A : Set} (d : Dec A) → ¬ A → ∀ x → guard d x ≡ 0ℚ
  guard-no (yes a) ¬a x = ⊥-elim (¬a a)
  guard-no (no _)  _  x = refl

  -- the coefficient of the exchanged tableau: 1 if y is higher than x, 1 − ρ² otherwise
  weight : ∀ {A : Set} → Dec A → ℚ → ℚ
  weight (yes _) ρ = 1ℚ
  weight (no _)  ρ = 1ℚ ℚ.+ ℚ.- (ρ ℚ.* ρ)

  weight-yes : ∀ {A : Set} (d : Dec A) → A → ∀ ρ → weight d ρ ≡ 1ℚ
  weight-yes (yes _) _ ρ = refl
  weight-yes (no ¬a) a ρ = ⊥-elim (¬a a)

  weight-no : ∀ {A : Set} (d : Dec A) → ¬ A → ∀ ρ → weight d ρ ≡ 1ℚ ℚ.+ ℚ.- (ρ ℚ.* ρ)
  weight-no (yes a) ¬a ρ = ⊥-elim (¬a a)
  weight-no (no _)  _  ρ = refl

  inverse-one : ∀ ρ → ι (+ 1) ℚ.* ρ ≡ 1ℚ → ρ ≡ 1ℚ
  inverse-one ρ h = trans (sym (QP.*-identityˡ ρ)) h

  inverse-minus-one : ∀ ρ → ι (ℤ.- + 1) ℚ.* ρ ≡ 1ℚ → ρ ≡ ℚ.- 1ℚ
  inverse-minus-one ρ h = trans (twice ρ) (cong (ℚ.- 1ℚ ℚ.*_) h)
    where
    twice : ∀ ρ → ρ ≡ ℚ.- 1ℚ ℚ.* (ℚ.- 1ℚ ℚ.* ρ)
    twice = solve-∀

  right-distance : ∀ a b → (+ 1 ℤ.+ a ℤ.+ ℤ.- b) ℤ.+ ℤ.- (a ℤ.+ ℤ.- b) ≡ + 1
  right-distance = ZRing.solve-∀

  below-distance : ∀ a b → (a ℤ.+ ℤ.- (+ 1 ℤ.+ b)) ℤ.+ ℤ.- (a ℤ.+ ℤ.- b) ≡ ℤ.- + 1
  below-distance = ZRing.solve-∀

module _ (cs : Shape) (P : Partition cs) {x y : Fin (size cs)} (xy : toℕ y ≡ suc (toℕ x)) where
  open Tableaux (cell cs)

  private
    n = size cs
    ℓ = colLen cs 0
    N = dimension cs P

    rowBound : ∀ i → proj₂ (cell cs i) <ℕ ℓ
    rowBound i = ℕP.<-≤-trans (cell-bound cs i) (colLen-mono cs P 0 (proj₁ (cell cs i)))

    T : Fin n → Fin n
    T = PC.transpose x y

    Tx : T x ≡ y
    Tx = PC.transpose[i,j,i]≡j x y

    Ty : T y ≡ x
    Ty = PC.transpose[i,j,j]≡i x y

  x≢y : x ≢ y
  x≢y e = ℕP.1+n≢n (sym (trans (cong toℕ e) xy))

  distanceAt : Fin N → ℤ
  distanceAt i = axialDistance cs P (proj₁ (tableauAt cs P i)) x y

  -- 1/d_i
  inverseDistance : Fin N → ℚ
  inverseDistance i = proj₁ (axial-inverse cs P xy (proj₁ (tableauAt cs P i)) (proj₂ (tableauAt cs P i)))

  inverseDistance-inverse : ∀ i → ι (distanceAt i) ℚ.* inverseDistance i ≡ 1ℚ
  inverseDistance-inverse i = proj₂ (axial-inverse cs P xy (proj₁ (tableauAt cs P i)) (proj₂ (tableauAt cs P i)))

  -- t_j is t_i with x and y exchanged
  ExchangedAt : Fin N → Fin N → Set
  ExchangedAt i j = Exchanged cs P x y (proj₁ (tableauAt cs P i)) (proj₁ (tableauAt cs P j))

  private
    exchanged? : ∀ i j → Dec (ExchangedAt i j)
    exchanged? i j = FinP.all? (λ z → cellAt cs P j z FinP.≟ cellAt cs P i (T z))

    higher? : ∀ i → Dec (row (cellAt cs P i y) <ℕ row (cellAt cs P i x))
    higher? i = row (cellAt cs P i y) ℕP.<? row (cellAt cs P i x)

    κ : Fin N → ℚ
    κ i = weight (higher? i) (inverseDistance i)

  transpositionMatrix : Matrix N N
  transpositionMatrix i j = guard (i FinP.≟ j) (inverseDistance i) ℚ.+ guard (exchanged? i j) (κ i)

  ----------------------------------------------------------------------
  -- Exchanged tableaux

  exchanged-irreflexive : ∀ i → ¬ ExchangedAt i i
  exchanged-irreflexive i ex = x≢y (trans (sym (entryAt x)) (trans (cong (entry t) (trans (ex x) (cong (cellAt cs P i) Tx))) (entryAt y)))
    where
    t : Tableau
    t = proj₁ (proj₁ (tableauAt cs P i))
    entryAt : ∀ z → entry t (cellAt cs P i z) ≡ z
    entryAt = TPB.at-entry (cell cs) rowBound (cell-inj cs) t

  exchanged-unique : ∀ i j k → ExchangedAt i j → ExchangedAt i k → j ≡ k
  exchanged-unique i j k ex ex′ = cells-injective cs P j k (λ z → trans (ex z) (sym (ex′ z)))

  private
    exchanged-x : ∀ i j → ExchangedAt i j → cellAt cs P j x ≡ cellAt cs P i y
    exchanged-x i j ex = trans (ex x) (cong (cellAt cs P i) Tx)

    exchanged-y : ∀ i j → ExchangedAt i j → cellAt cs P j y ≡ cellAt cs P i x
    exchanged-y i j ex = trans (ex y) (cong (cellAt cs P i) Ty)

    no-cycle : ∀ {a b} → a ≡ suc b → b ≡ suc a → ⊥
    no-cycle {a} {b} p q = ℕP.<-asym (subst (b <ℕ_) (sym p) (ℕP.n<1+n b)) (subst (a <ℕ_) (sym q) (ℕP.n<1+n a))

    next-column : ∀ i → row (cellAt cs P i x) ≡ row (cellAt cs P i y) → col (cellAt cs P i y) ≡ suc (col (cellAt cs P i x))
    next-column i = row-adjacent cs rowBound xy (proj₁ (proj₁ (tableauAt cs P i))) (proj₂ (tableauAt cs P i)) P

    next-row : ∀ i → col (cellAt cs P i x) ≡ col (cellAt cs P i y) → row (cellAt cs P i y) ≡ suc (row (cellAt cs P i x))
    next-row i = column-adjacent cs rowBound xy (proj₁ (proj₁ (tableauAt cs P i))) (proj₂ (tableauAt cs P i))

  -- entries in one row or column cannot be exchanged
  row-not-exchanged : ∀ i j → row (cellAt cs P i x) ≡ row (cellAt cs P i y) → ¬ ExchangedAt i j
  row-not-exchanged i j e ex = no-cycle (next-column i e)
    (trans (sym (cong col (exchanged-y i j ex))) (trans (next-column j
        (trans (cong row (exchanged-x i j ex)) (trans (sym e) (sym (cong row (exchanged-y i j ex))))))
      (cong (suc ∘ col) (exchanged-x i j ex))))

  column-not-exchanged : ∀ i j → col (cellAt cs P i x) ≡ col (cellAt cs P i y) → ¬ ExchangedAt i j
  column-not-exchanged i j e ex = no-cycle (next-row i e)
    (trans (sym (cong row (exchanged-y i j ex))) (trans (next-row j
        (trans (cong col (exchanged-x i j ex)) (trans (sym e) (sym (cong col (exchanged-y i j ex))))))
      (cong (suc ∘ row) (exchanged-x i j ex))))

  inverseDistance-row : ∀ i → row (cellAt cs P i x) ≡ row (cellAt cs P i y) → inverseDistance i ≡ 1ℚ
  inverseDistance-row i e = inverse-one (inverseDistance i)
    (trans (cong (λ d → ι d ℚ.* inverseDistance i) (sym distance)) (inverseDistance-inverse i))
    where
    a = cellAt cs P i x
    distance : distanceAt i ≡ + 1
    distance = trans (cong₂ (λ p q → (+ p ℤ.- + q) ℤ.+ ℤ.- (+ col a ℤ.- + row a)) (next-column i e) (sym e))
      (right-distance (+ col a) (+ row a))

  inverseDistance-column : ∀ i → col (cellAt cs P i x) ≡ col (cellAt cs P i y) → inverseDistance i ≡ ℚ.- 1ℚ
  inverseDistance-column i e = inverse-minus-one (inverseDistance i)
    (trans (cong (λ d → ι d ℚ.* inverseDistance i) (sym distance)) (inverseDistance-inverse i))
    where
    a = cellAt cs P i x
    distance : distanceAt i ≡ ℤ.- + 1
    distance = trans (cong₂ (λ p q → (+ p ℤ.- + q) ℤ.+ ℤ.- (+ col a ℤ.- + row a)) (sym e) (next-row i e))
      (below-distance (+ col a) (+ row a))

  ----------------------------------------------------------------------
  -- Entries

  matrix-diagonal : ∀ i → transpositionMatrix i i ≡ inverseDistance i
  matrix-diagonal i = trans
    (cong₂ ℚ._+_ (guard-yes (i FinP.≟ i) refl _) (guard-no (exchanged? i i) (exchanged-irreflexive i) _))
    (QP.+-identityʳ (inverseDistance i))

  matrix-row : ∀ i → row (cellAt cs P i x) ≡ row (cellAt cs P i y) → transpositionMatrix i i ≡ 1ℚ
  matrix-row i e = trans (matrix-diagonal i) (inverseDistance-row i e)

  matrix-column : ∀ i → col (cellAt cs P i x) ≡ col (cellAt cs P i y) → transpositionMatrix i i ≡ ℚ.- 1ℚ
  matrix-column i e = trans (matrix-diagonal i) (inverseDistance-column i e)

  private
    matrix-exchanged : ∀ i j → ExchangedAt i j → transpositionMatrix i j ≡ κ i
    matrix-exchanged i j ex = trans
      (cong₂ ℚ._+_ (guard-no (i FinP.≟ j) (λ e → exchanged-irreflexive i (subst (ExchangedAt i) (sym e) ex)) _)
        (guard-yes (exchanged? i j) ex _))
      (QP.+-identityˡ (κ i))

  matrix-raise : ∀ i j → ExchangedAt i j → row (cellAt cs P i y) <ℕ row (cellAt cs P i x) →
    transpositionMatrix i j ≡ 1ℚ
  matrix-raise i j ex lt = trans (matrix-exchanged i j ex) (weight-yes (higher? i) lt (inverseDistance i))

  matrix-lower : ∀ i j → ExchangedAt i j → row (cellAt cs P i x) <ℕ row (cellAt cs P i y) →
    transpositionMatrix i j ≡ 1ℚ ℚ.+ ℚ.- (inverseDistance i ℚ.* inverseDistance i)
  matrix-lower i j ex lt = trans (matrix-exchanged i j ex) (weight-no (higher? i) (ℕP.<-asym lt) (inverseDistance i))

  matrix-zero : ∀ i j → i ≢ j → ¬ ExchangedAt i j → transpositionMatrix i j ≡ 0ℚ
  matrix-zero i j ne nex = trans
    (cong₂ ℚ._+_ (guard-no (i FinP.≟ j) ne _) (guard-no (exchanged? i j) nex _)) (QP.+-identityˡ 0ℚ)

  ----------------------------------------------------------------------
  -- The matrix represents the transposition

  private
    v : Fin N → Tabloid ℓ n → ℚ
    v = basis cs P

    guard-term : ∀ {A : Set} (d : Dec A) q z → ¬ A → guard d q ℚ.* z ≡ 0ℚ
    guard-term d q z ¬a = trans (cong (ℚ._* z) (guard-no d ¬a q)) (QP.*-zeroˡ z)

    diagonal-part : ∀ i r → Q.sum (λ j → guard (i FinP.≟ j) (inverseDistance i) ℚ.* v j r) ≡ inverseDistance i ℚ.* v i r
    diagonal-part i r = trans
      (sum-single (λ j → guard (i FinP.≟ j) (inverseDistance i) ℚ.* v j r) i
        (λ j ne → guard-term (i FinP.≟ j) (inverseDistance i) (v j r) (ne ∘ sym)))
      (cong (ℚ._* v i r) (guard-yes (i FinP.≟ i) refl (inverseDistance i)))

    exchanged-part : ∀ i k → ExchangedAt i k → ∀ r → Q.sum (λ j → guard (exchanged? i j) (κ i) ℚ.* v j r) ≡ κ i ℚ.* v k r
    exchanged-part i k ex r = trans
      (sum-single (λ j → guard (exchanged? i j) (κ i) ℚ.* v j r) k
        (λ j ne → guard-term (exchanged? i j) (κ i) (v j r) (λ ex′ → ne (exchanged-unique i j k ex′ ex))))
      (cong (ℚ._* v k r) (guard-yes (exchanged? i k) ex (κ i)))

    no-exchanged-part : ∀ i → (∀ j → ¬ ExchangedAt i j) → ∀ r → Q.sum (λ j → guard (exchanged? i j) (κ i) ℚ.* v j r) ≡ 0ℚ
    no-exchanged-part i none r = sum-zeros (λ j → guard (exchanged? i j) (κ i) ℚ.* v j r)
      (λ j → guard-term (exchanged? i j) (κ i) (v j r) (none j))

    row-value : ∀ i r → combine v (transpositionMatrix i) r ≡
      inverseDistance i ℚ.* v i r ℚ.+ Q.sum (λ j → guard (exchanged? i j) (κ i) ℚ.* v j r)
    row-value i r = trans
      (Q.sum-cong-≗ (λ j → QP.*-distribʳ-+ (v j r) (guard (i FinP.≟ j) (inverseDistance i)) (guard (exchanged? i j) (κ i))))
      (trans (Q.∑-distrib-+ (λ j → guard (i FinP.≟ j) (inverseDistance i) ℚ.* v j r) (λ j → guard (exchanged? i j) (κ i) ℚ.* v j r))
        (cong (ℚ._+ Q.sum (λ j → guard (exchanged? i j) (κ i) ℚ.* v j r)) (diagonal-part i r)))

    alone : ∀ i ρ → inverseDistance i ≡ ρ → (∀ j → ¬ ExchangedAt i j) → ∀ r →
      combine v (transpositionMatrix i) r ≡ ρ ℚ.* v i r
    alone i ρ e none r = trans (row-value i r)
      (trans (cong₂ (λ p q → p ℚ.* v i r ℚ.+ q) e (no-exchanged-part i none r)) (QP.+-identityʳ (ρ ℚ.* v i r)))

    minus : ∀ z → ℚ.- z ≡ ℚ.- 1ℚ ℚ.* z
    minus = solve-∀

  -- if t_j is t_i with x and y exchanged, then σ v_i = (1/d_i) v_i + M_ij v_j
  exchanged-action : ∀ i j → ExchangedAt i j → ∀ r →
    combine (basis cs P) (transpositionMatrix i) r ≡
      inverseDistance i ℚ.* basis cs P i r ℚ.+ transpositionMatrix i j ℚ.* basis cs P j r
  exchanged-action i j ex r = trans (row-value i r)
    (cong (inverseDistance i ℚ.* v i r ℚ.+_)
      (trans (exchanged-part i j ex r) (cong (ℚ._* v j r) (sym (matrix-exchanged i j ex)))))

  matrix-action : ∀ i r → basis cs P i (r ∘ PC.transpose x y) ≡ combine (basis cs P) (transpositionMatrix i) r
  matrix-action i r = go (seminormal-form cs P xy t st l sem ρ (inverseDistance-inverse i))
    where
    t = proj₁ (tableauAt cs P i)
    st = proj₂ (tableauAt cs P i)
    l = proj₁ (seminormal-vector cs P t st)
    sem = proj₂ (seminormal-vector cs P t st)
    ρ = inverseDistance i

    exchangedAt : ∀ u (su : Standard (proj₁ u)) → Exchanged cs P x y t u → ExchangedAt i (index cs P (u , su))
    exchangedAt u su ex z = trans (index-cell cs P (u , su) z) (ex z)

    value : ∀ u (su : Standard (proj₁ u)) → monic cs P u (proj₁ (seminormal-vector cs P u su)) r ≡ v (index cs P (u , su)) r
    value u su = sym (index-value cs P (u , su) (proj₁ (seminormal-vector cs P u su)) (proj₂ (seminormal-vector cs P u su)) r)

    go : Action cs P xy t (v i) ρ → v i (r ∘ T) ≡ combine v (transpositionMatrix i) r
    go (row-neighbours e h) = trans (h r) (trans (sym (QP.*-identityˡ (v i r)))
      (sym (alone i 1ℚ (inverseDistance-row i e) (λ j → row-not-exchanged i j e) r)))
    go (column-neighbours e h) = trans (h r) (trans (minus (v i r))
      (sym (alone i (ℚ.- 1ℚ) (inverseDistance-column i e) (λ j → column-not-exchanged i j e) r)))
    go (raise lt u su ex h) = trans (h (proj₁ (seminormal-vector cs P u su)) (proj₂ (seminormal-vector cs P u su)) r)
      (trans (cong (ρ ℚ.* v i r ℚ.+_) (trans (value u su) (trans (sym (QP.*-identityˡ (v k r)))
          (cong (ℚ._* v k r) (sym (matrix-raise i k exk lt))))))
        (sym (exchanged-action i k exk r)))
      where
      k = index cs P (u , su)
      exk = exchangedAt u su ex
    go (lower lt u su ex h) = trans (h (proj₁ (seminormal-vector cs P u su)) (proj₂ (seminormal-vector cs P u su)) r)
      (trans (cong (ρ ℚ.* v i r ℚ.+_) (cong₂ ℚ._*_ (sym (matrix-lower i k exk lt)) (value u su)))
        (sym (exchanged-action i k exk r)))
      where
      k = index cs P (u , su)
      exk = exchangedAt u su ex

  matrix-represents : Represents (basis cs P) transpositionMatrix (λ r → r ∘ PC.transpose x y)
  matrix-represents = represents matrix-action

  transposed-basis-spanned : ∀ i → Spanned (seminormal cs P) (λ r → basis cs P i (r ∘ PC.transpose x y))
  transposed-basis-spanned i = transpose-spanned cs P x y x≢y (spanned-term (seminormal cs P) (tableauAt cs P i))

  matrix-coordinates : ∀ i j → transpositionMatrix i j ≡ seminormalCoordinates cs P (transposed-basis-spanned i) j
  matrix-coordinates i = seminormalCoordinates-unique cs P (transposed-basis-spanned i) (transpositionMatrix i) (matrix-action i)
