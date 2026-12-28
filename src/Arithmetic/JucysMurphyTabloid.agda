{-# OPTIONS --safe --without-K #-}

-- The Jucys-Murphy elements on the permutation module on tabloids.
--
-- The m-th Jucys-Murphy element is the sum X_m = Σ_{i < m} (i m) of transpositions; it acts on
-- every representation of the symmetric group (`jucysMurphy`).  Let t be a standard filling of a
-- partition diagram, e_t its polytabloid, and let the content of the entry m be
--     c_m(t) = column of m − row of m        (rows and columns numbered from 0).
-- Results, for coordinates in the tabloid basis:
--   * `jucysMurphy-coordinate`: the coordinate of X_m f at r is Σ_{i < m} f (r ∘ (i m));
--   * `swap-support`: if κ x < κ y and y < x (κ = column of), every tabloid in the support of
--     (x y)·e_t is strictly below {t} in dominance;
--   * `content-support`: every tabloid in the support of X_m e_t − c_m(t) e_t is strictly below {t}.
--
-- Proof of the last statement.  Compare Σ_{i < m} (i m)·e_t with Σ_{κ x < κ m} (x m)·e_t.  The
-- second sum is κ m · e_t, one e_t for each column to the left of m
-- (`Arithmetic.PolytabloidBoxExchange.box-exchange`).  The entries i < m in the column of m are
-- those above it, and each contributes − e_t.  The two sums otherwise differ only by terms
-- (x m)·e_t with x > m to the left of m or x < m to the right of m, and `swap-support` applies.
--
-- References: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682 (1978),
-- §7-8; G. E. Murphy, A new construction of Young's seminormal representation of the symmetric
-- groups, J. Algebra 69 (1981), 287-297; A. Okounkov, A. Vershik, A new approach to
-- representation theory of symmetric groups, Selecta Math. 2 (1996), 581-605.

module Arithmetic.JucysMurphyTabloid where

open import Algebra.Bundles using (AbelianGroup)
import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Base as Fin
import Data.Fin.Permutation.Components as PC
open import Data.Fin.Properties using (_<?_; any?; <⇒≢; toℕ-injective)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_)
import Data.Integer.Properties as ZP
open import Data.Nat.Base using (ℕ; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Base using (_∘_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_; _⊎?_; ¬?)

open import Arithmetic.DecidableCount
open import Arithmetic.GarnirTableau using (rowOf; colOf)
open import Arithmetic.PolytabloidBoxExchange
open import Arithmetic.PolytabloidTriangular using (coef)
open import Arithmetic.SignedPermutationAction using (transposition)
open import Arithmetic.SignedRepresentation using (Representation)
open import Arithmetic.TabloidDominance using (Tabloid; _◁_; ColumnStandard)
open import Arithmetic.TabloidDominanceGeneral using (module Swap)
import Arithmetic.TabloidModule as TM
open import Arithmetic.TabloidSwapDominance using (RowIncreasing; swap-below)

private
  module Z = Sum ZP.+-0-commutativeMonoid

------------------------------------------------------------------------
-- The Jucys-Murphy elements

module _ {n : ℕ} {c ℓ} (ρ : Representation n c ℓ) where
  open Representation ρ using (W; _·_)
  open AbelianGroup W using (Carrier; ε; commutativeMonoid)

  -- (i m)·f if i < m, otherwise 0
  jucysMurphy-term : ∀ m (f : Carrier) i → Dec (i Fin.< m) → Carrier
  jucysMurphy-term m f i (yes p) = transposition i m (<⇒≢ p) · f
  jucysMurphy-term m f i (no _)  = ε

  -- X_m f = Σ_{i < m} (i m)·f
  jucysMurphy : Fin n → Carrier → Carrier
  jucysMurphy m f = Sum.sum commutativeMonoid (λ i → jucysMurphy-term m f i (i <? m))

module _ {n ℓ : ℕ} where
  private
    sum-coordinate : ∀ {k} (g : Fin k → TM.Vector n ℓ) r →
      proj₁ (Sum.sum (AbelianGroup.commutativeMonoid (TM.group n ℓ)) g) r ≡ Z.sum (λ i → proj₁ (g i) r)
    sum-coordinate {ℕ.zero}  g r = refl
    sum-coordinate {ℕ.suc _} g r = cong (λ z → proj₁ (g zero) r ℤ.+ z) (sum-coordinate (g ∘ suc) r)

  jucysMurphy-coordinate : ∀ m (f : TM.Vector n ℓ) r →
    proj₁ (jucysMurphy (TM.tabloidModule n ℓ) m f) r ≡
    Z.sum (λ i → when (i <? m) (proj₁ f (r ∘ PC.transpose i m)))
  jucysMurphy-coordinate m f r =
    trans (sum-coordinate (λ i → jucysMurphy-term (TM.tabloidModule n ℓ) m f i (i <? m)) r) (Z.sum-cong-≗ (λ i → point i (i <? m)))
    where
    point : ∀ i (d : Dec (i Fin.< m)) →
      proj₁ (jucysMurphy-term (TM.tabloidModule n ℓ) m f i d) r ≡ when d (proj₁ f (r ∘ PC.transpose i m))
    point i (yes _) = refl
    point i (no _)  = refl

------------------------------------------------------------------------
-- Action on the polytabloid of a standard filling

-- the content of the cell of x: column − row
content : ∀ {n ℓ} → (Fin n → Fin ℓ × ℕ) → Fin n → ℤ
content pos x = + colOf pos x ℤ.- + toℕ (rowOf pos x)

module _ {n ℓ : ℕ} (pos : Fin n → Fin ℓ × ℕ) {L : ℕ → ℕ} (F : Filled pos L)
         (antitone : ∀ {i j} → i ≤ j → L j ≤ L i)
         (columns : ColumnStandard (rowOf pos) (colOf pos)) (rows : RowIncreasing pos) where
  open Filled F

  private
    κ : Fin n → ℕ
    κ = colOf pos

    row : Fin n → ℕ
    row x = toℕ (rowOf pos x)

    transpose-sym : ∀ x y (v : Fin n) → PC.transpose x y v ≡ PC.transpose y x v
    transpose-sym x y v =
      [ (λ (p , q) → trans q (sym (trans (cong (PC.transpose y x) p) (PC.transpose[i,j,j]≡i y x))))
      , [ (λ (p , q) → trans q (sym (trans (cong (PC.transpose y x) p) (PC.transpose[i,j,i]≡j y x))))
        , (λ (p , q , s) → trans s (sym (Swap.T-other {ℓ} y x q p))) ]′ ]′ (Swap.T-case {ℓ} x y v)

  -- the tabloids in the support of (x y)·e_t, for an inversion x, y between two columns
  swap-support : ∀ x y → κ x < κ y → y Fin.< x → ∀ r →
    coef pos (r ∘ PC.transpose x y) ≢ + 0 → r ◁ rowOf pos
  swap-support x y left y<x r nz = go (coef-support pos (r ∘ PC.transpose x y) nz)
    where
    T = PC.transpose x y
    go : (∃ λ (s : Fin n → Fin n) → (∀ v w → s v ≡ s w → v ≡ w) × (∀ v → κ (s v) ≡ κ v) ×
            (∀ v → r (T v) ≡ rowOf pos (s v))) → r ◁ rowOf pos
    go (s , s-injective , s-columns , s-rows) =
      swap-below pos F antitone columns rows x y left y<x r r-injective
      where
      invol : ∀ v → T (T v) ≡ v
      invol = Swap.T-invol {ℓ} x y
      at-r : ∀ v → r v ≡ rowOf pos (s (T v))
      at-r v = trans (cong r (sym (invol v))) (s-rows (T v))
      r-injective : ∀ v w → κ (T v) ≡ κ (T w) → r v ≡ r w → v ≡ w
      r-injective v w same eq =
        trans (sym (invol v)) (trans (cong T (s-injective (T v) (T w) (injective cells))) (invol w))
        where
        cells : pos (s (T v)) ≡ pos (s (T w))
        cells = cong₂ _,_ (trans (sym (at-r v)) (trans eq (at-r w)))
          (trans (s-columns (T v)) (trans same (sym (s-columns (T w)))))

  module _ (m : Fin n) where
    private
      -- the entries above m in its column
      column? : ∀ x → Dec (κ x ≡ κ m)
      column? x = κ x ℕP.≟ κ m

      above? : ∀ x → Dec (κ x ≡ κ m × x Fin.< m)
      above? x = column? x ×? (x <? m)

      above-count : # above? ≡ row m
      above-count = trans (#-cong above? (below? column? row (row m))
          (λ x (p , lt) → p , columns x m p lt)
          (λ x (p , lt) → p , back x p lt (ℕP.<-cmp (toℕ x) (toℕ m))))
        (ℕP.≤-antisym
          (#-upper column? row (λ v w p q e → injective (cong₂ _,_ (toℕ-injective e) (trans p (sym q)))) (row m))
          (#-lower column? row (row m) (λ j lt → filled (κ m) j (ℕP.<-trans lt (bounded m)))))
        where
        back : ∀ x → κ x ≡ κ m → row x < row m → Tri (toℕ x < toℕ m) (toℕ x ≡ toℕ m) (toℕ m < toℕ x) → x Fin.< m
        back x p lt (tri< l _ _) = l
        back x p lt (tri≈ _ e _) = ⊥-elim (ℕP.<-irrefl (cong row (toℕ-injective e)) lt)
        back x p lt (tri> _ _ g) = ⊥-elim (ℕP.<-asym lt (columns m x (sym p) g))

    module _ (r : Tabloid ℓ n) where
      private
        q : ℤ
        q = coef pos r

        f : Fin n → ℤ
        f x = coef pos (r ∘ PC.transpose x m)

        -- x is larger than m and to its left, or smaller than m and to its right
        Inversion : Fin n → Set
        Inversion x = (κ x < κ m × m Fin.< x) ⊎ (κ m < κ x × x Fin.< m)

        left-sum : Z.sum (λ x → when (κ x ℕP.<? κ m) (f x)) ≡ + κ m ℤ.* q
        left-sum = sum-guard-fibres κ f q (κ m) (λ j lt →
          box-exchange pos F j m (λ e → ℕP.<-irrefl (sym e) lt) (antitone (ℕP.<⇒≤ lt)) r)

        above-sum : Z.sum (λ x → when (above? x) (- q)) ≡ + row m ℤ.* (- q)
        above-sum = trans (sum-guard-constant above? (- q)) (cong (λ k → + k ℤ.* (- q)) above-count)

        arithmetic : + κ m ℤ.* q ℤ.+ + row m ℤ.* (- q) ≡ content pos m ℤ.* q
        arithmetic = trans (cong (λ z → + κ m ℤ.* q ℤ.+ z)
            (trans (sym (ZP.neg-distribʳ-* (+ row m) q)) (ZP.neg-distribˡ-* (+ row m) q)))
          (sym (ZP.*-distribʳ-+ q (+ κ m) (- (+ row m))))

      content-identity : (∀ x → Inversion x → f x ≡ + 0) →
        Z.sum (λ x → when (x <? m) (f x)) ≡ content pos m ℤ.* q
      content-identity vanish =
        trans (Z.sum-cong-≗ (λ x → point x (x <? m) (κ x ℕP.<? κ m) (column? x)))
          (trans (Z.∑-distrib-+ (λ x → when (κ x ℕP.<? κ m) (f x)) (λ x → when (above? x) (- q)))
            (trans (cong₂ ℤ._+_ left-sum above-sum) arithmetic))
        where
        point : ∀ x (a : Dec (x Fin.< m)) (b : Dec (κ x < κ m)) (c : Dec (κ x ≡ κ m)) →
          when a (f x) ≡ when b (f x) ℤ.+ when (c ×? a) (- q)
        point x _       (yes b) (yes c) = ⊥-elim (ℕP.<-irrefl c b)
        point x (yes a) (yes b) (no _)  = sym (ZP.+-identityʳ (f x))
        point x (no ¬a) (yes b) (no ¬c) = sym (trans (ZP.+-identityʳ (f x)) (vanish x (inj₁ (b , larger))))
          where
          larger : m Fin.< x
          larger = ℕP.≤∧≢⇒< (ℕP.≮⇒≥ ¬a) (λ e → ¬c (cong κ (sym (toℕ-injective e))))
        point x (yes a) (no _)  (yes c) =
          trans (coef-swap pos x m (<⇒≢ a) c r) (sym (ZP.+-identityˡ (- q)))
        point x (no _)  (no _)  (yes c) = refl
        point x (yes a) (no ¬b) (no ¬c) =
          vanish x (inj₂ (ℕP.≤∧≢⇒< (ℕP.≮⇒≥ ¬b) (¬c ∘ sym) , a))
        point x (no _)  (no _)  (no _)  = refl

      -- X_m e_t = c_m(t) e_t + (tabloids strictly below {t})
      content-support : Z.sum (λ x → when (x <? m) (f x)) ≢ content pos m ℤ.* q → r ◁ rowOf pos
      content-support h = go (any? (λ x → inversion? x ×? ¬? (f x ZP.≟ + 0)))
        where
        inversion? : ∀ x → Dec (Inversion x)
        inversion? x = ((κ x ℕP.<? κ m) ×? (m <? x)) ⊎? ((κ m ℕP.<? κ x) ×? (x <? m))

        go : Dec (∃ λ x → Inversion x × f x ≢ + 0) → r ◁ rowOf pos
        go (yes (x , inj₁ (left , lt) , nz))  = swap-support x m left lt r nz
        go (yes (x , inj₂ (right , lt) , nz)) = swap-support m x right lt r
          (λ z → nz (trans (coef-cong pos (λ v → cong r (transpose-sym x m v))) z))
        go (no none) = ⊥-elim (h (content-identity (λ x i → zero-at x i (f x ZP.≟ + 0))))
          where
          zero-at : ∀ x → Inversion x → Dec (f x ≡ + 0) → f x ≡ + 0
          zero-at x i (yes z) = z
          zero-at x i (no nz) = ⊥-elim (none (x , i , nz))
