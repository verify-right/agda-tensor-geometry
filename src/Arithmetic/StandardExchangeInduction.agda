{-# OPTIONS --safe --without-K #-}

-- Every standard tableau of partition shape is reached from the column-filled one by exchanges of consecutive entries.
--
-- Write y = x + 1.  A tableau is column-filled if its entries 0, 1, 2, … fill the columns from left to right
-- (`ColumnFilled`: the column of x + 1 is never left of the column of x).  Results:
--   * `exchange-exists`: if y is in a column left of x in a standard tableau t, then y is in a lower row, and
--     exchanging x and y gives a standard tableau;
--   * `exchange-below`: the tabloid of the new tableau is strictly below {t} in the dominance order;
--   * `columnFilled-unique`: there is at most one column-filled standard tableau;
--   * `exchange-induction`: a property that holds for column-filled tableaux and passes from the exchanged tableau to t
--     holds for every standard tableau;
--   * `columnFilled-minimal`: no standard tableau has a tabloid strictly below that of the column-filled one.
--
-- Uniqueness: in a column-filled standard tableau, entries increase along the order "column, then row" of the
-- cells.  So the map from the entries of one such tableau to those of another is increasing, hence the identity.
--
-- References: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682 (1978), §3 and Lemma 8.3;
-- A. Okounkov, A. Vershik, Selecta Math. 2 (1996), 581-605, §6, https://arxiv.org/abs/math/0503040.

module Arithmetic.StandardExchangeInduction where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base as Fin using (Fin; toℕ)
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Nat.Base using (suc; _≤_; z≤n) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (lookup; map)
open import Data.Vec.Properties using (lookup-map)
open import Function.Base using (_∘_)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_)

open import Arithmetic.AdjacentSwap using (swap; swap-cases; swap-mono; Cases)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.IncreasingFinIdentity using (increasing-identity)
open import Arithmetic.PolytabloidContentTriangular using (tabloidOf)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound)
open import Arithmetic.SeminormalBasis using (dimension; tableauAt; cellAt; cells-injective; index; index-cell)
open import Arithmetic.SeminormalMatrix using (ExchangedAt)
open import Arithmetic.SeminormalSpan using (StandardCT)
open import Arithmetic.StandardConsecutiveEntries using (north-west)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.TabloidDominance using (Tabloid; _◁_; ◁-cong; ◁-irrefl; ◁-trans)
open import Arithmetic.TabloidDominanceGeneral using (module Swap)
open import Arithmetic.TabloidDominanceWellFounded using (◁-wellFounded)

-- the transposition of x and x + 1 keeps the order of every other pair
transpose-mono : ∀ {n} {x y : Fin n} → toℕ y ≡ suc (toℕ x) → ∀ {a b} → a Fin.< b → ¬ (a ≡ x × b ≡ y) →
  PC.transpose x y a Fin.< PC.transpose x y b
transpose-mono {n} {x} {y} xy {a} {b} a<b other =
  subst₂ Fin._<_ (agree a (swap-cases x y y≢x a)) (agree b (swap-cases x y y≢x b)) (swap-mono xy a<b other)
  where
  y≢x : y ≢ x
  y≢x e = ℕP.<-irrefl (sym (cong toℕ e)) (subst (toℕ x <ℕ_) (sym xy) (ℕP.n<1+n (toℕ x)))

  agree : ∀ z → Cases x y z → swap x y z ≡ PC.transpose x y z
  agree z (inj₁ (e , s)) = trans s (sym (trans (cong (PC.transpose x y) e) (PC.transpose[i,j,i]≡j x y)))
  agree z (inj₂ (inj₁ (e , s))) = trans s (sym (trans (cong (PC.transpose x y) e) (PC.transpose[i,j,j]≡i x y)))
  agree z (inj₂ (inj₂ (z≢x , z≢y , s))) = trans s (sym (Swap.T-other {n} {n} x y z≢x z≢y))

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

    T[_] : Fin N → Tableau
    T[ i ] = proj₁ (proj₁ (tableauAt cs P i))

    standard : ∀ i → Standard T[ i ]
    standard i = proj₂ (tableauAt cs P i)

    entry-at : ∀ i x → entry T[ i ] (at i x) ≡ x
    entry-at i = TPB.at-entry (cell cs) rowBound (cell-inj cs) T[ i ]

    at-entry′ : ∀ i a → at i (entry T[ i ] a) ≡ a
    at-entry′ i a = TPB.at-unique (cell cs) rowBound (cell-inj cs) T[ i ] a (entry T[ i ] a) refl

    [_] : Fin N → Tabloid ℓ n
    [ i ] = tabloidOf cs P (proj₁ (tableauAt cs P i))

    tabloid-row : ∀ i z → toℕ ([ i ] z) ≡ row (at i z)
    tabloid-row i z = FinP.toℕ-fromℕ< (rowBound (at i z))

    north-west-at : ∀ i x y → row (at i x) ≤ row (at i y) → col (at i x) ≤ col (at i y) → x ≢ y → x Fin.< y
    north-west-at i x y r c ne = subst₂ Fin._<_ (entry-at i x) (entry-at i y)
      (north-west cs rowBound T[ i ] (standard i) (at i x) (at i y) r c
        (λ e → ne (trans (sym (entry-at i x)) (trans (cong (entry T[ i ]) e) (entry-at i y)))))

  -- the column of x + 1 is never left of the column of x
  ColumnFilled : Fin N → Set
  ColumnFilled i = ∀ x y → toℕ y ≡ suc (toℕ x) → col (cellAt cs P i x) ≤ col (cellAt cs P i y)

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

    -- y left of x is lower than x
    left-lower : ∀ i → col (cellAt cs P i y) <ℕ col (cellAt cs P i x) → row (cellAt cs P i x) <ℕ row (cellAt cs P i y)
    left-lower i left = ℕP.≰⇒> (λ r → ℕP.<-asym x<y
      (north-west-at i y x r (ℕP.<⇒≤ left) (λ e → FinP.<⇒≢ x<y (sym e))))

    exchange-exists : ∀ i → col (cellAt cs P i y) <ℕ col (cellAt cs P i x) → ∃ λ j → ExchangedAt cs P xy i j
    exchange-exists i left = index cs P s , exchanged
      where
      t : Tableau
      t = T[ i ]

      value : ∀ a → lookup (map T (word t)) a ≡ T (entry t a)
      value a = lookup-map a T (word t)

      u : Tableau
      u = tableau (map T (word t)) (λ a b e → distinct t a b
        (Swap.T-inj {n} {n} x y (trans (sym (value a)) (trans e (value b)))))

      keep : ∀ a b → entry t a Fin.< entry t b → ¬ (entry t a ≡ x × entry t b ≡ y) → entry u a Fin.< entry u b
      keep a b lt other = subst₂ Fin._<_ (sym (value a)) (sym (value b)) (transpose-mono xy lt other)

      cell-x : ∀ {a} → entry t a ≡ x → at i x ≡ a
      cell-x e = trans (cong (at i) (sym e)) (at-entry′ i _)

      cell-y : ∀ {a} → entry t a ≡ y → at i y ≡ a
      cell-y e = trans (cong (at i) (sym e)) (at-entry′ i _)

      columns : ColumnStandard u
      columns a b c r = keep a b (proj₁ (standard i) a b c r)
        (λ (p , q) → ℕP.<-irrefl (trans (cong col (cell-y q)) (trans (sym c) (cong col (sym (cell-x p))))) left)

      rows : RowStandard u
      rows a b r c = keep a b (proj₂ (standard i) a b r c)
        (λ (p , q) → ℕP.<-irrefl (trans (cong row (cell-x p)) (trans r (cong row (sym (cell-y q))))) (left-lower i left))

      s : StandardCT cs P
      s = (u , columns) , (columns , rows)

      exchanged : ExchangedAt cs P xy i (index cs P s)
      exchanged z = trans (index-cell cs P s z)
        (TPB.at-unique (cell cs) rowBound (cell-inj cs) u (at i (T z)) z
          (trans (value (at i (T z))) (trans (cong T (entry-at i (T z))) (TT z))))

    exchange-below : ∀ i j → ExchangedAt cs P xy i j → row (cellAt cs P i x) <ℕ row (cellAt cs P i y) →
      tabloidOf cs P (proj₁ (tableauAt cs P j)) ◁ tabloidOf cs P (proj₁ (tableauAt cs P i))
    exchange-below i j ex lower = ◁-cong (λ _ → refl) back
      (Swap.swap-◁ {ℓ} {n} x y [ j ] x<y (subst₂ _<ℕ_ (sym at-y) (sym at-x) lower))
      where
      at-x : toℕ ([ j ] x) ≡ row (at i y)
      at-x = trans (tabloid-row j x) (cong row (trans (ex x) (cong (at i) Tx)))
      at-y : toℕ ([ j ] y) ≡ row (at i x)
      at-y = trans (tabloid-row j y) (cong row (trans (ex y) (cong (at i) Ty)))
      back : ∀ z → [ j ] (T z) ≡ [ i ] z
      back z = FinP.toℕ-injective (trans (tabloid-row j (T z))
        (trans (cong row (trans (ex (T z)) (cong (at i) (TT z)))) (sym (tabloid-row i z))))

  ----------------------------------------------------------------------
  -- Uniqueness

  -- the columns weakly increase along the entries
  columnFilled-mono : ∀ c → ColumnFilled c → ∀ x y → x Fin.≤ y → col (cellAt cs P c x) ≤ col (cellAt cs P c y)
  columnFilled-mono c filled x y = steps (toℕ y) y refl
    where
    steps : ∀ k y → toℕ y ≡ k → toℕ x ≤ toℕ y → col (at c x) ≤ col (at c y)
    steps k y e x≤y = go k e (x FinP.≟ y)
      where
      go : ∀ k → toℕ y ≡ k → Dec (x ≡ y) → col (at c x) ≤ col (at c y)
      go _       _ (yes refl) = ℕP.≤-refl
      go 0       e (no ne) = ⊥-elim (ne (FinP.toℕ-injective (ℕP.≤-antisym x≤y (subst (_≤ toℕ x) (sym e) z≤n))))
      go (suc k) e (no ne) = ℕP.≤-trans (steps k y′ back x≤y′) (filled y′ y (trans e (cong suc (sym back))))
        where
        k<n : k <ℕ n
        k<n = ℕP.<-trans (ℕP.n<1+n k) (subst (_<ℕ n) e (FinP.toℕ<n y))
        y′ : Fin n
        y′ = Fin.fromℕ< k<n
        back : toℕ y′ ≡ k
        back = FinP.toℕ-fromℕ< k<n
        x≤y′ : toℕ x ≤ toℕ y′
        x≤y′ = subst (toℕ x ≤_) (sym back) (ℕP.≤-pred (subst (toℕ x <ℕ_) e
          (ℕP.≤∧≢⇒< x≤y (ne ∘ FinP.toℕ-injective))))

  columnFilled-unique : ∀ i j → ColumnFilled i → ColumnFilled j → i ≡ j
  columnFilled-unique i j fi fj = cells-injective cs P i j (λ x →
    trans (sym (at-entry′ j (at i x))) (cong (at j) (increasing-identity f increasing x)))
    where
    f : Fin n → Fin n
    f x = entry T[ j ] (at i x)

    -- smaller column first
    by-column : ∀ a b → col a <ℕ col b → entry T[ j ] a Fin.< entry T[ j ] b
    by-column a b lt = ℕP.≰⇒> (λ le → ℕP.<⇒≱ lt
      (subst₂ (λ p q → col p ≤ col q) (at-entry′ j b) (at-entry′ j a) (columnFilled-mono j fj _ _ le)))

    increasing : ∀ x y → toℕ y ≡ suc (toℕ x) → f x Fin.< f y
    increasing x y xy = go (ℕP.m≤n⇒m<n∨m≡n (fi x y xy))
      where
      x<y : x Fin.< y
      x<y = subst (toℕ x <ℕ_) (sym xy) (ℕP.n<1+n (toℕ x))
      go : col (at i x) <ℕ col (at i y) ⊎ col (at i x) ≡ col (at i y) → f x Fin.< f y
      go (inj₁ lt) = by-column (at i x) (at i y) lt
      go (inj₂ e)  = proj₁ (standard j) (at i x) (at i y) e (ℕP.≰⇒> (λ r → ℕP.<-asym x<y
        (north-west-at i y x r (ℕP.≤-reflexive (sym e)) (λ q → FinP.<⇒≢ x<y (sym q)))))

  ----------------------------------------------------------------------
  -- Induction

  private
    Descent : Fin N → Set
    Descent i = ∃ λ x → ∃ λ y → toℕ y ≡ suc (toℕ x) × col (at i y) <ℕ col (at i x)

    descent? : ∀ i → Dec (Descent i)
    descent? i = FinP.any? (λ x → FinP.any? (λ y →
      (toℕ y ℕP.≟ suc (toℕ x)) ×? (col (at i y) ℕP.<? col (at i x))))

  exchange-induction : (Q : Fin N → Set) → (∀ i → ColumnFilled i → Q i) →
    (∀ i j {x y} (xy : toℕ y ≡ suc (toℕ x)) → ExchangedAt cs P xy i j →
      row (cellAt cs P i x) <ℕ row (cellAt cs P i y) → col (cellAt cs P i y) <ℕ col (cellAt cs P i x) → Q j → Q i) →
    ∀ i → Q i
  exchange-induction Q base step i = go i (◁-wellFounded [ i ])
    where
    go : ∀ i → Acc _◁_ [ i ] → Q i
    go i (acc rec) = decide (descent? i)
      where
      decide : Dec (Descent i) → Q i
      decide (no none) = base i (λ x y xy → ℕP.≮⇒≥ (λ lt → none (x , y , xy , lt)))
      decide (yes (x , y , xy , left)) = through (exchange-exists xy i left)
        where
        through : (∃ λ j → ExchangedAt cs P xy i j) → Q i
        through (j , ex) = step i j xy ex (left-lower xy i left) left
          (go j (rec (exchange-below xy i j ex (left-lower xy i left))))

  -- a shape with a standard tableau has a column-filled one
  columnFilled-exists : Fin N → ∃ ColumnFilled
  columnFilled-exists = exchange-induction (λ _ → ∃ ColumnFilled) (λ i f → i , f) (λ _ _ _ _ _ _ h → h)

  columnFilled-minimal : ∀ c → ColumnFilled c → ∀ i →
    ¬ (tabloidOf cs P (proj₁ (tableauAt cs P i)) ◁ tabloidOf cs P (proj₁ (tableauAt cs P c)))
  columnFilled-minimal c fc = exchange-induction (λ i → ¬ ([ i ] ◁ [ c ]))
    (λ i fi → subst (λ k → ¬ ([ k ] ◁ [ c ])) (columnFilled-unique c i fc fi) ◁-irrefl)
    (λ i j xy ex lower _ h below → h (◁-trans (exchange-below xy i j ex lower) below))
