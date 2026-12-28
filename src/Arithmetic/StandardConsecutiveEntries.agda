{-# OPTIONS --safe --without-K #-}

-- The cells of two consecutive entries of a standard tableau.
--
-- Let t be a standard tableau of partition shape and y = x + 1 entries.  Results:
--   * `row-adjacent`, `column-adjacent`: if x and y are in one row (one column), the cell of y is the
--     right (lower) neighbour of the cell of x;
--   * `exchange`: if they are in different rows and different columns, exchanging x and y in t gives
--     a standard tableau;
--   * `contents-distinct`: x and y have different contents (content = column − row);
--   * `no-content-right`, `no-content-below`: if s is standard and the entries below x have the same
--     contents in s and in t, then the content of x in s is not the content of the right or of the lower
--     neighbour of the cell of x in t.
--
-- Proof.  Entries increase from a cell to every cell weakly to the right and weakly below
-- (`north-west`), and no entry lies strictly between x and y.  For the last statement, the entries below x
-- occupy the same cells in s and t.  If the cells of x differ, neither is weakly north-west of the other,
-- so one is strictly north-east of the other and their contents differ by at least 2.
--
-- References: A. Okounkov, A. Vershik, A new approach to representation theory of symmetric groups,
-- Selecta Math. 2 (1996), 581-605, §5; G. D. James, The Representation Theory of the Symmetric Groups,
-- LNM 682 (1978), §25.

module Arithmetic.StandardConsecutiveEntries where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as Fin
open import Data.Fin.Induction using (<-wellFounded)
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (+_)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; _<_; _∸_; s≤s⁻¹)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Vec.Base using (lookup)
import Data.Vec.Properties as VecP
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no)

open import Arithmetic.AdjacentSwap using (swap; swap-mono; swap-x; swap-y; swap-other)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.ContentSeparation using (difference)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound; cellAt; cell-cellAt)
open import Arithmetic.SignedPermutationAction using (transposition)
open import Arithmetic.StandardContentInjective using (cellContent)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.TabloidDominanceGeneral using (module Swap)

private
  -- no entry lies strictly between consecutive entries
  no-between : ∀ {n} {x y z : Fin n} → toℕ y ≡ suc (toℕ x) → x Fin.< z → z Fin.< y → ⊥
  no-between {z = z} xy x<z z<y = ℕP.<⇒≱ x<z (s≤s⁻¹ (subst (toℕ z <_) xy z<y))

module _ (cs : Shape) {ℓ : ℕ} (rowBound : ∀ i → proj₂ (cell cs i) < ℓ) where
  open Tableaux (cell cs)

  private
    n = size cs

    at : Tableau → Fin n → Fin n
    at = TPB.at (cell cs) rowBound (cell-inj cs)

    at-entry : ∀ t x → entry t (at t x) ≡ x
    at-entry = TPB.at-entry (cell cs) rowBound (cell-inj cs)

    at-unique : ∀ t i x → entry t i ≡ x → at t x ≡ i
    at-unique = TPB.at-unique (cell cs) rowBound (cell-inj cs)

    at-injective : ∀ t {x y} → at t x ≡ at t y → x ≡ y
    at-injective t {x} {y} e = trans (sym (at-entry t x)) (trans (cong (entry t) e) (at-entry t y))

  ----------------------------------------------------------------------
  -- Entries increase to the right and down

  private
    -- the entry of the cell (c, r) lies strictly between those of i and j
    Between : Tableau → Fin n → Fin n → Set
    Between t i j = ∃ λ k → entry t i Fin.< entry t k × entry t k Fin.< entry t j

    corner : ∀ t → Standard t → ∀ i j → row i < row j → col i < col j → Between t i j
    corner t (columns , rows) i j r<r′ c<c′ = k ,
      rows i k (sym row-k) (subst (col i <_) (sym col-k) c<c′) ,
      columns k j col-k (subst (_< row j) (sym row-k) r<r′)
      where
      inside : row i < colLen cs (col j)
      inside = ℕP.<-trans r<r′ (cell-bound cs j)
      k : Fin n
      k = cellAt cs (col j) (row i) inside
      col-k : col k ≡ col j
      col-k = cong proj₁ (cell-cellAt cs (col j) (row i) inside)
      row-k : row k ≡ row i
      row-k = cong proj₂ (cell-cellAt cs (col j) (row i) inside)

  north-west : ∀ t → Standard t → ∀ i j → row i ≤ row j → col i ≤ col j → i ≢ j → entry t i Fin.< entry t j
  north-west t st i j r≤r′ c≤c′ ne = go (ℕP.m≤n⇒m<n∨m≡n r≤r′) (ℕP.m≤n⇒m<n∨m≡n c≤c′)
    where
    go : row i < row j ⊎ row i ≡ row j → col i < col j ⊎ col i ≡ col j → entry t i Fin.< entry t j
    go (inj₁ r) (inj₁ c) = through (corner t st i j r c)
      where
      through : Between t i j → entry t i Fin.< entry t j
      through (k , p , q) = FinP.<-trans p q
    go (inj₁ r) (inj₂ c) = proj₁ st i j c r
    go (inj₂ r) (inj₁ c) = proj₂ st i j r c
    go (inj₂ r) (inj₂ c) = ⊥-elim (ne (cell-inj cs (cong₂ _,_ c r)))

  private
    north-west-at : ∀ t → Standard t → ∀ x y → row (at t x) ≤ row (at t y) → col (at t x) ≤ col (at t y) →
      x ≢ y → x Fin.< y
    north-west-at t st x y r c ne = subst₂ Fin._<_ (at-entry t x) (at-entry t y)
      (north-west t st (at t x) (at t y) r c (λ e → ne (at-injective t e)))

    between-at : ∀ t x y → Between t (at t x) (at t y) → ∃ λ z → x Fin.< z × z Fin.< y
    between-at t x y (k , p , q) =
      entry t k , subst (Fin._< entry t k) (at-entry t x) p , subst (entry t k Fin.<_) (at-entry t y) q

  ----------------------------------------------------------------------
  -- Tableaux that agree below x

  private
    module _ (s t : Tableau) (st : Standard t) (x : Fin n) (agree : ∀ z → z Fin.< x → at s z ≡ at t z) where

      -- the cell of x in s is not strictly north-west of the cell of x in t
      comparable : row (at s x) ≤ row (at t x) → col (at s x) ≤ col (at t x) → at s x ≡ at t x
      comparable r c = go (at s x FinP.≟ at t x)
        where
        go : Dec (at s x ≡ at t x) → at s x ≡ at t x
        go (yes e) = e
        go (no ne) = ⊥-elim (FinP.<-irrefl z≡x z<x)
          where
          z : Fin n
          z = entry t (at s x)
          z<x : z Fin.< x
          z<x = subst (z Fin.<_) (at-entry t x) (north-west t st (at s x) (at t x) r c ne)
          z≡x : z ≡ x
          z≡x = at-injective s (trans (agree z z<x) (at-unique t (at s x) z refl))

    module _ (s t : Tableau) (ss : Standard s) (st : Standard t) (x : Fin n) where

      -- equal contents of the entries below x give equal cells
      agree-below : (∀ z → z Fin.< x → cellContent cs rowBound s z ≡ cellContent cs rowBound t z) →
        ∀ z → z Fin.< x → at s z ≡ at t z
      agree-below same z z<x = go z (<-wellFounded z) z<x
        where
        go : ∀ z → Acc Fin._<_ z → z Fin.< x → at s z ≡ at t z
        go z (acc rs) z<x = [ up , down ]′ (ℕP.≤-total (row (at s z)) (row (at t z)))
          where
          ih : ∀ w → w Fin.< z → at s w ≡ at t w
          ih w w<z = go w (rs w<z) (FinP.<-trans w<z z<x)
          balance : col (at s z) + row (at t z) ≡ col (at t z) + row (at s z)
          balance = difference (col (at s z)) (row (at s z)) (col (at t z)) (row (at t z)) (same z z<x)
          up : row (at s z) ≤ row (at t z) → at s z ≡ at t z
          up r = comparable s t st z ih r (ℕP.+-cancelʳ-≤ (row (at s z)) (col (at s z)) (col (at t z))
            (ℕP.≤-trans (ℕP.+-monoʳ-≤ (col (at s z)) r) (ℕP.≤-reflexive balance)))
          down : row (at t z) ≤ row (at s z) → at s z ≡ at t z
          down r = sym (comparable t s ss z (λ w l → sym (ih w l)) r
            (ℕP.+-cancelʳ-≤ (row (at t z)) (col (at t z)) (col (at s z))
              (ℕP.≤-trans (ℕP.+-monoʳ-≤ (col (at t z)) r) (ℕP.≤-reflexive (sym balance)))))

      -- the contents of x do not differ by 1
      no-gap : (∀ z → z Fin.< x → at s z ≡ at t z) →
        col (at s x) + row (at t x) ≢ suc (col (at t x) + row (at s x))
      no-gap agree e = [ up , down ]′ (ℕP.≤-<-connex (row (at t x)) (row (at s x)))
        where
        same-cell : at s x ≡ at t x → ⊥
        same-cell p = ℕP.1+n≢n (trans (sym e) (cong₂ _+_ (cong col p) (cong row (sym p))))
        up : row (at t x) ≤ row (at s x) → ⊥
        up r = same-cell (sym (comparable t s ss x (λ z l → sym (agree z l)) r
          (ℕP.+-cancelʳ-≤ (row (at t x)) (col (at t x)) (col (at s x))
            (ℕP.≤-trans (ℕP.+-monoʳ-≤ (col (at t x)) r) (ℕP.≤-trans (ℕP.n≤1+n _) (ℕP.≤-reflexive (sym e)))))))
        down : row (at s x) < row (at t x) → ⊥
        down r = same-cell (comparable s t st x agree (ℕP.<⇒≤ r)
          (ℕP.+-cancelʳ-≤ (row (at t x)) (col (at s x)) (col (at t x))
            (ℕP.≤-trans (ℕP.≤-reflexive (trans e (sym (ℕP.+-suc (col (at t x)) (row (at s x))))))
              (ℕP.+-monoʳ-≤ (col (at t x)) r))))

  module _ (s t : Tableau) (ss : Standard s) (st : Standard t) (x : Fin n)
           (same : ∀ z → z Fin.< x → cellContent cs rowBound s z ≡ cellContent cs rowBound t z) where

    no-content-right : cellContent cs rowBound s x ≢ + suc (col (at t x)) ℤ.- + row (at t x)
    no-content-right e = no-gap s t ss st x (agree-below s t ss st x same)
      (difference (col (at s x)) (row (at s x)) (suc (col (at t x))) (row (at t x)) e)

    no-content-below : cellContent cs rowBound s x ≢ + col (at t x) ℤ.- + suc (row (at t x))
    no-content-below e = no-gap t s st ss x (λ z l → sym (agree-below s t ss st x same z l))
      (trans (sym (difference (col (at s x)) (row (at s x)) (col (at t x)) (suc (row (at t x))) e))
        (ℕP.+-suc (col (at s x)) (row (at t x))))

  ----------------------------------------------------------------------
  -- Consecutive entries

  module _ {x y : Fin n} (xy : toℕ y ≡ suc (toℕ x)) where
    private
      x<y : x Fin.< y
      x<y = subst (toℕ x <_) (sym xy) (ℕP.n<1+n (toℕ x))

      x≢y : x ≢ y
      x≢y = FinP.<⇒≢ x<y

    module _ (t : Tableau) (st : Standard t) where
      private
        i j : Fin n
        i = at t x
        j = at t y

        -- the cell of y is not weakly north-west of the cell of x
        not-before : row j ≤ row i → col j ≤ col i → ⊥
        not-before r c = FinP.<-asym x<y (north-west-at t st y x r c (λ e → x≢y (sym e)))

        none-between : Between t i j → ⊥
        none-between b = refute (between-at t x y b)
          where
          refute : (∃ λ z → x Fin.< z × z Fin.< y) → ⊥
          refute (z , p , q) = no-between xy p q

      column-adjacent : col i ≡ col j → row j ≡ suc (row i)
      column-adjacent c = go (ℕP.<-cmp (suc (row i)) (row j))
        where
        go : Tri (suc (row i) < row j) (suc (row i) ≡ row j) (row j < suc (row i)) → row j ≡ suc (row i)
        go (tri≈ _ e _)  = sym e
        go (tri> _ _ gt) = ⊥-elim (not-before (s≤s⁻¹ gt) (ℕP.≤-reflexive (sym c)))
        go (tri< lt _ _) = ⊥-elim (none-between (k ,
            proj₁ st i k (trans c (sym col-k)) (subst (row i <_) (sym row-k) (ℕP.n<1+n (row i))) ,
            proj₁ st k j col-k (subst (_< row j) (sym row-k) lt)))
          where
          inside : suc (row i) < colLen cs (col j)
          inside = ℕP.<-trans lt (cell-bound cs j)
          k : Fin n
          k = cellAt cs (col j) (suc (row i)) inside
          col-k : col k ≡ col j
          col-k = cong proj₁ (cell-cellAt cs (col j) (suc (row i)) inside)
          row-k : row k ≡ suc (row i)
          row-k = cong proj₂ (cell-cellAt cs (col j) (suc (row i)) inside)

      row-adjacent : Partition cs → row i ≡ row j → col j ≡ suc (col i)
      row-adjacent P r = go (ℕP.<-cmp (suc (col i)) (col j))
        where
        go : Tri (suc (col i) < col j) (suc (col i) ≡ col j) (col j < suc (col i)) → col j ≡ suc (col i)
        go (tri≈ _ e _)  = sym e
        go (tri> _ _ gt) = ⊥-elim (not-before (ℕP.≤-reflexive (sym r)) (s≤s⁻¹ gt))
        go (tri< lt _ _) = ⊥-elim (none-between (k ,
            proj₂ st i k (trans r (sym row-k)) (subst (col i <_) (sym col-k) (ℕP.n<1+n (col i))) ,
            proj₂ st k j row-k (subst (_< col j) (sym col-k) lt)))
          where
          inside : row j < colLen cs (suc (col i))
          inside = ℕP.<-≤-trans (cell-bound cs j)
            (subst (λ c → colLen cs c ≤ colLen cs (suc (col i))) (ℕP.m+[n∸m]≡n (ℕP.<⇒≤ lt))
              (colLen-mono cs P (suc (col i)) (col j ∸ suc (col i))))
          k : Fin n
          k = cellAt cs (suc (col i)) (row j) inside
          col-k : col k ≡ suc (col i)
          col-k = cong proj₁ (cell-cellAt cs (suc (col i)) (row j) inside)
          row-k : row k ≡ row j
          row-k = cong proj₂ (cell-cellAt cs (suc (col i)) (row j) inside)

      contents-distinct : cellContent cs rowBound t x ≢ cellContent cs rowBound t y
      contents-distinct e = go (ℕP.<-cmp (row i) (row j))
        where
        balance : col i + row j ≡ col j + row i
        balance = difference (col i) (row i) (col j) (row j) e
        go : Tri (row i < row j) (row i ≡ row j) (row j < row i) → ⊥
        go (tri< lt _ _) = none-between (corner t st i j lt
          (ℕP.+-cancelʳ-< (row i) (col i) (col j) (subst (col i + row i <_) balance (ℕP.+-monoʳ-< (col i) lt))))
        go (tri≈ _ r _)  = not-before (ℕP.≤-reflexive (sym r))
          (ℕP.≤-reflexive (ℕP.+-cancelʳ-≡ (row i) (col j) (col i)
            (trans (sym balance) (cong (λ z → col i + z) (sym r)))))
        go (tri> _ _ gt) = not-before (ℕP.<⇒≤ gt) (ℕP.<⇒≤
          (ℕP.+-cancelʳ-< (row j) (col j) (col i) (subst (col j + row j <_) (sym balance) (ℕP.+-monoʳ-< (col j) gt))))

      private
        transpose-swap : ∀ z → PC.transpose y x z ≡ swap x y z
        transpose-swap z = go (Swap.T-case {n} {n} y x z)
          where
          go : (z ≡ y × PC.transpose y x z ≡ x) ⊎ (z ≡ x × PC.transpose y x z ≡ y) ⊎
               (z ≢ y × z ≢ x × PC.transpose y x z ≡ z) → PC.transpose y x z ≡ swap x y z
          go (inj₁ (p , e))              = trans e (sym (trans (cong (swap x y) p) (swap-y xy)))
          go (inj₂ (inj₁ (p , e)))       = trans e (sym (trans (cong (swap x y) p) (swap-x xy)))
          go (inj₂ (inj₂ (ny , nx , e))) = trans e (sym (swap-other xy nx ny))

        σ = transposition y x (λ e → x≢y (sym e))

        u : Tableau
        u = TPB.act (cell cs) rowBound (cell-inj cs) σ t

        entry-u : ∀ k → entry u k ≡ swap x y (entry t k)
        entry-u k = trans (VecP.lookup∘tabulate (λ k → PC.transpose y x (entry t k)) k) (transpose-swap (entry t k))

        increasing : ∀ k l → entry t k Fin.< entry t l → (k ≡ i → l ≡ j → ⊥) → entry u k Fin.< entry u l
        increasing k l lt excluded = subst₂ Fin._<_ (sym (entry-u k)) (sym (entry-u l))
          (swap-mono xy lt (λ (p , q) → excluded (sym (at-unique t k x p)) (sym (at-unique t l y q))))

      -- the tableau with x and y exchanged
      exchange : row i ≢ row j → col i ≢ col j →
        ∃ λ u → Standard u × ∀ z → at u z ≡ at t (PC.transpose x y z)
      exchange nr nc = u ,
        ((λ k l c r → increasing k l (proj₁ st k l c r)
            (λ p q → nc (trans (cong col (sym p)) (trans c (cong col q))))) ,
         (λ k l r c → increasing k l (proj₂ st k l r c)
            (λ p q → nr (trans (cong row (sym p)) (trans r (cong row q)))))) ,
        TPB.at-act (cell cs) rowBound (cell-inj cs) σ t
