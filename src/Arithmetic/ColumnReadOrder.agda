{-# OPTIONS --safe --without-K #-}

-- The order for straightening polytabloids, and the shape of the straightening step.
--
-- A tableau of a shape with n cells is the word of its entries in reading order: columns left
-- to right, each column bottom up.  `cell i` is the (column, row from the top) of reading
-- position i.  The strict order ≺ is the lexicographic order on words.  It is well founded
-- because words have fixed length n over the finite ordered set Fin n.
--
-- ColumnStandard: entries increase down each column.  RowStandard: entries increase along
-- each row.  Standard is both (James, LNM 682, Def. 8.1 up to transposition conventions).
--
-- Straightening (James LNM 682, Thm 8.4): `StraightenStep` says that every column-standard,
-- non-standard t has a Garnir expansion e t = Σ cₖ e tₖ over column-standard tₖ ≺ t.  The
-- construction of this expansion is not proved here: it is a hypothesis.  Given it,
-- `straighten-colstd` follows from `Arithmetic.StraighteningTermination.straighten`.
-- `examples/python/straighten_check.py` checks the order on small shapes.

module Arithmetic.ColumnReadOrder where

open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; _<_; splitAt; toℕ)
open import Data.Fin.Induction using () renaming (<-wellFounded to Fin-wf)
open import Data.Fin.Properties using (_≟_; all?) renaming (_<?_ to _<F?_)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; map₁)
open import Data.Product.Relation.Binary.Lex.Strict using (×-Lex; ×-wellFounded)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Induction.WellFounded using (WellFounded; Acc; acc)
import Induction.WellFounded as WF
import Relation.Binary.Construct.On as On
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (Dec; yes; no; _×?_; _→?_)
open import Relation.Nullary.Negation.Core using (¬_)

open import Arithmetic.StraighteningTermination using (ZModule; Straight; Step; straighten)

------------------------------------------------------------------------
-- Shapes: columns lengths; cells in reading order

Shape : Set
Shape = List ℕ

size : Shape → ℕ
size [] = 0
size (h ∷ cs) = h + size cs

-- (column, row from the top) of the cell at reading position i
cell : (cs : Shape) → Fin (size cs) → ℕ × ℕ
cell [] ()
cell (h ∷ cs) i = [ left , right ] (splitAt h i)
  where
    left : Fin h → ℕ × ℕ
    left k = 0 , (h ∸ suc (toℕ k))
    right : Fin (size cs) → ℕ × ℕ
    right j = map₁ suc (cell cs j)

------------------------------------------------------------------------
-- Lexicographic order on fixed-length words

module Lex (n : ℕ) where

  _<V_ : ∀ {m} → Vec (Fin n) m → Vec (Fin n) m → Set
  _<V_ {zero} [] [] = ⊥
  _<V_ {suc m} (x ∷ xs) (y ∷ ys) = x < y ⊎ (x ≡ y × xs <V ys)

  wf-<V : ∀ m → WellFounded (_<V_ {m})
  wf-<V zero [] = acc λ { {[]} () }
  wf-<V (suc m) = WF.Subrelation.wellFounded sub (On.wellFounded toPair (×-wellFounded Fin-wf (wf-<V m)))
    where
      toPair : Vec (Fin n) (suc m) → Fin n × Vec (Fin n) m
      toPair (x ∷ xs) = x , xs
      sub : ∀ {u v} → u <V v → ×-Lex _≡_ _<_ (_<V_ {m}) (toPair u) (toPair v)
      sub {x ∷ xs} {y ∷ ys} p = p

------------------------------------------------------------------------
-- Tableaux of a shape with cells `cell : Fin n → ℕ × ℕ`

module Tableaux {n : ℕ} (cell : Fin n → ℕ × ℕ) where
  open Lex n

  col row : Fin n → ℕ
  col i = proj₁ (cell i)
  row i = proj₂ (cell i)

  -- entries in reading order, pairwise distinct
  record Tableau : Set where
    constructor tableau
    field
      word     : Vec (Fin n) n
      distinct : ∀ i j → lookup word i ≡ lookup word j → i ≡ j

  open Tableau public

  entry : Tableau → Fin n → Fin n
  entry t = lookup (word t)

  -- t ≺ s : the word of t is lexicographically below the word of s
  _≺T_ : Tableau → Tableau → Set
  t ≺T s = word t <V word s

  wf-colread : WellFounded _≺T_
  wf-colread = On.wellFounded word (wf-<V n)

  ColumnStandard RowStandard Standard : Tableau → Set
  ColumnStandard t = ∀ i j → col i ≡ col j → row i <ℕ row j → entry t i < entry t j
  RowStandard t    = ∀ i j → row i ≡ row j → col i <ℕ col j → entry t i < entry t j
  Standard t       = ColumnStandard t × RowStandard t

  private
    pair? : ∀ (P : Fin n → Fin n → Set) → (∀ i j → Dec (P i j)) → Dec (∀ i j → P i j)
    pair? P d = all? (λ i → all? (λ j → d i j))

  ColumnStandard? : ∀ t → Dec (ColumnStandard t)
  ColumnStandard? t = pair? _ λ i j →
    (col i ℕ.≟ col j) →? ((row i ℕ.<? row j) →? (entry t i <F? entry t j))
    where import Data.Nat.Properties as ℕ

  RowStandard? : ∀ t → Dec (RowStandard t)
  RowStandard? t = pair? _ λ i j →
    (row i ℕ.≟ row j) →? ((col i ℕ.<? col j) →? (entry t i <F? entry t j))
    where import Data.Nat.Properties as ℕ

  Standard? : ∀ t → Dec (Standard t)
  Standard? t = ColumnStandard? t ×? RowStandard? t

  -- column-standard tableaux, ordered by ≺T
  CT : Set
  CT = Σ Tableau ColumnStandard

  _≺_ : CT → CT → Set
  u ≺ t = proj₁ u ≺T proj₁ t

  wf-≺ : WellFounded _≺_
  wf-≺ = On.wellFounded proj₁ wf-colread

  -- The Garnir expansion at the first row descent of a column-standard non-standard t:
  -- e t = Σ cₖ e tₖ with tₖ column-standard and tₖ ≺ t.  Exactly the `Step` of
  -- Arithmetic.StraighteningTermination, for the family e on column-standard tableaux.
  StraightenStep : (M : ZModule) → (Tableau → ZModule.V M) → Set
  StraightenStep M e =
    ∀ (t : CT) → ¬ Standard (proj₁ t) →
    Step M {CT} (λ s → e (proj₁ s)) (λ s → Standard (proj₁ s)) _≺_ t

  -- Every column-standard e t is a ℤ-combination of standard e s.
  straighten-colstd : (M : ZModule) (e : Tableau → ZModule.V M) → StraightenStep M e →
    ∀ t → Straight M {CT} (λ s → e (proj₁ s)) (λ s → Standard (proj₁ s)) _≺_ t
  straighten-colstd M e garnir =
    straighten M {CT} (λ s → e (proj₁ s)) (λ s → Standard (proj₁ s)) _≺_ wf-≺ total
    where
      total : ∀ t → Standard (proj₁ t) ⊎ Step M {CT} (λ s → e (proj₁ s)) (λ s → Standard (proj₁ s)) _≺_ t
      total t = split (Standard? (proj₁ t))
        where
          split : Dec (Standard (proj₁ t)) → _
          split (yes st) = inj₁ st
          split (no ns)  = inj₂ (garnir t ns)
