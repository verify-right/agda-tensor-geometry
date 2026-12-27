{-# OPTIONS --safe --without-K #-}

-- From a tableau (word of entries in reading order) to the position data used by the
-- tabloid layer (Arithmetic.GarnirTableau, Arithmetic.PolytabloidVector).
--
-- A Tableau of Arithmetic.ColumnReadOrder lists the entry at each reading position i.  The
-- tabloid layer instead uses `pos : entry → (row, column)`.  Because the word is injective
-- on the finite set Fin n, it is a bijection, and `pos` is the cell of the inverse:
--     pos t x = cell (at t x),    entry t (at t x) = x.
-- Hypotheses on the shape: every row is below ℓ (`rowBound`) and `cell` is injective
-- (true for every Shape).  Results:
--   * pos-inj : distinct entries have distinct positions;
--   * pos-act : the permutation k acts on entries, (k·t) i = k (t i), and the position of x
--     in k·t is the position of k⁻¹ x in t, so rowOf (pos (k·t)) = rowIn (pos t) k, the form
--     required by Arithmetic.PolytabloidColumnSign.polytabloid-column-sign.
-- References: James, LNM 682, §3; Fulton, Young Tableaux, §7.

module Arithmetic.TableauPosBridge where

open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FinP
import Data.Fin.Permutation as FP
open import Data.Nat.Base using (ℕ) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; lookup; tabulate)
import Data.Vec.Properties as VecP
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Finite.Injection using (injective-surjective)
open import Arithmetic.SignedPermutationAction using (SPerm)
open import Arithmetic.GarnirTableau using (rowOf; colOf; rowIn)
open import Arithmetic.ColumnReadOrder using (module Tableaux)

open SPerm

module _ {n ℓ : ℕ} (cell : Fin n → ℕ × ℕ)
         (rowBound : ∀ i → proj₂ (cell i) <ℕ ℓ)
         (cell-inj : ∀ {i j} → cell i ≡ cell j → i ≡ j) where
  open Tableaux cell

  -- the reading position of entry x
  at : Tableau → Fin n → Fin n
  at t x = proj₁ (injective-surjective (entry t) (λ {i} {j} e → distinct t i j e) x)

  at-entry : ∀ t x → entry t (at t x) ≡ x
  at-entry t x = proj₂ (injective-surjective (entry t) (λ {i} {j} e → distinct t i j e) x)

  -- the position of the entry x of the word is its reading position
  at-unique : ∀ t i x → entry t i ≡ x → at t x ≡ i
  at-unique t i x e = distinct t (at t x) i (trans (at-entry t x) (sym e))

  pos : Tableau → Fin n → Fin ℓ × ℕ
  pos t x = fromℕ< (rowBound (at t x)) , col (at t x)

  pos-inj : ∀ t {x y} → pos t x ≡ pos t y → x ≡ y
  pos-inj t {x} {y} e = trans (sym (at-entry t x)) (trans (cong (entry t) atxy) (at-entry t y))
    where
    rows : row (at t x) ≡ row (at t y)
    rows = trans (sym (FinP.toℕ-fromℕ< (rowBound (at t x))))
             (trans (cong toℕ (cong proj₁ e)) (FinP.toℕ-fromℕ< (rowBound (at t y))))
    atxy : at t x ≡ at t y
    atxy = cell-inj (cong₂ _,_ (cong proj₂ e) rows)

  -- the permutation k acts on entries: (k·t) i = k (t i)
  act : SPerm (Fin n) → Tableau → Tableau
  act k t = tableau (tabulate (λ i → Inverse.to (π k) (entry t i))) dist
    where
    open import Data.Vec.Properties using (lookup∘tabulate)
    dist : ∀ i j → lookup (tabulate (λ i → Inverse.to (π k) (entry t i))) i
                 ≡ lookup (tabulate (λ i → Inverse.to (π k) (entry t i))) j → i ≡ j
    dist i j e = distinct t i j (trans (sym (FP.inverseˡ (π k))) (trans (cong (Inverse.from (π k)) (trans (sym (lookup∘tabulate (λ i → Inverse.to (π k) (entry t i)) i)) (trans e (lookup∘tabulate (λ i → Inverse.to (π k) (entry t i)) j)))) (FP.inverseˡ (π k))))

  pos-cong : ∀ t s {x y} → at t x ≡ at s y → pos t x ≡ pos s y
  pos-cong t s {x} {y} e =
    cong₂ _,_ (FinP.fromℕ<-cong _ _ (cong row e) (rowBound (at t x)) (rowBound (at s y)))
              (cong col e)

  at-act : ∀ k t x → at (act k t) x ≡ at t (Inverse.from (π k) x)
  at-act k t x = at-unique (act k t) (at t (Inverse.from (π k) x)) x
    (trans (VecP.lookup∘tabulate (λ i → Inverse.to (π k) (entry t i)) (at t (Inverse.from (π k) x)))
      (trans (cong (Inverse.to (π k)) (at-entry t (Inverse.from (π k) x))) (FP.inverseʳ (π k))))

  -- the position of x in k·t is the position of k⁻¹ x in t
  pos-act : ∀ k t x → pos (act k t) x ≡ pos t (Inverse.from (π k) x)
  pos-act k t x = pos-cong (act k t) t (at-act k t x)

  -- the form needed by Arithmetic.PolytabloidColumnSign.polytabloid-column-sign
  rows-act : ∀ k t x → rowOf (pos (act k t)) x ≡ rowIn (pos t) k x
  rows-act k t x = cong proj₁ (pos-act k t x)

  cols-act : ∀ k t x → colOf (pos (act k t)) x ≡ colOf (pos t) (Inverse.from (π k) x)
  cols-act k t x = cong proj₂ (pos-act k t x)
