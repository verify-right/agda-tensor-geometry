{-# OPTIONS --safe --without-K #-}
-- Restrictions by coordinate maps, and entries of a legwise product at paired indices.
--
-- Eto, *The Integers We Thought We Knew*, v1, Definition 3.1 (restriction),
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 .
--
-- A restriction `Restricts S T` is a family of matrices `As` with `act As S ≈ᵗ T`.  When
-- every matrix is the 0/1 matrix of a function `f : Fin e → Fin d`, that is
-- `A j i = I (f j) i`, acting reads the tensor at the mapped index:
--
--     act (maps F) S i ≈ S (apply F i)                                      (`act-apply`).
--
-- Hence `T i ≈ S (apply F i)` for all `i` is a restriction `S ≥ T` (`restricts-by`).
--
-- For a legwise product, `pairIx z i j` is the index of `kron z S T` whose coordinate
-- on each leg is `combine` of the coordinates of `i` and `j`.  `unpair` inverts it by
-- `remQuot-combine` (`unpair-pairIx`), so the product entry there is `S i * T j`
-- (`kron-pairIx`).
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareProductRestriction {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (_≈_; _*_; refl; reflexive; trans; sym; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.List.Base using (_∷_; [])
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite R using (Tensor; Maps; act; _≈ᵗ_; tail-at; I; delta-left)
  renaming ([] to []ᵐ; _∷_ to _∷ᵐ_)
open import Tensor.Index using (Shape; Index)
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair; module Ops)
open Ops R using (kron)

------------------------------------------------------------------------
-- Coordinate maps, one function per leg

data IndexMap : Shape → Shape → Set where
  []  : IndexMap [] []
  _∷_ : ∀ {e d es ds} → (Fin e → Fin d) → IndexMap es ds → IndexMap (e ∷ es) (d ∷ ds)

apply : ∀ {es ds} → IndexMap es ds → Index es → Index ds
apply []       tt       = tt
apply (f ∷ Fs) (j , js) = f j , apply Fs js

maps : ∀ {es ds} → IndexMap es ds → Maps es ds
maps []       = []ᵐ
maps (f ∷ Fs) = (λ j i → I (f j) i) ∷ᵐ maps Fs

-- Acting by the 0/1 matrices of coordinate maps reads at the mapped index.
act-apply : ∀ {es ds} (F : IndexMap es ds) (S : Tensor ds) (i : Index es) →
  act (maps F) S i ≈ S (apply F i)
act-apply []       S tt       = refl
act-apply (f ∷ Fs) S (j , js) =
  trans (delta-left (f j) (λ i → act (maps Fs) (tail-at S i) js))
        (act-apply Fs (tail-at S (f j)) js)

-- A tensor whose entries are those of `S` read through `F` is a restriction of `S`.
restricts-by : ∀ {es ds} (F : IndexMap es ds) {S : Tensor ds} {T : Tensor es} →
  (∀ i → T i ≈ S (apply F i)) → Restricts S T
restricts-by F eq = restricts (maps F) (λ i → trans (act-apply F _ i) (sym (eq i)))

------------------------------------------------------------------------
-- Paired indices of a legwise product

pairIx : ∀ {ds es fs} → Zip _·_ ds es fs → Index ds → Index es → Index fs
pairIx end     tt       tt       = tt
pairIx (leg z) (i , is) (j , js) = combine i j , pairIx z is js

unpair-pairIx : ∀ {ds es fs} (z : Zip _·_ ds es fs) (is : Index ds) (js : Index es) →
  unpair z (pairIx z is js) E.≡ (is , js)
unpair-pairIx end     tt       tt       = E.refl
unpair-pairIx (leg {e = e} z) (i , is) (j , js) =
  E.cong₂ (λ p q → (proj₁ p , proj₁ q) , (proj₂ p , proj₂ q))
    (remQuot-combine i j) (unpair-pairIx z is js)

kron-pairIx : ∀ {ds es fs} (z : Zip _·_ ds es fs) (S : Tensor ds) (T : Tensor es)
  (is : Index ds) (js : Index es) → kron z S T (pairIx z is js) ≈ S is * T js
kron-pairIx z S T is js = reflexive
  (E.cong (λ p → S (proj₁ p) * T (proj₂ p)) (unpair-pairIx z is js))
