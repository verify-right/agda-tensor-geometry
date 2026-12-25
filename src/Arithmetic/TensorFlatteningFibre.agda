{-# OPTIONS --safe --without-K #-}
-- Fibre regrouping push for finite legs.
--
-- Legs are labelled by J = Fin m: a labelled shape is a list of pairs (a , d), the leg of dimension d lying
-- over a ∈ J.  The source shape is `dims ls`.  `push-all m ls` is a `Reg` derivation to the shape `fibres m ls`
-- with exactly one leg per j ∈ J, in the order of J: its dimension is the product of the dimensions of the
-- legs over j, and 1 for an empty fibre.  So an arity-m world keeps its arity.
--
--   step ls : Reg (dims ls) (z-prod ls ∷ dims (rest ls))
--
-- gathers the legs over zero into one leg (`group`, or `unit` when there is none) and moves the others past it
-- (`swap`); `rest` relabels the remaining legs along suc.  `push-all` repeats this for each j.
-- For a subset S ⊆ J, `selLab S ls` marks a source leg when its label lies in S, the preimage h⁻¹ S, and
-- `sel-all` marks the fibre legs lying in S.  `pull-all` shows the two correspond, and
--
--   rk (sel-all m S ls) (push (push-all m ls) T) ≡ rk (selLab S ls) T                       (`rk-fibre`)
--
-- i.e. the flattening of the regrouped tensor across S and that of T across h⁻¹ S are the same matrix up to
-- reindexing of rows and columns by `Arithmetic.TensorFlatteningReindex.CutMaps` (retractions in both
-- directions, `rk-cut`).  Cuts that split a fibre are not covered, and cannot be: a fibre is one leg.
-- Fibre order within a leg is the order of ls; changing it is a leg permutation (`perm`).
-- Source: T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (push), https://hexagonmath.org/pdf/2612.04265v1#page=9 .
module Arithmetic.TensorFlatteningFibre where

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)
open import Tensor.Index using (Shape)
open import Arithmetic.TensorFlattening
open import Arithmetic.TensorFlatteningRegroup
open import Tensor.Finite QS using (Tensor)

LShape : ℕ → Set
LShape m = List (Fin m × ℕ)

dims : ∀ {m} → LShape m → Shape
dims = map proj₂

-- Labels from a map h on the positions of a shape.
label : ∀ {m} (ds : Shape) → (Fin (length ds) → Fin m) → LShape m
label [] h = []
label (d ∷ ds) h = (h zero , d) ∷ label ds (h ∘ suc)

dims-label : ∀ {m} (ds : Shape) (h : Fin (length ds) → Fin m) → dims (label ds h) ≡ ds
dims-label [] h = refl
dims-label (d ∷ ds) h = cong (d ∷_) (dims-label ds (h ∘ suc))

-- The legs over zero: their dimension product, and the other legs relabelled.
z-prod : ∀ {m} → LShape (suc m) → ℕ
z-prod [] = 1
z-prod ((zero , d) ∷ ls) = d ×ₙ z-prod ls
z-prod ((suc a , d) ∷ ls) = z-prod ls

rest : ∀ {m} → LShape (suc m) → LShape m
rest [] = []
rest ((zero , d) ∷ ls) = rest ls
rest ((suc a , d) ∷ ls) = (a , d) ∷ rest ls

step : ∀ {m} (ls : LShape (suc m)) → Reg (dims ls) (z-prod ls ∷ dims (rest ls))
step [] = unit idʳ
step ((zero , d) ∷ ls) = prep d (step ls) then group d (z-prod ls) idʳ
step ((suc a , d) ∷ ls) = prep d (step ls) then swap d (z-prod ls) idʳ

fibres : ∀ m → LShape m → Shape
fibres zero ls = []
fibres (suc m) ls = z-prod ls ∷ fibres m (rest ls)

push-all : ∀ m (ls : LShape m) → Reg (dims ls) (fibres m ls)
push-all zero [] = idʳ
push-all (suc m) ls = step ls then prep (z-prod ls) (push-all m (rest ls))

-- Selections: S ⊆ J on the source legs (the preimage) and on the fibre legs.
selLab : ∀ {m} → (Fin m → Bool) → ∀ ls → Sel (dims {m} ls)
selLab S [] = tt
selLab S ((a , d) ∷ ls) = S a , selLab S ls

sel-all : ∀ m → (Fin m → Bool) → ∀ ls → Sel (fibres m ls)
sel-all zero S ls = tt
sel-all (suc m) S ls = S zero , sel-all m (S ∘ suc) (rest ls)

pull-step : ∀ {m} (S : Fin (suc m) → Bool) (ls : LShape (suc m)) →
  pull (step ls) (S zero , selLab (S ∘ suc) (rest ls)) ≡ selLab S ls
pull-step S [] = refl
pull-step S ((zero , d) ∷ ls) = cong (S zero ,_) (pull-step S ls)
pull-step S ((suc a , d) ∷ ls) = cong (S (suc a) ,_) (pull-step S ls)

pull-all : ∀ m (S : Fin m → Bool) (ls : LShape m) → pull (push-all m ls) (sel-all m S ls) ≡ selLab S ls
pull-all zero S [] = refl
pull-all (suc m) S ls = trans (cong (λ s → pull (step ls) (S zero , s)) (pull-all m (S ∘ suc) (rest ls)))
  (pull-step S ls)

-- The push law: the rank across S of the regrouped tensor is the rank across h⁻¹ S of T.
rk-fibre : ∀ m (S : Fin m → Bool) (ls : LShape m) (T : Tensor (dims ls)) →
  rk (sel-all m S ls) (push (push-all m ls) T) ≡ rk (selLab S ls) T
rk-fibre m S ls T = trans (rk-push (push-all m ls) (sel-all m S ls) T)
  (cong (λ s → rk s T) (pull-all m S ls))
