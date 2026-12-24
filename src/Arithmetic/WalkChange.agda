{-# OPTIONS --safe --without-K #-}
-- The first edge of a walk at which a decidable property of its vertices fails.
--
-- Walk from p along the edges E, and let P hold at p. Either P holds at every vertex (`stays`), or E = E₁ ++ e ∷ E₃
-- where P holds at every vertex of E₁, in particular at its end q, and fails at q + e (`changes`). Used for the first
-- exit from a half-plane (`Arithmetic.ClipExit`) and the first entry into it (`Arithmetic.ClipEntry`).
--
-- A walk is a left fold: its vertices are the states of `foldl add p E` (`vertices-states`) and its end is the result
-- (`walk-foldl`). The theorem is `Relation.FirstAlongFold.first-change` for this fold, and so rests on
-- `Data.List.Relation.Unary.First.first` of the standard library.
module Arithmetic.WalkChange where

open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.ProjectionChain using (Vec; vertices)
open import Data.List.Base using (List; []; _∷_; _++_; foldl)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Sum.Base using ([_,_]′)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (toSum)
open import Relation.Unary using (Decidable; ∁)
open import Relation.FirstAlongFold add as Fold using (states)

-- Walk p E q: the edges E lead from p to q.
data Walk : Point → List Vec → Point → Set where
  nil  : ∀ {p} → Walk p [] p
  cons : ∀ {p e es q} → Walk (add p e) es q → Walk p (e ∷ es) q

walk-foldl : ∀ p E → Walk p E (foldl add p E)
walk-foldl p []       = nil
walk-foldl p (e ∷ es) = cons (walk-foldl (add p e) es)

vertices-states : ∀ p E → vertices p E ≡ states p E
vertices-states p []       = refl
vertices-states p (e ∷ es) = cong (p ∷_) (vertices-states (add p e) es)

record FirstChange (P : Point → Set) (p : Point) (E : List Vec) : Set where
  field
    E₁ E₃  : List Vec
    ed q   : Vec
    walk   : Walk p E₁ q
    split  : E ≡ E₁ ++ ed ∷ E₃
    before : All P (vertices p E₁)
    holds  : P q
    fails  : ¬ P (add q ed)

data Change (P : Point → Set) (p : Point) (E : List Vec) : Set where
  stays   : All P (vertices p E) → Change P p E
  changes : FirstChange P p E → Change P p E

first-change : ∀ {P} → Decidable P → ∀ p E → P p → Change P p E
first-change {P} P? p E h = [ changes ∘ change , stays ∘ from ]′ (Fold.first-change (toSum ∘ P?) E h)
  where
  from : ∀ {E} → All P (states p E) → All P (vertices p E)
  from {E} = subst (All P) (sym (vertices-states p E))
  change : Fold.Change P (∁ P) p E → FirstChange P p E
  change c = record { E₁ = before ; E₃ = after ; ed = input ; q = foldl add p before ; walk = walk-foldl p before
    ; split = split ; before = from holds ; holds = Fold.last-state holds ; fails = changed }
    where open Fold.Change c
