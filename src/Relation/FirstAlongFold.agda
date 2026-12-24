{-# OPTIONS --safe --without-K #-}
-- The first step of a left fold at which a property of the state fails.
--
-- A step function  step : S → E → S  and a start s turn a list of inputs into a list of states:
--     states s (e₁ ∷ e₂ ∷ …) = s ∷ step s e₁ ∷ step (step s e₁) e₂ ∷ …     (a left scan)
-- and `foldl step s es` is the last of them. `Data.List.Relation.Unary.First` of the standard library says that a list
-- has a first element with Q, and that all elements before it satisfy P. This module translates that statement about
-- states into one about inputs: es = before ++ input ∷ after, all states on `before` satisfy P, and the step by `input`
-- leads to a state with Q (`first⇒change`, `change⇒first`). Deciding between P and Q at each state decides between a
-- change and P everywhere (`first-change`, from `First.first`).
--
-- Example: S = points, E = edge vectors, step = addition. The states are the vertices of a walk.
module Relation.FirstAlongFold {s e} {S : Set s} {E : Set e} (step : S → E → S) where

open import Data.List.Base using (List; []; _∷_; _++_; foldl)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.First using (First; [_]; _∷_; first)
open import Data.Sum.Base using (_⊎_; inj₂; map)
open import Level using (_⊔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Unary using (Pred; Universal; _∪_)

states : S → List E → List S
states x []       = x ∷ []
states x (e ∷ es) = x ∷ states (step x e) es

-- The result of the fold is one of the states.
last-state : ∀ {p} {P : Pred S p} {x es} → All P (states x es) → P (foldl step x es)
last-state {es = []}     (px ∷ []) = px
last-state {es = _ ∷ es} (_ ∷ ps)  = last-state {es = es} ps

module _ {p q} (P : Pred S p) (Q : Pred S q) where

  record Change (x : S) (es : List E) : Set (s ⊔ e ⊔ p ⊔ q) where
    field
      before after : List E
      input        : E
      split        : es ≡ before ++ input ∷ after
      holds        : All P (states x before)
      changed      : Q (step (foldl step x before) input)

module _ {p q} {P : Pred S p} {Q : Pred S q} where

  private
    cons : ∀ {x e es} → P x → Change P Q (step x e) es → Change P Q x (e ∷ es)
    cons {e = e} px c = record { before = e ∷ before ; after = after ; input = input
      ; split = cong (e ∷_) split ; holds = px ∷ holds ; changed = changed }
      where open Change c

  -- The start is not reached by an input, so P is required there and the first change is sought from the next state.
  first⇒change : ∀ {x} e es → P x → First P Q (states (step x e) es) → Change P Q x (e ∷ es)
  first⇒change e []        px [ qy ]   = record { before = [] ; split = refl ; holds = px ∷ [] ; changed = qy }
  first⇒change e []        px (_ ∷ ())
  first⇒change e (_ ∷ _)   px [ qy ]   = record { before = [] ; split = refl ; holds = px ∷ [] ; changed = qy }
  first⇒change e (e′ ∷ es) px (py ∷ f) = cons px (first⇒change e′ es py f)

  change⇒first : ∀ {x es} → Change P Q x es → First P Q (states x es)
  change⇒first c = go before holds changed split
    where
    open Change c
    start : ∀ {y} es → Q y → First P Q (states y es)
    start []      qy = [ qy ]
    start (_ ∷ _) qy = [ qy ]
    go : ∀ {x es} bs → All P (states x bs) → Q (step (foldl step x bs) input) → es ≡ bs ++ input ∷ after →
      First P Q (states x es)
    go []       (px ∷ []) q refl = px ∷ start after q
    go (_ ∷ bs) (px ∷ ps) q refl = px ∷ go bs ps q refl

  -- Either some input changes P to Q, or P holds at every state.
  first-change : Universal (P ∪ Q) → ∀ {x} es → P x → Change P Q x es ⊎ All P (states x es)
  first-change p⊎q []       px = inj₂ (px ∷ [])
  first-change p⊎q (e ∷ es) px = map (first⇒change e es px) (px ∷_) (first p⊎q (states _ es))
