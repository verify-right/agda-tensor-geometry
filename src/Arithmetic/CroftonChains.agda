{-# OPTIONS --safe --without-K #-}
-- Monotone chains of values ⟨M,·⟩ along a walk of vectors.
--
-- `last x xs` is the end of the walk x, xs. `Asc M x xs` says that the values
-- ⟨M,·⟩ along x, xs weakly increase; `Desc M x xs` that they weakly decrease.
-- The end of an ascending chain is its maximum
-- (`Asc⇒≤last`), the start of a descending chain is its maximum
-- (`Desc⇒≤head`).
module Arithmetic.CroftonChains where

open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (_≤_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

last : Vec → List Vec → Vec
last x []       = x
last x (y ∷ ys) = last y ys

last-snoc : ∀ x ys a → last x (ys ++ a ∷ []) ≡ a
last-snoc x []       a = refl
last-snoc x (y ∷ ys) a = last-snoc y ys a

Asc Desc : Vec → Vec → List Vec → Set
Asc  M x []       = ⊤
Asc  M x (y ∷ ys) = dot M x ≤ dot M y × Asc M y ys
Desc M x []       = ⊤
Desc M x (y ∷ ys) = dot M y ≤ dot M x × Desc M y ys

module _ (M : Vec) where
  -- everything on an ascending chain is below its end
  Asc⇒≤last : ∀ x xs → Asc M x xs → dot M x ≤ dot M (last x xs) × All (λ y → dot M y ≤ dot M (last x xs)) xs
  Asc⇒≤last x []       _        = Q.≤-refl , []
  Asc⇒≤last x (y ∷ ys) (h , t) with Asc⇒≤last y ys t
  ... | l , a = Q.≤-trans h l , l ∷ a

  -- everything on a descending chain is below its start
  Desc⇒≤head : ∀ x xs → Desc M x xs → All (λ y → dot M y ≤ dot M x) xs
  Desc⇒≤head x []       _        = []
  Desc⇒≤head x (y ∷ ys) (h , t) = h ∷ go ys (Desc⇒≤head y ys t)
    where
    go : ∀ zs → All (λ z → dot M z ≤ dot M y) zs → All (λ z → dot M z ≤ dot M x) zs
    go []       []        = []
    go (z ∷ zs) (p ∷ ps)  = Q.≤-trans p h ∷ go zs ps
