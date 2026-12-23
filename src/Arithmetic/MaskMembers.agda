{-# OPTIONS --safe --without-K #-}
-- The points of a site set, as a list.
--
-- `members pts Z` lists the points pts i, i ∈ Z, in the order of the sites.
-- Theorem `members-sites`/`sites-members`: x ∈ members pts Z iff x = pts i for some i ∈ Z.
module Arithmetic.MaskMembers where

open import Arithmetic.ConvexSplit using (Point)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; Nonempty; inside; outside; _∈_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional renaming (_∈_ to _∈ˡ_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Vec.Base using (_∷_; []; here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

members : ∀ {m} → (Fin m → Point) → Subset m → List Point
members {zero} pts [] = []
members {suc m} pts (inside ∷ Z) = pts zero ∷ members (λ i → pts (suc i)) Z
members {suc m} pts (outside ∷ Z) = members (λ i → pts (suc i)) Z

members-sites : ∀ {m} (pts : Fin m → Point) (Z : Subset m) {x} → x ∈ˡ members pts Z →
  ∃ λ i → i ∈ Z × pts i ≡ x
members-sites {suc m} pts (inside ∷ Z) (here e) = zero , here , sym e
members-sites {suc m} pts (inside ∷ Z) (there h) with members-sites (λ i → pts (suc i)) Z h
... | i , i∈ , eq = suc i , there i∈ , eq
members-sites {suc m} pts (outside ∷ Z) h with members-sites (λ i → pts (suc i)) Z h
... | i , i∈ , eq = suc i , there i∈ , eq

sites-members : ∀ {m} (pts : Fin m → Point) (Z : Subset m) {x} → (∃ λ i → i ∈ Z × pts i ≡ x) →
  x ∈ˡ members pts Z
sites-members {suc m} pts (inside ∷ Z) (zero , here , refl) = here refl
sites-members {suc m} pts (inside ∷ Z) (suc i , there i∈ , eq) = there (sites-members (λ j → pts (suc j)) Z (i , i∈ , eq))
sites-members {suc m} pts (outside ∷ Z) (suc i , there i∈ , eq) = sites-members (λ j → pts (suc j)) Z (i , i∈ , eq)

-- A nonempty site set has a nonempty list of points.
members-nonempty : ∀ {m} (pts : Fin m → Point) (Z : Subset m) → Nonempty Z →
  ∃ λ x → ∃ λ xs → members pts Z ≡ x ∷ xs
members-nonempty pts Z (i , i∈) with members pts Z in eq | sites-members pts Z (i , i∈ , refl)
... | [] | ()
... | x ∷ xs | _ = x , xs , refl
