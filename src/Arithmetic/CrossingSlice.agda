{-# OPTIONS --safe --without-K #-}
-- Contract a crossing against one leg, fixing all spectator indices.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.CrossingSlice {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Arithmetic.Crossing R
open import Matrix.Base semiring using (sum; I; delta-left; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)

private variable m n r s : ℕ

contract : (Quad m n → Carrier) → (Fin m → Carrier) → Fin m → Fin n → Fin n → Carrier
contract K u i y z = sum (λ j → K ((i , j) , y , z) * u j)

-- The two summands keep the same output coordinates.
split-slice : (f : Cut m n r) (g : Cut m n s) → Works f g →
  ∀ u i y z → contract (eval f) u i y z + contract (eval g) u i z y ≈ u i * I y z
split-slice {m} f g w u i y z = trans (sym (∑-distrib-+ {m} _ _))
  (trans (sum-cong-≋ {m} step) (trans (delta-left i (λ j → I y z * u j)) (*-comm _ _)))
  where
  step : ∀ j → eval f ((i , j) , y , z) * u j + eval g ((i , j) , z , y) * u j
    ≈ I i j * (I y z * u j)
  step j = trans (sym (distribʳ (u j) _ _))
    (trans (*-cong (sym (w ((i , j) , y , z))) refl) (*-assoc _ _ _))

-- A diagonal coefficient that reads back a slice witnesses nonvanishing.
read-back : (K : Quad m n → Carrier) (u : Fin m → Carrier) → ∀ i y →
  (∀ j → K ((i , j) , y , y) ≈ I i j) → contract K u i y y ≈ u i
read-back {m} K u i y h =
  trans (sum-cong-≋ {m} (λ j → *-cong (h j) refl)) (delta-left i u)

-- The intermediate index t runs through exactly the supplied cut dimension.
route : (f : Cut m n r) (u : Fin m → Carrier) → ∀ i y z →
  sum (λ t → Cut.left f i y t * sum (λ j → Cut.right f j z t * u j))
    ≈ contract (eval f) u i y z
route {m} {r = r} (cut L H) u i y z = trans
  (sum-cong-≋ {r} (λ t → *-distribˡ-sum {m} (L i y t) (λ j → H j z t * u j)))
  (trans (∑-comm {r} {m} (λ t j → L i y t * (H j z t * u j)))
    (sum-cong-≋ {m} (λ j → trans
      (sum-cong-≋ {r} (λ t → sym (*-assoc (L i y t) (H j z t) (u j))))
      (sym (*-distribʳ-sum {r} (u j) (λ t → L i y t * H j z t))))))
