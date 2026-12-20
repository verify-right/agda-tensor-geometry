{-# OPTIONS --safe --without-K #-}
-- Explicit grouped local maps for the endpoint and interior wire routes
-- of Eto, The Integers We Thought We Knew, Lemma A.14(iii).
-- https://hexagonmath.org/pdf/2612.04265v1#page=46
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.CrossingRoute {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Arithmetic.Crossing R using (Cut; eval; Quad)
open import Arithmetic.CrossingSlice R
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Matrix.Kronecker R using (sum-combine)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; uncurry)
open import Data.List.Base using ([]; _∷_)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E

private variable m n r : ℕ

private
  pair : (Fin n → Fin m → Carrier) → Fin (n ×ₙ m) → Carrier
  pair {n} {m} f p = uncurry f (remQuot {n} m p)

  select : (x : Fin n) (F : Fin n → Fin m → Carrier) (H : Fin (n ×ₙ m) → Carrier) →
    (∀ a b → H (combine a b) ≈ I x a * F a b) → sum H ≈ sum (F x)
  select {n} {m} x F H e = trans (sum-combine n {m} H)
    (trans (sum-cong-≋ {n} (λ a → trans (sum-cong-≋ {m} (e a))
      (sym (*-distribˡ-sum {m} (I x a) (F a))))) (delta-left x (λ a → sum (F a))))

  swap : ∀ a b c → a * (b * c) ≈ b * (a * c)
  swap a b c = trans (sym (*-assoc a b c)) (trans (*-cong (*-comm a b) refl) (*-assoc b a c))

  unpack : (F : Fin n → Fin m → Carrier) → ∀ a b → pair F (combine a b) ≈ F a b
  unpack F a b = reflexive (E.cong (uncurry F) (remQuot-combine a b))

  feed : (x : Fin n) (M : Fin n → Fin m → Carrier) (u : Fin m → Carrier) →
    sum (λ p → pair M p * pair (λ a j → I x a * u j) p) ≈ sum (λ j → M x j * u j)
  feed x M u = select x (λ a j → M a j * u j)
    (λ p → pair M p * pair (λ a j → I x a * u j) p) λ a j →
      trans (*-cong (unpack M a j) (unpack (λ b l → I x b * u l) a j))
        (swap (M a j) (I x a) (u j))

-- One wire from the untouched site to the site holding the input leg.
endpoint-source : ∀ n → (Fin m → Carrier) → Tensor (n ∷ (n ×ₙ m) ∷ [])
endpoint-source n u (y , p , tt) = pair (λ a j → I y a * u j) p

endpoint-target : (Quad m n → Carrier) → (Fin m → Carrier) → Tensor (n ∷ (n ×ₙ m) ∷ [])
endpoint-target K u (y , p , tt) = pair (λ z i → contract K u i y z) p

endpoint : (K : Quad m n → Carrier) (u : Fin m → Carrier) →
  Restricts (endpoint-source n u) (endpoint-target K u)
endpoint {m} {n} K u = restricts (I ∷ M ∷ []) proof
  where
  row : Fin (n ×ₙ m) → Fin n → Fin m → Carrier
  row p a j = pair (λ z i → K ((i , j) , a , z)) p
  M : Matrix (n ×ₙ m) (n ×ₙ m)
  M p = pair (row p)
  proof : act (I ∷ M ∷ []) (endpoint-source n u) ≈ᵗ endpoint-target K u
  proof (y , p , tt) = trans (delta-left y (λ a →
    sum (λ q → M p q * endpoint-source n u (a , q , tt)))) (feed y (row p) u)

-- At the middle site the two wire ends have sizes n and r.
-- The input site holds the other end of the r-wire and the m-letter slice.
interior-source : ∀ n r → (Fin m → Carrier) →
  Tensor (n ∷ (n ×ₙ r) ∷ (r ×ₙ m) ∷ [])
interior-source n r u (y , p , q , tt) =
  pair (λ a t → I y a * endpoint-source r u (t , q , tt)) p

interior-target : (f : Cut m n r) → (Fin m → Carrier) → Tensor (n ∷ m ∷ n ∷ [])
interior-target f u (y , i , z , tt) = contract (eval f) u i y z

interior : (f : Cut m n r) (u : Fin m → Carrier) →
  Restricts (interior-source n r u) (interior-target f u)
interior {m} {n} {r} f u = restricts (I ∷ L ∷ H ∷ []) proof
  where
  L : Matrix m (n ×ₙ r)
  L i = pair (Cut.left f i)
  row : Fin n → Fin r → Fin m → Carrier
  row z t j = Cut.right f j z t
  H : Matrix n (r ×ₙ m)
  H z = pair (row z)

  inner : Fin n → Fin n → Fin (n ×ₙ r) → Carrier
  inner y z p = sum (λ q → H z q * interior-source n r u (y , p , q , tt))
  weight : Fin n → Fin r → Carrier
  weight z t = sum (λ j → row z t j * u j)

  wire : ∀ y z p → inner y z p ≈ pair (λ a t → I y a * weight z t) p
  wire y z p = step (remQuot {n} r p)
    where
    step : ∀ at′ →
      sum (λ q → H z q * uncurry (λ a t → I y a * endpoint-source r u (t , q , tt)) at′)
      ≈ uncurry (λ a t → I y a * weight z t) at′
    step (a , t) = trans
      (sum-cong-≋ {r ×ₙ m} (λ q → swap (H z q) (I y a) (endpoint-source r u (t , q , tt))))
      (trans (sym (*-distribˡ-sum {r ×ₙ m} (I y a)
        (λ q → H z q * endpoint-source r u (t , q , tt))))
        (*-cong refl (feed t (row z) u)))

  proof : act (I ∷ L ∷ H ∷ []) (interior-source n r u) ≈ᵗ interior-target f u
  proof (y , i , z , tt) = trans
    (delta-left y (λ a → sum (λ p → L i p * inner a z p)))
    (trans (sum-cong-≋ {n ×ₙ r} (λ p → *-cong refl (wire y z p)))
      (trans (feed y (Cut.left f i) (weight z)) (route f u i y z)))
