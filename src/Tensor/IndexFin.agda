{-# OPTIONS --safe --without-K #-}
-- Index ds is a retract of Fin (size ds): the dictionary between the dependent-tuple indices of
-- `Tensor.Index` and the Fin-indexed matrices of `Matrix.Base`.
--   size [] = 1,  size (d ∷ ds) = d * size ds,
--   enum : Fin (size ds) → Index ds,  ix : Index ds → Fin (size ds),
--   enum (ix x) ≡ x  (`enum-ix`).
-- Only this section property is needed for rank bounds (no size equality).
-- Same construction as `Arithmetic.TensorFlattening.enum` without the rational dependency.
module Tensor.IndexFin where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base using (Fin; zero; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Tensor.Index using (Index)

size : List ℕ → ℕ
size [] = 1
size (d ∷ ds) = d ×ₙ size ds

enum : ∀ ds → Fin (size ds) → Index ds
enum [] k = tt
enum (d ∷ ds) k = proj₁ (remQuot {d} (size ds) k) , enum ds (proj₂ (remQuot {d} (size ds) k))

ix : ∀ ds → Index ds → Fin (size ds)
ix [] tt = zero
ix (d ∷ ds) (i , x) = combine i (ix ds x)

enum-combine : ∀ d ds i k → enum (d ∷ ds) (combine i k) ≡ (i , enum ds k)
enum-combine d ds i k = cong (λ p → proj₁ p , enum ds (proj₂ p)) (remQuot-combine {d} {size ds} i k)

enum-ix : ∀ ds x → enum ds (ix ds x) ≡ x
enum-ix [] tt = refl
enum-ix (d ∷ ds) (i , x) = go (enum-combine d ds i (ix ds x)) (enum-ix ds x)
  where
  go : ∀ {a b c} → a ≡ (i , b) → b ≡ c → a ≡ (i , c)
  go refl refl = refl
