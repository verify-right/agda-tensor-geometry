{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)

-- A channel assembly `Cut m n r` as a 4-leg tensor of `Tensor.CutRank`.
--
--   flat f (i,y,j,z) = eval f ((i,j),y,z)   : Tensor [m,n,m,n]
--   flat-factor f    : Factor r (flat f)    -- cut (i,y)|(j,z), r channels
--   swapped f (i,y,j,z) = eval f ((i,j),z,y)  -- partial transpose in the column legs
--
-- `flat-factor` is the ring-generic form of `Arithmetic.CrossingRank.flatten≡factor`: the
-- factorization needs no field. `Works f g` says `flat f + swapped g ≈ δ ⊗ δ`, where
-- `δ ⊗ δ (i,y,j,z) = I i j * I y z`. Only `flat f` has the factored form across (i,y)|(j,z);
-- `swapped g` is `flat g` with the legs y and z exchanged, so `flat-factor g` is a factorization of
-- `g` across the other cut (i,z)|(j,y).
module Arithmetic.CrossingFlatten {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _+_; _*_; refl)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Arithmetic.Crossing R using (Cut; cut; eval; Works; wirePair)
open import Tensor.Finite R using (Tensor; _≈ᵗ_; I)
open import Tensor.CutRank R using (Factor; factor)

private variable m n r s : ℕ

flat : Cut m n r → Tensor (m ∷ n ∷ m ∷ n ∷ [])
flat f (i , y , j , z , tt) = eval f ((i , j) , y , z)

swapped : Cut m n r → Tensor (m ∷ n ∷ m ∷ n ∷ [])
swapped f (i , y , j , z , tt) = eval f ((i , j) , z , y)

wires : ∀ m n → Tensor (m ∷ n ∷ m ∷ n ∷ [])
wires m n (i , y , j , z , tt) = I i j * I y z

flat-factor : (f : Cut m n r) → Factor {m ∷ n ∷ []} {m ∷ n ∷ []} r (flat f)
flat-factor (cut a b) = factor (λ t (i , y , tt) → a i y t) (λ t (j , z , tt) → b j z t)
  (λ { (i , y , j , z , tt) → refl })

-- Both cuts of `Works`, as a tensor identity.
flat-works : {f : Cut m n r} {g : Cut m n s} → Works f g →
  (λ x → flat f x + swapped g x) ≈ᵗ wires m n
flat-works w (i , y , j , z , tt) = CommutativeSemiring.sym R (w ((i , j) , y , z))
