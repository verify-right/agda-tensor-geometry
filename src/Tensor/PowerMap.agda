{-# OPTIONS --safe --without-K #-}
-- A map f between semirings with f 1 ≈ 1 and f (a·b) ≈ f a · f b commutes with tensor powers, entry by entry.
-- Addition is not used.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.PowerMap {c ℓ c′ ℓ′} (R : CommutativeSemiring c ℓ) (S : CommutativeSemiring c′ ℓ′) where

open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (proj₁; proj₂)
open import Tensor.Finite R using (Tensor)
open import Tensor.Legwise using (module Ops; power-step; unpair)
private
  module R = CommutativeSemiring R
  module S = CommutativeSemiring S

power-map : (f : R.Carrier → S.Carrier) → f R.1# S.≈ S.1# → (∀ a b → f (a R.* b) S.≈ (f a S.* f b)) →
  ∀ {ds} (T : Tensor ds) k x → f (Ops.power R T k x) S.≈ Ops.power S (λ i → f (T i)) k x
power-map f one mul T zero x = one
power-map f one mul {ds} T (suc k) x =
  S.trans (mul (T (proj₁ p)) (Ops.power R T k (proj₂ p))) (S.*-cong S.refl (power-map f one mul T k (proj₂ p)))
  where p = unpair (power-step ds k) x
