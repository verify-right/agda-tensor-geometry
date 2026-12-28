{-# OPTIONS --safe --without-K #-}
-- Restrictions of legwise Kronecker products multiply (`restricts-kron`): the local action satisfies
--   act (A ⊠ B) (kron X Y) ≈ kron (act A X) (act B Y)      (`Arithmetic.RestrictionPower.act-product`),
-- where (A ⊠ B)((j,j′),(i,i′)) = A j i · B j′ i′ on each leg.
-- This is `Restricts.kron_congr` of asymptotic-tensor-rank-semicontinuity for the
-- product-shape Kronecker product `Tensor.Legwise.Ops.kron`; `Tensor.Product.restricts-⊗`
-- is the same statement for the concatenated shape.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.KroneckerMaps {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (*-cong)
open import Data.Nat.Base as N using ()
open import Data.Product.Base using (proj₁; proj₂)
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts)
open import Tensor.RestrictionProduct R using (restricts-map₂)
open import Tensor.Legwise using (Zip; unpair)
open Tensor.Legwise.Ops R using (kron)
open import Arithmetic.RestrictionPower R using (product-maps; act-product)

restricts-kron : ∀ {ds ds′ gs es es′ fs} (zd : Zip N._*_ ds ds′ gs) (ze : Zip N._*_ es es′ fs)
  {X : Tensor ds} {Y : Tensor ds′} {U : Tensor es} {V : Tensor es′} →
  Restricts X U → Restricts Y V → Restricts (kron zd X Y) (kron ze U V)
restricts-kron zd ze = restricts-map₂ (product-maps zd ze) (kron zd) (kron ze)
  (λ p q k → *-cong (p (proj₁ (unpair ze k))) (q (proj₂ (unpair ze k)))) (act-product zd ze)
