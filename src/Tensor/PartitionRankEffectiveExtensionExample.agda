{-# OPTIONS --safe --without-K #-}
-- The F₂ ⊂ F₄ descent of `PartitionRankExtensionExample`, now obtained from the
-- `Extension 2 2 4` of `ArtinSchreierF4` with basis (1, ω): the basis element at index 0 is 1.
module Tensor.PartitionRankEffectiveExtensionExample where

open import Data.Bool.Base using (true)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.F4 using (kω; kω+1)
open import LinearAlgebra.ArtinSchreierF4 using (extension)
open import Tensor.PartitionRankEffectiveExtension

open import Freyd.F2 using (i)
open import Tensor.PartitionRankExtensionExample using (certE; ones)

-- 𝔽₄-certificate of length 1 for (1,1) descends to length 1·2 over 𝔽₂.
certF : _
certF = descend-extension extension zero refl certE
