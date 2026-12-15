{-# OPTIONS --safe --without-K #-}
-- n successive observations. An observation of a finite group G is a homomorphism f : G → H into a finite group.
-- `pair o p` is the pairing ⟨f,g⟩ into the direct product, and `fold` pairs a list of observations onto an accumulator.
-- Theorem `chain`: |im ⟨o₀, o₁, …, oₙ⟩| = |im o₀| · Π_i |o_i (ker ⟨o₀,…,o_{i−1}⟩)|,
-- obtained by induction from the two-observation theorem `pairing-successive` (Group.SuccessiveObservationsProduct).
-- ker ⟨o₀,…,o_{i−1}⟩ is the intersection of the kernels of o₀,…,o_{i−1}.
module Group.SuccessiveObservationsChain where

open import Level using (0ℓ)
open import Algebra.Bundles using (Group)
open import Data.Nat.Base using (ℕ; _*_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; foldl)
open import Data.Product.Base using (_,_)
import Algebra.Construct.DirectProduct as DirectProduct
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; sym)
open import Probability.Finite using (Finite)
open import Group.FiniteProduct using (_⊗_)
open import Group.SuccessiveObservationsProduct using (module Pairing)

module _ (G : Group 0ℓ 0ℓ) (FG : Finite (Group.setoid G)) where

  record Obs : Set₁ where
    field
      H : Group 0ℓ 0ℓ
      FH : Finite (Group.setoid H)
      f : Group.Carrier G → Group.Carrier H
      f-cong : ∀ {x y} → Group._≈_ G x y → Group._≈_ H (f x) (f y)
      f-hom : ∀ x y → Group._≈_ H (f (Group._∙_ G x y)) (Group._∙_ H (f x) (f y))

  open Obs

  private
    module PP (o p : Obs) = Pairing G (H o) (H p) FG (FH o) (FH p) (f o) (f-cong o) (f-hom o) (f p) (f-cong p) (f-hom p)

  pair : Obs → Obs → Obs
  pair o p = record
    { H = DirectProduct.group (H o) (H p)
    ; FH = FH o ⊗ FH p
    ; f = λ x → f o x , f p x
    ; f-cong = PP.pair-cong o p
    ; f-hom = PP.pair-hom o p }

  -- |im o|.
  imSize : Obs → ℕ
  imSize o = PP.|im-f| o o

  kerImage : Obs → Obs → ℕ
  kerImage o p = PP.|g-ker-f| o p

  step : ∀ o p → imSize (pair o p) ≡ imSize o * kerImage o p
  step o p = PP.pairing-successive o p

  prod : Obs → List Obs → ℕ
  prod acc [] = 1
  prod acc (p ∷ ps) = kerImage acc p * prod (pair acc p) ps

  chain : ∀ acc ps → imSize (foldl pair acc ps) ≡ imSize acc * prod acc ps
  chain acc [] = sym (NP.*-identityʳ _)
  chain acc (p ∷ ps) = trans (chain (pair acc p) ps)
    (trans (cong (_* prod (pair acc p) ps) (step acc p)) (NP.*-assoc (imSize acc) _ _))
