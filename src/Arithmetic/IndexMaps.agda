{-# OPTIONS --safe --without-K #-}
-- Restrictions given by functions on the alphabets of each leg.
--
-- A family `F : Fn es ds` of functions fᵥ : Fin eᵥ → Fin dᵥ gives the matrices
-- Mᵥ(j, i) = [fᵥ j = i] (rows of the identity). Their local action is substitution
-- of indices:  act (fmaps F) X (j) = X (idx F j).
-- Injections of alphabets, relabelings and the choice of one entry are of this form.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.IndexMaps {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)

data Fn : Shape → Shape → Set where
  []  : Fn [] []
  _∷_ : ∀ {e d es ds} → (Fin e → Fin d) → Fn es ds → Fn (e ∷ es) (d ∷ ds)

idx : ∀ {es ds} → Fn es ds → Index es → Index ds
idx []       tt       = tt
idx (f ∷ Fs) (j , js) = f j , idx Fs js

fmaps : ∀ {es ds} → Fn es ds → Maps es ds
fmaps []       = []
fmaps (f ∷ Fs) = (λ j i → I (f j) i) ∷ fmaps Fs

act-fn : ∀ {es ds} (F : Fn es ds) (X : Tensor ds) → act (fmaps F) X ≈ᵗ λ j → X (idx F j)
act-fn []       X tt       = refl
act-fn (_∷_ {d = d} f Fs) X (j , js) = begin
  sum {d} (λ i → I (f j) i * act (fmaps Fs) (tail-at X i) js)
    ≈⟨ sum-cong-≋ {d} (λ i → *-cong refl (act-fn Fs (tail-at X i) js)) ⟩
  sum {d} (λ i → I (f j) i * X (i , idx Fs js))
    ≈⟨ delta-left (f j) (λ i → X (i , idx Fs js)) ⟩
  X (f j , idx Fs js) ∎

-- Substitution of indices is a restriction.
restricts-fn : ∀ {es ds} (F : Fn es ds) {X : Tensor ds} {Y : Tensor es} →
  (∀ j → X (idx F j) ≈ Y j) → Restricts X Y
restricts-fn F e = restricts (fmaps F) (λ j → trans (act-fn F _ j) (e j))
