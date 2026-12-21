{-# OPTIONS --safe --without-K #-}
-- Zero extension along an injective coordinate change on each leg.
--
-- Injs ls ss supplies, leg by leg, an injection e : Fin m → Fin n.
-- scatterMaps puts SelectionScatter's scatter matrix (Matrix n m) on that
-- leg, and zero-extend es T = Tensor.Finite.act (scatterMaps es) T.
-- on-image says the extension copies T along apply; off-image says it is
-- 0# at every index outside that image.
--
-- Restricts T (zero-extend es T) pads the unpadded tensor. This is the
-- opposite of GroupedWordProjection.grouped-word-projection, which restricts
-- a large tensor onto a small one. No direct sum and no price.
--
-- The head of on-image is SelectionScatter.extend-hit. Each off-image
-- summand is 0# by I-off, or by the tail induction and zeroʳ. Elementary,
-- not a port of a formal source.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.ScatterRestriction {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)
open import Tensor.Index using (Shape; Index)
import Tensor.Finite R as TF
open TF using (Tensor; Maps; act; tail-at; _≈ᵗ_; I; sum-cong-≋; sum-zero)
open import Tensor.Restriction R using (Restricts; restricts)
open import Arithmetic.SelectionScatter R using (module Injective; I-off)

data Injs : Shape → Shape → Set where
  []  : Injs [] []
  _∷_ : ∀ {n m ns ms} →
        Σ (Fin m → Fin n) (λ e → ∀ {i i′} → e i ≡ e i′ → i ≡ i′) →
        Injs ns ms →
        Injs (n ∷ ns) (m ∷ ms)

apply : ∀ {ls ss} → Injs ls ss → Index ss → Index ls
apply []                tt       = tt
apply ((e , _) ∷ es)    (i , is) = e i , apply es is

scatterMaps : ∀ {ls ss} → Injs ls ss → Maps ls ss
scatterMaps []               = TF.[]
scatterMaps ((e , inj) ∷ es) = Injective.scatter e inj TF.∷ scatterMaps es

zero-extend : ∀ {ls ss} → Injs ls ss → Tensor ss → Tensor ls
zero-extend es T = act (scatterMaps es) T

on-image : ∀ {ls ss} (es : Injs ls ss) (T : Tensor ss) (i : Index ss) →
           zero-extend es T (apply es i) ≈ T i
on-image []             T tt       = refl
on-image ((e , inj) ∷ es) T (i₀ , is) =
  trans (Injective.extend-hit e inj (λ i → act (scatterMaps es) (tail-at T i) (apply es is)) i₀)
        (on-image es (tail-at T i₀) is)

off-image : ∀ {ls ss} (es : Injs ls ss) (T : Tensor ss) (j : Index ls) →
            (∀ i → apply es i ≢ j) → zero-extend es T j ≈ 0#
off-image [] T tt miss = ⊥-elim (miss tt P.refl)
off-image (_∷_ {m = m} (e , inj) es) T (j₀ , js) miss =
  trans (sum-cong-≋ {m} summand) (sum-zero m)
  where
  miss-tail : ∀ i → j₀ ≡ e i → ∀ is → apply es is ≢ js
  miss-tail i eq is eqt = miss (i , is) (P.cong₂ _,_ (P.sym eq) eqt)

  summand : ∀ i → I j₀ (e i) * act (scatterMaps es) (tail-at T i) js ≈ 0#
  summand i = body (j₀ ≟ e i)
    where
    body : Dec (j₀ ≡ e i) → I j₀ (e i) * act (scatterMaps es) (tail-at T i) js ≈ 0#
    body (no ne)  = trans (*-congʳ (I-off ne)) (zeroˡ _)
    body (yes eq) =
      trans (*-congˡ (off-image es (tail-at T i) js (miss-tail i eq))) (zeroʳ _)

zero-extend-restricts : ∀ {ls ss} (es : Injs ls ss) (T : Tensor ss) →
                        Restricts T (zero-extend es T)
zero-extend-restricts es T = restricts (scatterMaps es) (λ _ → refl)
