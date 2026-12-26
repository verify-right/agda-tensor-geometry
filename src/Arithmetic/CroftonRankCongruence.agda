{-# OPTIONS --safe --without-K #-}

module Arithmetic.CroftonRankCongruence where

open import Data.Nat.Base using (ℕ)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonPrice using (cutTerms)
open import Arithmetic.CroftonSectors using (sectors; orderOn; _⊞_; _⊟_)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (concatMap-cong)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)

-- Extensionality of cut terms only requires agreement on rank queries.
cut-rank-cong : ∀ {W : Set} (r s : List Point → ℕ) → (∀ L → r L ≡ s L) →
  ∀ (w : Point → W) pre L → cutTerms r w _⊟_ pre L ≡ cutTerms s w _⊟_ pre L
cut-rank-cong r s eq w pre [] = refl
cut-rank-cong r s eq w pre (p ∷ []) = refl
cut-rank-cong r s eq w pre (p ∷ q ∷ ps) =
  cong₂ _∷_ (cong (_, w (q ⊟ p)) (eq next)) (cut-rank-cong r s eq w next (q ∷ ps))
  where next = pre ++ p ∷ []

module WithTotal (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where
  open CS.WithTotal K E tl using (wt)
  open TS.WithTotal K E tl using (price; sectorTerms)

  price-rank-cong : ∀ r s → (∀ L → r L ≡ s L) → ∀ sites → price r sites ≡ price s sites
  price-rank-cong r s eq sites = cong (TS.calibrate K E)
    (concatMap-cong {f = sectorTerms r sites} {g = sectorTerms s sites}
      (λ (a , b) → cut-rank-cong r s eq (λ g → wt g a b)
        [] (orderOn (a ⊞ b) sites)) (sectors sites))
