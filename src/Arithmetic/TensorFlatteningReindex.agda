{-# OPTIONS --safe --without-K #-}
-- Flattening rank is invariant under a relabelling of indices that respects a cut.
--
-- Let u : Index es → Index ds be any index map, bs a selection of the legs ds and cs a selection of the
-- legs es.  `CutMaps u bs cs` says that u maps the merge of a row index r and a column index c to the merge
-- of a row index ρ′ r and a column index γ′ c, and that ρ′, γ′ have the sections ρ, γ:
--
--   u (merge cs r c) ≡ merge bs (ρ′ r) (γ′ c),   ρ′ (ρ r) ≡ r,   γ′ (γ c) ≡ c.
--
-- Then the flattening of T ∘ u across cs is the flattening of T across bs with its rows and columns
-- reindexed by ρ′, γ′, and conversely T = (T ∘ u) reindexed by ρ, γ.  Reindexing does not increase rank
-- (`Arithmetic.RationalRankMono.rank-reindex`), so
--
--   rk cs (T ∘ u) ≡ rk bs T                                                     (`rk-cut`).
--
-- `CutMaps` is closed under composition (`∘ᶜ`).  The same pattern, for one elementary u, is
-- `Arithmetic.TensorFlatteningSplice.rank-splice`.
module Arithmetic.TensorFlatteningReindex where

open import Data.Nat.Properties using (≤-antisym)
open import Data.Product.Base using (_,_)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.TensorFlattening
open import Arithmetic.RationalRankMono using (rank-reindex; rank-cong)
open import Tensor.Finite QS using (Tensor)

record CutMaps {ds es : Shape} (u : Index es → Index ds) (bs : Sel ds) (cs : Sel es) : Set where
  field
    ρ′ : Index (inS es cs) → Index (inS ds bs)
    γ′ : Index (outS es cs) → Index (outS ds bs)
    ρ : Index (inS ds bs) → Index (inS es cs)
    γ : Index (outS ds bs) → Index (outS es cs)
    ρ′ρ : ∀ r → ρ′ (ρ r) ≡ r
    γ′γ : ∀ c → γ′ (γ c) ≡ c
    law : ∀ r c → u (merge es cs r c) ≡ merge ds bs (ρ′ r) (γ′ c)

open CutMaps public

idᶜ : ∀ {ds} (bs : Sel ds) → CutMaps id bs bs
idᶜ bs = record { ρ′ = id ; γ′ = id ; ρ = id ; γ = id ; ρ′ρ = λ _ → refl ; γ′γ = λ _ → refl ; law = λ _ _ → refl }

-- Composition: first u : es → ds on the left, then v : fs → es.
infixr 9 _∘ᶜ_
_∘ᶜ_ : ∀ {ds es fs} {u : Index es → Index ds} {v : Index fs → Index es} {bs : Sel ds} {cs : Sel es} {ds′ : Sel fs} →
  CutMaps u bs cs → CutMaps v cs ds′ → CutMaps (u ∘ v) bs ds′
_∘ᶜ_ {u = u} {v} {bs} {cs} {ds′} M N = record
  { ρ′ = ρ′ M ∘ ρ′ N
  ; γ′ = γ′ M ∘ γ′ N
  ; ρ = ρ N ∘ ρ M
  ; γ = γ N ∘ γ M
  ; ρ′ρ = λ r → trans (cong (ρ′ M) (ρ′ρ N (ρ M r))) (ρ′ρ M r)
  ; γ′γ = λ c → trans (cong (γ′ M) (γ′γ N (γ M c))) (γ′γ M c)
  ; law = λ r c → trans (cong u (law N r c)) (law M (ρ′ N r) (γ′ N c))
  }

module _ {ds es : Shape} {u : Index es → Index ds} {bs : Sel ds} {cs : Sel es} (M : CutMaps u bs cs) (T : Tensor ds) where
  private
    A = Flat bs T
    A′ = Flat cs (T ∘ u)

    f = λ i → idx _ (ρ′ M (enum _ i))
    g = λ j → idx _ (γ′ M (enum _ j))
    f′ = λ i → idx _ (ρ M (enum _ i))
    g′ = λ j → idx _ (γ M (enum _ j))

    down : ∀ i j → A′ i j ≡ A (f i) (g j)
    down i j = trans (cong T (law M _ _))
      (sym (cong₂ (flatI bs T) (enum-idx _ _) (enum-idx _ _)))

    up : ∀ i j → A′ (f′ i) (g′ j) ≡ A i j
    up i j = trans (cong T (law M _ _))
      (cong T (cong₂ (merge _ bs) (trans (cong (ρ′ M) (enum-idx _ _)) (ρ′ρ M _))
                                  (trans (cong (γ′ M) (enum-idx _ _)) (γ′γ M _))))

    below = rank-reindex f g A (rk-cert bs T) (rank-cong down (rk-cert cs (T ∘ u)))
    above = rank-reindex f′ g′ A′ (rk-cert cs (T ∘ u)) (rank-cong (λ i j → sym (up i j)) (rk-cert bs T))

  rk-cut : rk cs (T ∘ u) ≡ rk bs T
  rk-cut = ≤-antisym below above
