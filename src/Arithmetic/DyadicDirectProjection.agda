{-# OPTIONS --safe --without-K #-}
-- Projection selectors of a direct sum, and padding of copy counts.
--
-- For tensors of order ≥ 1 the direct sum `direct (leg z) S T` restricts to each summand by a selector
-- (a 0/1 matrix with one 1 in some rows, hence of height 0):
--
--     SelRestricts (direct z S T) S      (`SelRestricts-projL`)
--     SelRestricts (direct z S T) T      (`SelRestricts-projR`)
--
-- The selectors are the graphs of the block embeddings (`Tensor.Reindex.graph`), which read S and T
-- by `direct-inl` and `direct-inr`.  For order 0 the direct sum is the sum of
-- two scalars and no such restriction exists.
--
-- Padding.  Fewer copies are a restriction of more copies:  copies m′ S ⪰ copies m S for m ≤ m′
-- (`SelRestricts-copies-pad`).  The step from m+1 to m forgets the first copy; the base m = 0 maps onto an
-- empty first leg and needs no entries.
module Arithmetic.DyadicDirectProjection where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.DyadicRestriction using (copies; zipSuc)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts; SelRestricts-direct; SelRestricts-refl; SelRestricts-trans; SelMaps; Sel-cast)
import Arithmetic.DyadicRestrictionCoc as Coc
open import Arithmetic.DyadicCopiesDirect using (zmaps; SelMaps-zmaps; same-trans; same-sym; same-map-id)
open import Arithmetic.DirectEntry CS using (inlLegs; inrLegs; direct-inl; direct-inr)
open import Tensor.Reindex CS using (graph; restricts-along)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct)

private variable
  ds es fs : Shape

SelMaps-projL : (z : Zip _+ₙ_ ds es fs) → SelMaps (graph (inlLegs z))
SelMaps-projL end = Coc.[]
SelMaps-projL (leg {d} {e} z) = Sel-cast (_↑ˡ e) Coc.∷ SelMaps-projL z

SelMaps-projR : (z : Zip _+ₙ_ ds es fs) → SelMaps (graph (inrLegs z))
SelMaps-projR end = Coc.[]
SelMaps-projR (leg {d} {e} z) = Sel-cast (d ↑ʳ_) Coc.∷ SelMaps-projR z

SelRestricts-projL : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d ∷ ds)) (T : Tensor (e ∷ es)) →
  SelRestricts (direct (leg {d = d} {e = e} z) S T) S
SelRestricts-projL z S T = restricts-along (inlLegs (leg z)) (direct-inl z S T) , SelMaps-projL (leg z)

SelRestricts-projR : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d ∷ ds)) (T : Tensor (e ∷ es)) →
  SelRestricts (direct (leg {d = d} {e = e} z) S T) T
SelRestricts-projR z S T = restricts-along (inrLegs (leg z)) (direct-inr z S T) , SelMaps-projR (leg z)

------------------------------------------------------------------------
-- Fewer copies

SelRestricts-copies-pad : ∀ {m m′ d ds} → m ≤ m′ → (S : Tensor (d ∷ ds)) → SelRestricts (copies m′ S) (copies m S)
SelRestricts-copies-pad {m′ = n} {d} {ds} z≤n S = restricts (zmaps sh) (λ { ((), _) }) , SelMaps-zmaps sh
  where sh = same-trans (same-sym (same-map-id (zero ×ₙ_) (d ∷ ds))) (same-map-id (n ×ₙ_) (d ∷ ds))
SelRestricts-copies-pad {d = d} {ds} (s≤s {m} {n} p) S =
  SelRestricts-direct (zipSuc (d ∷ ds) n) (zipSuc (d ∷ ds) m) (SelRestricts-refl S) (SelRestricts-copies-pad p S)
