{-# OPTIONS --safe --without-K #-}
-- Legwise partial index maps as selector families, and their action on tensors:
--     act-sel   act (selMaps gs) T x ≡ maybe T 0 (gapp gs x)
-- A family `gs` of partial functions Fin e → Maybe (Fin d), one per leg, gives the selector matrices
-- `rowOf (g j)`.  The action at x is the entry of T at the combined index, or 0 when some leg is undefined.
-- This reduces pointwise laws for restrictions by selectors to equalities of index functions.
module Arithmetic.DyadicRestrictionOtimes2 where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; nothing; just; maybe′)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (Fin)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Algebra.Bundles using (CommutativeSemiring)
open import Tensor.Finite CS
import Matrix.Base (CommutativeSemiring.semiring CS) as MB

-- Partial index maps, one per leg.
data Pf : Shape → Shape → Set where
  []  : Pf [] []
  _∷_ : ∀ {e d es ds} → (Fin e → Maybe (Fin d)) → Pf es ds → Pf (e ∷ es) (d ∷ ds)

selMaps : ∀ {es ds} → Pf es ds → Maps es ds
selMaps []        = []
selMaps (g ∷ gs) = (λ j → rowOf (g j)) ∷ selMaps gs

SelMaps-selMaps : ∀ {es ds} (gs : Pf es ds) → SelMaps (selMaps gs)
SelMaps-selMaps []        = []
SelMaps-selMaps (g ∷ gs) = (λ j → g j , λ l → refl) ∷ SelMaps-selMaps gs

consM : ∀ {d ds} → Maybe (Fin d) → Maybe (Index ds) → Maybe (Index (d ∷ ds))
consM (just i) (just is) = just (i , is)
consM _        _         = nothing

gapp : ∀ {es ds} → Pf es ds → Index es → Maybe (Index ds)
gapp []        tt       = just tt
gapp (g ∷ gs) (j , js) = consM (g j) (gapp gs js)

private
  entry : ∀ {ds} → Tensor ds → Maybe (Index ds) → ℚ
  entry T = maybe′ T 0ℚ

  sum-row : ∀ {d ds} (T : Tensor (d ∷ ds)) (o : Maybe (Fin d)) (m : Maybe (Index ds)) →
    MB.sum (λ i → rowOf o i ℚ.* entry (tail-at T i) m) ≡ entry T (consM o m)
  sum-row {d} T nothing  m = trans (MB.sum-cong-≋ {d} (λ i → QP.*-zeroˡ (entry (tail-at T i) m))) (MB.sum-zero d)
  sum-row {d} T (just i₀) nothing =
    trans (MB.sum-cong-≋ {d} (λ i → trans (cong (rowOf (just i₀) i ℚ.*_) refl) (QP.*-zeroʳ (rowOf (just i₀) i)))) (MB.sum-zero d)
  sum-row T (just i₀) (just is) = MB.delta-left i₀ (λ i → T (i , is))

act-sel : ∀ {es ds} (gs : Pf es ds) (T : Tensor ds) (x : Index es) →
  act (selMaps gs) T x ≡ maybe′ T 0ℚ (gapp gs x)
act-sel []        T tt       = refl
act-sel {_} {d ∷ _} (g ∷ gs) T (j , js) =
  trans (MB.sum-cong-≋ {d} {λ i → rowOf (g j) i ℚ.* act (selMaps gs) (tail-at T i) js}
                           {λ i → rowOf (g j) i ℚ.* entry (tail-at T i) (gapp gs js)}
          (λ i → cong (rowOf (g j) i ℚ.*_) (act-sel gs (tail-at T i) js)))
        (sum-row T (g j) (gapp gs js))
