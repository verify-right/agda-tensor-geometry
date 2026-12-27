{-# OPTIONS --safe --without-K #-}
-- Every tensor restricts to the empty EPR array.
--
-- `EprM P 0` has dimension 0 on each marked leg, so it has no entries when P marks at least one leg;
-- every family of maps is then a restriction witness.  With `pairF-marks` this covers the case
-- R_I(T) = 0 of Corollary 3.3: a crossing pair always has its first leg marked, and a cut of rank 0
-- needs the size m = 0.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.EPRMaskZero {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (0#)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.EPRMask R using (EprM; Pshape)
open import Tensor.EPRPairF R using (pairF)

-- All maps zero, from the shape of an array with marked legs to the shape of the tensor.
zeroMaps : ∀ fs (P : Mask fs) (m : ℕ) → Maps (Pshape fs P m) fs
zeroMaps []        _        m = []
zeroMaps (d ∷ fs)  (b , P)  m = (λ _ _ → 0#) ∷ zeroMaps fs P m

-- A marked leg has dimension 0, so no index exists.
no-index : ∀ fs (P : Mask fs) (i : Fin (length fs)) → maskAt fs P i ≡ true → Index (Pshape fs P 0) → ⊥
no-index []        _           ()
no-index (d ∷ fs)  (true  , P) zero    refl (() , _)
no-index (d ∷ fs)  (b     , P) (suc i) e    (_ , x) = no-index fs P i e x

restricts-empty : ∀ {fs} (T : Tensor fs) (P : Mask fs) (i : Fin (length fs)) → maskAt fs P i ≡ true →
  Restricts T (EprM P 0)
restricts-empty {fs} T P i e = restricts (zeroMaps fs P 0) (λ x → ⊥-elim (no-index fs P i e x))

unit-marks : ∀ fs (i : Fin (length fs)) → maskAt fs (unitMask fs i) i ≡ true
unit-marks []        ()
unit-marks (d ∷ fs)  zero    = refl
unit-marks (d ∷ fs)  (suc i) = unit-marks fs i

-- The first leg of a crossing pair is marked.
pairF-marks : ∀ fs (i j : Fin (length fs)) → maskAt fs (pairF fs i j) i ≡ true
pairF-marks []        ()
pairF-marks (d ∷ fs)  zero    zero    = refl
pairF-marks (d ∷ fs)  zero    (suc j) = refl
pairF-marks (d ∷ fs)  (suc i) zero    = unit-marks fs i
pairF-marks (d ∷ fs)  (suc i) (suc j) = pairF-marks fs i j
