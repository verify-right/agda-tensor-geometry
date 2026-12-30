{-# OPTIONS --safe --without-K #-}
-- Keep the laws opaque during cone evaluation. The operations and the
-- slack relation must remain transparent for pattern matching on pairs.
module Algebra.PolyCertRing where

open import Algebra.Bundles using (CommutativeSemiring; CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing)
import Algebra.GrothendieckRing as GR
open import Level using (_⊔_)

module _ {c ℓ} (R : CommutativeSemiring c ℓ) where
  private
    abstract
      laws : IsCommutativeRing (GR._≈ᴳ_ R) (GR._+ᴳ_ R) (GR._*ᴳ_ R) (GR.-ᴳ_ R) (GR.0ᴳ R) (GR.1ᴳ R)
      laws = CommutativeRing.isCommutativeRing (GR.grothendieck R)

  completion : CommutativeRing c (c ⊔ ℓ)
  completion = record
    { Carrier = GR.G R
    ; _≈_ = GR._≈ᴳ_ R
    ; _+_ = GR._+ᴳ_ R
    ; _*_ = GR._*ᴳ_ R
    ; -_ = GR.-ᴳ_ R
    ; 0# = GR.0ᴳ R
    ; 1# = GR.1ᴳ R
    ; isCommutativeRing = laws
    }
