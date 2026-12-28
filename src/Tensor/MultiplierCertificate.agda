{-# OPTIONS --safe --without-K #-}
-- Multiplier certificates: implied bounds from finitely many given bounds.
--
-- Given bounds (aᵢ, xᵢ), i < s, mean F aᵢ ≤ xᵢ.  A multiplier certificate for (a, x) is a list of
-- natural multipliers kᵢ, one for each given bound, and n with
--
--   a ⊗^ (n+1)  ≲  ⊠ᵢ (aᵢ ⊗^ kᵢ)       and       Πᵢ xᵢ ^ kᵢ  ≤  x ^ (n+1).
--
-- Written additively (V = (ℝ, +), F a = log of a rank), this is the Farkas certificate for the system
-- "F aᵢ ≤ xᵢ": nonnegative multipliers kᵢ/(n+1) with Σ kᵢ/(n+1) · xᵢ ≤ x and a ≲ᵃˢʸᵐᵖ Σ kᵢ/(n+1) · aᵢ.
--
-- Result:
--   multiplier-sound   every spectrum that obeys the given bounds satisfies F a ≤ x.
--                      (`certificate`: the certificate is also a `Tensor.RootBoundCertificate.Certificate`.)
-- Parameter `root-reflect` as in `Tensor.RootBoundCertificate`.  The converse, that implied bounds have
-- multiplier certificates, is the duality theorem and stays a hypothesis there.
-- Source: Fritz, arXiv:2003.13835, Thms 7.15 and 7.17, for the finite case of the implication
-- `(a, x) ≼ U` of `New/Seed/Tensor/Duality.lean`; Farkas' lemma: Schrijver, Theory of Linear and Integer
-- Programming, Cor. 7.1e (certificate side only).
open import Tensor.RestrictionSpectrum using (RestrictionAlgebra; OrderedMonoid)
open import Data.Nat.Base using (ℕ; zero; suc)
module Tensor.MultiplierCertificate (A : RestrictionAlgebra) (M : OrderedMonoid)
  (open RestrictionAlgebra A) (open OrderedMonoid M)
  (root-reflect : ∀ n {x y} → x ^ᵥ suc n ≤ᵥ y ^ᵥ suc n → x ≤ᵥ y) where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
import Data.Product.Base
open import Tensor.RootBoundCertificate A M root-reflect using (Bound; Certificate; given; unit; mul; weaken; root; Obeys; sound)
import Tensor.RestrictionSpectrum as RS

-- Weighted given bounds: a multiplier for each.
Weighted : Set
Weighted = List (ℕ × Bound)

tensorOf : Weighted → Tensor
tensorOf [] = ⟨ 1 ⟩
tensorOf ((k , a , x) ∷ ws) = (a ⊗^ k) ⊠ tensorOf ws

valueOf : Weighted → V
valueOf [] = 𝟏
valueOf ((k , a , x) ∷ ws) = (x ^ᵥ k) · valueOf ws

module _ (U : Bound → Set) where

  power : ∀ {a x} k → Certificate U a x → Certificate U (a ⊗^ k) (x ^ᵥ k)
  power zero c = unit
  power (suc k) c = mul c (power k c)

  -- The weighted product of given bounds is certified.
  weighted : ∀ ws → All (λ w → U (Data.Product.Base.proj₂ w)) ws → Certificate U (tensorOf ws) (valueOf ws)
  weighted [] [] = unit
  weighted ((k , b) ∷ ws) (u ∷ us) = mul (power k (given u)) (weighted ws us)

  record MultiplierCertificate (a : Tensor) (x : V) : Set where
    constructor multipliers
    field
      n : ℕ
      ws : Weighted
      from-given : All (λ w → U (Data.Product.Base.proj₂ w)) ws
      restriction : (a ⊗^ suc n) ≲ tensorOf ws
      bound : valueOf ws ≤ᵥ x ^ᵥ suc n

  certificate : ∀ {a x} → MultiplierCertificate a x → Certificate U a x
  certificate (multipliers n ws us r b) = root n (weaken r b (weighted ws us))

  multiplier-sound : (S : RS.Spectrum A M) → Obeys U (RS.Spectrum.F S) → ∀ {a x} →
    MultiplierCertificate a x → RS.Spectrum.F S a ≤ᵥ x
  multiplier-sound S obeys m = sound U S obeys (certificate m)
