{-# OPTIONS --safe --without-K #-}
-- Rays with lengths in K for every nonzero vector, and the scale invariance of
-- the boundary function φ of the finite Crofton price.
--
-- `mkRay`. Given a total length function `tl : ∀ v → Σ a. IsLenK v a` (for
-- K = Rad: `Arithmetic.RadicalUnionRoots.rad-total-length`), every nonzero
-- vector v is a `Ray` of `Arithmetic.CroftonPrice`: a nonzero vector has a
-- nonzero length, since a² = ι ‖v‖² and ‖v‖² = 0 forces v = 0.
--
-- `φV d v` is φ_d of the ray of v, and 0 at v = 0. It is defined on every
-- vector, so sums over sector lists need no nonzero side conditions.
-- `φV-ray`: φV d (vec R) ≈ φ d R for every ray R, whatever length it carries.
--
-- Theorem `φ-scale`. If vec B = c·vec A with c ≥ 0 then φ d B ≈ φ d A: the
-- boundary value depends only on the direction of the ray. The lengths satisfy
-- ℓB = ι c · ℓA (`Lengths.homogeneous` and uniqueness of lengths), and
--   ι(c·cross(A,d)) · ℓA = ι cross(A,d) · (ι c · ℓA).
module Arithmetic.CroftonRay where

open import Arithmetic.ConvexSplit using (Point; scale)
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonWeight using (crossℚ)
open import Arithmetic.EuclidLength using (norm²)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.RationalOrderedDomain
import Arithmetic.UnitChord Arithmetic.RationalOrderedDomain.ℚ-domain as UQ
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (≡-dec)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

zeroP : Point
zeroP = 0ℚ , 0ℚ

isZero? : (v : Point) → Dec (v ≡ zeroP)
isZero? v = ≡-dec QP._≟_ QP._≟_ v zeroP

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  open Lengths K E using (IsLenK; lengths; homogeneous)
  open IsLenK
  open CP.Frac
  Frac = CP.Frac K E
  Ray = CP.Ray K E
  infix 4 _≈_
  _≈_ = CP._≈_ K E
  fr = CP.fr K E
  φ = CP.φ K E

  -- a vector of length 0 is 0
  len-zero⇒ : ∀ {v a} → IsLenK v a → a ≡ 0# → v ≡ zeroP
  len-zero⇒ {x , y} l a0 = cong₂ _,_ (UQ.sq-sum-zero x y n0) (UQ.sq-sum-zero y x (trans (QP.+-comm (y ℚ.* y) (x ℚ.* x)) n0))
    where
    n0 : x ℚ.* x ℚ.+ y ℚ.* y ≡ 0ℚ
    n0 = ι-inj0 (trans (sym (square l)) (trans (cong (λ t → t * t) a0) (*-zeroˡ 0#)))

  zero⇒len0 : ∀ {v a} → IsLenK v a → v ≡ zeroP → a ≡ 0#
  zero⇒len0 {v} {a} l z with no-zero-divisors {a} {a} (trans (square l) (trans (cong (λ w → ι (norm² w)) z) ι-0))
  ... | inj₁ h = h
  ... | inj₂ h = h

  len≢0 : ∀ {v a} → IsLenK v a → v ≢ zeroP → a ≢ 0#
  len≢0 l nz a0 = nz (len-zero⇒ l a0)

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    mkRay : (v : Point) → v ≢ zeroP → Ray
    mkRay v nz = CP.ray v (proj₁ (tl v)) (proj₂ (tl v)) (len≢0 (proj₂ (tl v)) nz)

    φV-go : Point → (v : Point) → Dec (v ≡ zeroP) → Frac
    φV-go d v (yes _) = fr 0#
    φV-go d v (no nz) = φ d (mkRay v nz)

    φV : Point → Point → Frac
    φV d v = φV-go d v (isZero? v)

    φV-go-ray : ∀ d (R : Ray) (t : Dec (CP.Ray.vec R ≡ zeroP)) → φV-go d (CP.Ray.vec R) t ≈ φ d R
    φV-go-ray d R (yes z) = ⊥-elim (CP.Ray.len≢0 R (zero⇒len0 (CP.Ray.isLen R) z))
    φV-go-ray d R (no nz) = cong (λ t → ι (crossℚ (CP.Ray.vec R) d) * t) (LengthLaws.len-unique lengths (CP.Ray.isLen R) (proj₂ (tl (CP.Ray.vec R))))

    φV-ray : ∀ d (R : Ray) → φV d (CP.Ray.vec R) ≈ φ d R
    φV-ray d R = φV-go-ray d R (isZero? (CP.Ray.vec R))

  ------------------------------------------------------------------
  -- Scale invariance

  -- ℓ(c·A) = ι c · ℓA for c ≥ 0
  len-scale : ∀ (A B : Ray) c → 0ℚ ≤ℚ c → CP.Ray.vec B ≡ scale c (CP.Ray.vec A) → CP.Ray.len B ≡ ι c * CP.Ray.len A
  len-scale A B c 0≤c eq =
    LengthLaws.len-unique lengths (CP.Ray.isLen B)
      (subst (λ v → IsLenK v (ι c * CP.Ray.len A)) (sym eq) (Homogeneous.scale-len homogeneous 0≤c (CP.Ray.isLen A)))

  φ-scale : ∀ d (A B : Ray) c → 0ℚ ≤ℚ c → CP.Ray.vec B ≡ scale c (CP.Ray.vec A) → φ d B ≈ φ d A
  φ-scale d A B c 0≤c eq = trans (cong (λ v → ι (crossℚ v d) * CP.Ray.len A) eq)
    (trans (cong (λ x → x * CP.Ray.len A) (cross-scale c (CP.Ray.vec A) d))
      (trans (sw (ι c) (ι (crossℚ (CP.Ray.vec A) d)) (CP.Ray.len A))
        (cong (λ t → ι (crossℚ (CP.Ray.vec A) d) * t) (sym (len-scale A B c 0≤c eq)))))
    where
    cross-scale : ∀ c A d → ι (crossℚ (scale c A) d) ≡ ι c * ι (crossℚ A d)
    cross-scale c (a₁ , a₂) (d₁ , d₂) = trans (cong ι (cs c a₁ a₂ d₁ d₂)) (ι-* c _)
      where cs : ∀ c a₁ a₂ d₁ d₂ → (c ℚ.* a₁) ℚ.* d₂ ℚ.- (c ℚ.* a₂) ℚ.* d₁ ≡ c ℚ.* (a₁ ℚ.* d₂ ℚ.- a₂ ℚ.* d₁)
            cs = solve-∀
    sw : ∀ c x l → (c * x) * l ≡ x * (c * l)
    sw = λ c x l → solve 3 (λ c x l → ((c :* x) :* l) := (x :* (c :* l))) refl c x l
