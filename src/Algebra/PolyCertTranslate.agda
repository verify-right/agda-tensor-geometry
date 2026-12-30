{-# OPTIONS --safe --without-K #-}
-- Evaluate a refutation in the Grothendieck ring. Only the original
-- rows need semiring witnesses. The extra row is split off first.
module Algebra.PolyCertTranslate where

open import Algebra.Bundles using (CommutativeSemiring; CommutativeRing)
open import Algebra.StrassenPreorder using (natCast; IsStrassenPreorder)
import Algebra.GrothendieckRing as GR
open import Algebra.PolyCertRing using (completion)
import Algebra.PolyCertCone as C
open import Algebra.PolyCertCompile using (ι-val)
open import Algebra.PolyCertInterval using (lit)
open import Algebra.PolyCertFold using (fold-nn; fold-cone)
import Algebra.PolyCertEval as E
open import Algebra.PolyCertDischarge using (discharge)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Level using (_⊔_)
open import Relation.Binary.Core using (Rel)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ)
         {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′} (S : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R using (Carrier; _*_; 1#; 0#)
  private
    K = completion R
    G = GR.G R
    ι = GR.ι R
    _-_ : G → G → G
    a - b = GR._+ᴳ_ R a (GR.-ᴳ_ R b)
    _≈_ = GR._≈ᴳ_ R
    sym = GR.≈ᴳ-sym R
    trans = GR.≈ᴳ-trans R
    -‿cong = GR.neg-cong R
    CS = CommutativeRing.commutativeSemiring (completion R)

  cast-nat : ∀ k → natCast CS k ≈ E.natG R S k
  cast-nat k = trans (ι-val R S (λ (_ : ℕ) → 1#) (lit k)) (sym (E.ι-nat R S k))

  module _ {I : Set} (x : I → G) (image : ∀ i → Σ Carrier λ a → x i ≈ ι a) where
    private
      translate-nn : ∀ {D a} → C.Nn K x D a → E.NnG R S x image D a
      translate-nn = fold-nn K x (E.NnG R S x image)
        (λ k → E.nn-resp (sym (cast-nat k)) (E.nn-nat k))
        E.nn-var E.nn-add E.nn-mul E.nn-resp

      translate : ∀ {Γ : G → Set (c ⊔ ℓ)} → (∀ {p} → Γ p → E.Rep R S p) →
        ∀ {q} → C.Cone K x Γ q → E.ConeG R S x image (E.Rep R S) q
      translate {Γ} rs = fold-cone K x (E.NnG R S x image) (E.ConeG R S x image (E.Rep R S))
        {Γ} translate-nn (λ r → E.row (rs r)) E.one E.add E.mulN E.resp

      finish : ∀ {Γ : G → Set (c ⊔ ℓ)} → (∀ {p} → Γ p → E.Rep R S p) →
        ∀ U V w → C.Split K x {Γ} (ι V - ι U) (GR.-ᴳ_ R (natCast CS (suc w))) →
        E.Bridge R S x image U V w
      finish rs U V w (P , D , a , cp , nd , eq) =
        E.bridge R S x image {Γ = E.Rep R S} {P} {D} {a} U V w (translate rs cp) (translate-nn nd)
          (trans (-‿cong (sym (cast-nat (suc w)))) eq) (λ r → r)

    extract : ∀ {Γ : G → Set (c ⊔ ℓ)} → (∀ a → 0# ≲ a) → (∀ {p} → Γ p → E.Rep R S p) →
      ∀ U V → 1# ≲ U → C.Ref K x (C._+row_ K x Γ (ι V - ι U)) →
      Σ Carrier λ k → (1# ≲ k) × ((V * k) ≲ (U * k))
    extract {Γ} least rs U V u (w , ref) =
      discharge R S x image least {U} {V} {w}
        (finish {Γ} rs U V w (C.split K x {Γ} {ι V - ι U} ref)) u
