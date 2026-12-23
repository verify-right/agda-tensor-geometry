{-# OPTIONS --safe --without-K #-}
-- Sums of products of cylinders as a typed resource observation (`Algebra.ResourceObservation`).
--
-- Objects: functions Pt X → R up to pointwise equality. Grade: ℕ (number of terms). A witness of grade r is a
-- certificate `Cyl X f` with at most r terms.
--   * Addition is `Closed₂` with grade r + r′ (`add`); with the constant 0 (empty term list) it is `Additive`.
--   * Pointwise multiplication is `Closed₂` with grade r · r′ (`mul`).
--   * Blockwise substitution keeps the grade (`Closed₁`, `block-substitute`).
-- Not claimed: a bound for substitutions that mix blocks (see `Tensor.CylinderExample`).
open import Algebra.Bundles using (CommutativeRing)
module Tensor.CylinderObservation {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; length)
import Data.List.Properties as LP
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Tensor.Cylinder R
open import Algebra.PoMonoid
open import Algebra.ResourceObservation

module _ {T : ℕ} (X : Fin T → Set) where

  FunSetoid : Setoid c ℓ
  FunSetoid = record
    { Carrier = Pt X → Carrier ; _≈_ = λ f g → ∀ x → f x ≈ g x
    ; isEquivalence = record { refl = λ _ → refl ; sym = λ e x → sym (e x) ; trans = λ e f x → trans (e x) (f x) } }

  CylObs : Observation FunSetoid ℕ-po _
  CylObs = record
    { W = λ f r → Σ (Cyl X f) (λ k → length (terms k) ℕ.≤ r)
    ; W-cong = λ e (k , le) → cyl (terms k) (λ x → trans (sym (e x)) (sound k x)) , le
    ; relax = λ le (k , le′) → k , ℕP.≤-trans le′ le }

  cyl-cert : ∀ {f} (k : Cyl X f) → Observation.W CylObs f (length (terms k))
  cyl-cert k = k , ℕP.≤-refl

  zeroCyl : Cyl X (λ _ → 0#)
  zeroCyl = cyl [] (λ _ → refl)

  Cyl-Additive : Additive CylObs
  Cyl-Additive = record
    { op = λ f g x → f x + g x ; e = λ _ → 0#
    ; op-cong = λ e f x → +-cong (e x) (f x)
    ; op-assoc = λ f g h x → +-assoc _ _ _
    ; op-idˡ = λ f x → +-identityˡ _ ; op-idʳ = λ f x → +-identityʳ _
    ; closed = record { compose = λ { (k , a) (k′ , b) →
        add X k k′ , PE.subst (ℕ._≤ _) (PE.sym (LP.length-++ (terms k))) (ℕP.+-mono-≤ a b) } }
    ; unit = zeroCyl , ℕ.z≤n
    ; +-assoc = ℕP.+-assoc }

  Cyl-Mul : Closed₂ CylObs (λ f g x → f x * g x) ℕ._*_
  Cyl-Mul = record { compose = λ { (k , a) (k′ , b) →
    mul X k k′ , PE.subst (ℕ._≤ _) (PE.sym (length-mulCert X (terms k) (terms k′))) (ℕP.*-mono-≤ a b) } }

module _ {T : ℕ} {X Y : Fin T → Set} (φ : ∀ i → Y i → X i) where
  Cyl-Substitute : Closed₁ (CylObs X) (CylObs Y) (λ f y → f (substPt φ y)) (λ r → r)
  Cyl-Substitute = record { map = λ { (k , le) →
    block-substitute φ k , PE.subst (ℕ._≤ _) (PE.sym (length-block-substitute φ k)) le } }
