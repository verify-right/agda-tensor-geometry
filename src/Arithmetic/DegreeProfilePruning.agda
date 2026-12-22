{-# OPTIONS --safe --without-K #-}
-- Eliminating degree profiles that use an excluded exponent.
--
-- `Arithmetic.MapCoefficient.expand h As` writes the degree-h coefficient of the
-- action of polynomial matrices as a sum over slots, and
-- `Arithmetic.DegreeProfileExpansion` identifies slot `encode p` with the
-- exponent vector (degree profile) p: that slot acts by the coefficient matrices
-- of the legs taken at the exponents of p (`expand-maps`).
--
-- Here the caller supplies, for each leg, a *support*: a predicate `Supp` on
-- exponents together with a proof that the coefficient matrix of that leg is the
-- zero matrix at every exponent outside `Supp` (`LegSupport`, `Supports`). No
-- equality of ring elements is tested and no membership is decided; `Outside`
-- is a witness, supplied by the caller, that the profile leaves the support of
-- some leg.
--
-- Result (`profile-zero`): a profile that leaves one leg's support names a slot
-- whose maps act by the zero tensor, on every input tensor and at every output
-- index. The proof turns the supplied zero coefficients into a zero matrix in
-- the spine of `Tensor.Finite.act` and appeals to
-- `Arithmetic.VanishingLeg.zero-head`; a zero further down the spine is handled
-- by `act-tail-zero` below, one leg at a time, which is the step of
-- `VanishingLeg.zero-later` taken on the tail (`zero-later` is its depth-one
-- instance).
--
-- Corollary (`pruned-restriction`): given an injection of the surviving slots
-- and, for every slot outside its image, a witness that the slot's profile is
-- excluded, `Arithmetic.ActiveSlotRestriction.active-slot-restriction` presents
-- the degree-h coefficient as a restriction of the r active copies of T. The
-- surviving profiles are supplied, not searched for.
--
-- Distinct profiles of the same total degree contribute to the same
-- coefficient; nothing here claims a coefficient determines a profile.
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.DegreeProfilePruning {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
open Tensor.Coefficients.Laws L using (C; coeff)
open import Tensor.Finite R
import Tensor.Finite P as F
open import Tensor.Zero R using (IsZero)
open import Tensor.Extraction R P L using (slots)
open import Tensor.Restriction R using (Restricts)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_)
open import Arithmetic.VanishingLeg R using (zero-head)
open import Arithmetic.MapCoefficient R P L using (expand)
open import Arithmetic.ActiveSlotRestriction R P L using (ZeroOutside; active-slot-restriction)
open import Arithmetic.DegreeProfileExpansion R P L
  using (Profile; exponents; select; encode; decode; encode-decode; expand-act)
import Matrix.Base semiring as M
open import Level using (Level; _⊔_; suc)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_; length)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Data.Vec.Base as V
open V using (Vec)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; subst)

private
  lift : ∀ {ds} → Tensor ds → F.Tensor ds
  lift T i = C (T i)

------------------------------------------------------------------------
-- A zero leg of the action spine, located at an arbitrary depth

private
  -- A head matrix with zero entries, rather than the literal zero matrix.
  head-zero : ∀ {e d es ds} (B : M.Matrix e d) (As : Maps es ds) (T : Tensor (d ∷ ds)) →
    (∀ j i → B j i ≈ 0#) → IsZero (act (B ∷ As) T)
  head-zero {e} {d} B As T z x =
    trans (act-cong {As′ = M.O {e} {d} ∷ As} {S = T} {T = T} (z ∷ ≋ᵐ-refl) (λ _ → refl) x)
          (zero-head As T x)

  -- If the tail acts by zero on every slice of T, so does the whole spine:
  -- every summand of the defining sum of `act` carries a zero factor.
  act-tail-zero : ∀ {e d es ds} (A : M.Matrix e d) (As : Maps es ds) (T : Tensor (d ∷ ds)) →
    (∀ i → IsZero (act As (tail-at T i))) → IsZero (act (A ∷ As) T)
  act-tail-zero {d = d} A As T z (j , js) = trans
    (sum-cong-≋ {d} (λ i → trans (*-cong refl (z i js)) (zeroʳ (A j i))))
    (sum-zero d)

------------------------------------------------------------------------
-- Supports supplied by the caller

-- The exponents at which the coefficient matrix of one leg may be nonzero.
-- `off` is the caller's proof that it is the zero matrix elsewhere.
record LegSupport {p : Level} {e d} (A : F.Matrix e d) : Set (c ⊔ ℓ ⊔ suc p) where
  field
    Supp : ℕ → Set p
    off  : ∀ {n} → ¬ Supp n → ∀ j i → coeff (A j i) n ≈ 0#

open LegSupport public using (Supp; off)

-- One support per leg.
data Supports {p : Level} : ∀ {es ds} → F.Maps es ds → Set (c ⊔ ℓ ⊔ suc p) where
  []  : Supports F.[]
  _∷_ : ∀ {e d es ds} {A : F.Matrix e d} {As : F.Maps es ds} →
        LegSupport {p} A → Supports {p} As → Supports {p} (A F.∷ As)

-- The exponent vector leaves the support of some leg.
data Outside {p : Level} : ∀ {es ds} {As : F.Maps es ds} → Supports {p} As → Vec ℕ (length ds) → Set (c ⊔ ℓ ⊔ suc p) where
  here  : ∀ {e d es ds} {A : F.Matrix e d} {As : F.Maps es ds}
          {S : LegSupport {p} A} {Ss : Supports {p} As} {n v} →
          ¬ Supp S n → Outside {p} (S ∷ Ss) (n V.∷ v)
  there : ∀ {e d es ds} {A : F.Matrix e d} {As : F.Maps es ds}
          {S : LegSupport {p} A} {Ss : Supports {p} As} {n v} →
          Outside {p} Ss v → Outside {p} (S ∷ Ss) (n V.∷ v)

------------------------------------------------------------------------
-- Excluded exponents annihilate the selected action

-- The matrices selected by an excluded exponent vector act by the zero tensor.
select-zero : ∀ {p es ds} {As : F.Maps es ds} (Ss : Supports {p} As)
  {v : Vec ℕ (length ds)} → Outside Ss v → (T : Tensor ds) →
  IsZero (act (select As v) T)
select-zero {As = A F.∷ As} (S ∷ Ss) (here {n = n} {v = v} no) T =
  head-zero (λ j i → coeff (A j i) n) (select As v) T (off S no)
select-zero {As = A F.∷ As} (S ∷ Ss) (there {n = n} {v = v} o) T =
  act-tail-zero (λ j i → coeff (A j i) n) (select As v) T
    (λ i → select-zero Ss o (tail-at T i))

-- A profile that uses an excluded exponent names a slot of `expand` whose maps
-- act by the zero tensor, on every input tensor and at every output index.
profile-zero : ∀ {p d ds es t} (As : F.Maps es (d ∷ ds)) (Ss : Supports {p} As)
  (q : Profile (length ds) t) → Outside Ss (exponents q) → (T : Tensor (d ∷ ds)) →
  IsZero (act (proj₁ (expand t As) (encode q)) T)
profile-zero As Ss q o T x =
  trans (expand-act As q T x) (select-zero Ss o T x)

------------------------------------------------------------------------
-- Restricting to the surviving slots

-- The surviving slots are supplied as an injection; every slot outside its
-- image must come with a witness that its profile is excluded.
pruned-restriction : ∀ {p d ds es r} h (As : F.Maps es (d ∷ ds)) (Ss : Supports {p} As)
  (T : Tensor (d ∷ ds)) (e : Fin r → Fin (slots (length ds) h)) →
  (∀ {i j} → e i ≡ e j → i ≡ j) →
  (∀ j → (∀ i → j ≢ e i) → Outside Ss (exponents (decode (length ds) h j))) →
  Restricts (⟨ r ⟩⊗ T) (λ x → coeff (F.act As (lift T) x) h)
pruned-restriction {ds = ds} h As Ss T e einj excluded =
  active-slot-restriction h As T e einj zero-outside
  where
  zero-outside : ZeroOutside h As T e
  zero-outside j ne x = subst
    (λ k → act (proj₁ (expand h As) k) T x ≈ 0#)
    (encode-decode (length ds) h j)
    (profile-zero As Ss (decode (length ds) h j) (excluded j ne) T x)
