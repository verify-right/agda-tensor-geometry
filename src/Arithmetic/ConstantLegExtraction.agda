{-# OPTIONS --safe --without-K #-}
-- Deleting a degree-zero leg from the enumeration of degree profiles, while
-- keeping its map in the action.
--
-- `Arithmetic.MapCoefficient.expand h As` writes the degree-h coefficient of
-- the action of polynomial matrices as a sum over slots of `expand`, and
-- `Arithmetic.DegreeProfileExpansion` identifies slot `encode p` with the
-- degree profile p ("stars and bars": Stanley, Enumerative Combinatorics I,
-- 2nd ed., §1.2, Eq. (1.15), http://www.math.mit.edu/~rstan/ec/ec1.pdf).
-- `Arithmetic.DegreeProfilePruning.profile-zero` kills a slot whose profile
-- leaves a caller-supplied support.
--
-- Here the caller supplies, for the first leg A, a proof that its coefficient
-- matrix is the zero matrix at every positive exponent (a *constant* leg):
-- read as a `DegreeProfilePruning.LegSupport` whose support is degree 0
-- (`constant-support`). A degree profile p of the remaining legs, of the same
-- total degree, extends to a profile `low p` of all legs that puts the zero
-- exponent on the deleted leg; `Arithmetic.DegreeProfileExpansion.low` is
-- exactly this extension, and `expand-maps` already identifies its action
-- with the selected matrices, including the retained degree-zero matrix of
-- the deleted leg. Every profile that instead puts a positive exponent on the
-- deleted leg is excluded by `profile-zero` (`drop-constant-leg`).
--
-- The surviving profiles are therefore the degree profiles of the remaining
-- legs, and their count `slots n h` is one fewer leg's worth of slots than
-- the original `slots (suc n) h`; `Arithmetic.SlotCount.slots≡choose`
-- identifies both with binomial coefficients (`reduced-count`,
-- `original-count`).
--
-- When the deleted leg is the only leg, there is no remaining leg to carry a
-- profile: `Profile 0 h` is the single profile `one`, naming the only slot of
-- `expand`. At positive total degree that slot asks the deleted leg for a
-- positive exponent, so the action is the zero tensor (`positive-degree-zero`).
-- At total degree zero the slot keeps the degree-zero matrix of the leg,
-- by `expand-maps` directly (`degree-zero-retained`).
--
-- Nothing here replaces `MapCoefficient.expand` or `DegreeProfileExpansion`;
-- the retained action and the exponent bijection are already theirs. No ring
-- element is tested for being zero, and no slot is searched for: the caller
-- supplies the vanishing proof for positive exponents.
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.ConstantLegExtraction {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
open Tensor.Coefficients.Laws L using (C; coeff)
open import Tensor.Finite R
import Tensor.Finite P as F
open import Tensor.Zero R using (IsZero)
open import Tensor.Extraction R P L using (slots)
open import Tensor.Restriction R using (Restricts)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_)
open import Arithmetic.MapCoefficient R P L using (expand)
open import Arithmetic.DegreeProfileExpansion R P L
  using (Profile; one; low; raise; bump; exponents; select; encode; decode;
         decode-encode; encode-decode; exponents-injective; expand-maps)
import Arithmetic.DegreeProfilePruning R P L as Pruning
open Pruning using (LegSupport; Supports; Outside; here; profile-zero; pruned-restriction)
open import Arithmetic.SlotCount R P L using (slots≡choose)
open import Probability.FixedWeight using (choose)
open import Level using (0ℓ)
open import Data.Nat.Base as N using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.List.Base using ([]; _∷_; length)
open import Data.Fin.Base using (Fin)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Vec.Base as V
open import Data.Vec.Properties using (∷-injectiveʳ)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_; _≢_)

private
  lift : ∀ {ds} → Tensor ds → F.Tensor ds
  lift T i = C (T i)

------------------------------------------------------------------------
-- Supports built from the caller's data

-- A leg supported only in degree zero: its coefficient matrix is the zero
-- matrix at every positive exponent.
constant-support : ∀ {e d} {A : F.Matrix e d} →
  (∀ {k} → 0 N.< k → ∀ j i → coeff (A j i) k ≈ 0#) → LegSupport {0ℓ} A
constant-support pos-zero = record
  { Supp = λ k → k ≡ 0
  ; off  = λ ¬k≡0 → pos-zero (NP.n≢0⇒n>0 ¬k≡0)
  }

-- Every exponent is allowed: no leg is excluded on this account.
full-support : ∀ {e d} (A : F.Matrix e d) → LegSupport {0ℓ} A
full-support A = record { Supp = λ _ → ⊤ ; off = λ ¬⊤ _ _ → ⊥-elim (¬⊤ tt) }

full-supports : ∀ {es ds} (As : F.Maps es ds) → Supports {0ℓ} As
full-supports F.[]        = Pruning.[]
full-supports (A F.∷ As) = full-support A Pruning.∷ full-supports As

------------------------------------------------------------------------
-- Deleting the leg: at least one leg remains

-- `As` carries the remaining legs, `d′ ∷ ds₀` nonempty; the deleted leg A is
-- adjoined at the head. `n = length ds₀` is one fewer leg than the original
-- `suc n` tail legs of `A F.∷ As`.
module _ {e d d′ es ds₀} {A : F.Matrix e d} (As : F.Maps es (d′ ∷ ds₀))
  (pos-zero : ∀ {k} → 0 N.< k → ∀ j i → coeff (A j i) k ≈ 0#)
  (T : Tensor (d ∷ d′ ∷ ds₀)) (h : ℕ) where

  private
    n = length ds₀

    combined : F.Maps (e ∷ es) (d ∷ d′ ∷ ds₀)
    combined = A F.∷ As

    Ss : Supports {0ℓ} combined
    Ss = constant-support pos-zero Pruning.∷ full-supports As

    -- The remaining-leg profile, padded with a zero exponent on the deleted
    -- leg: exactly `Arithmetic.DegreeProfileExpansion.low`.
    inject : Fin (slots n h) → Fin (slots (suc n) h)
    inject j = encode (low (decode n h j))

    low-injective : (p q : Profile n h) → low p ≡ low q → p ≡ q
    low-injective p q eq =
      exponents-injective p q (∷-injectiveʳ (E.cong exponents eq))

    inject-injective : ∀ {i j} → inject i ≡ inject j → i ≡ j
    inject-injective {i} {j} eq =
      E.trans (E.sym (encode-decode n h i)) (E.trans (E.cong encode di≡dj) (encode-decode n h j))
      where
      lowdi≡lowdj : low (decode n h i) ≡ low (decode n h j)
      lowdi≡lowdj = E.trans (E.sym (decode-encode (low (decode n h i))))
        (E.trans (E.cong (decode (suc n) h) eq) (decode-encode (low (decode n h j))))

      di≡dj : decode n h i ≡ decode n h j
      di≡dj = low-injective (decode n h i) (decode n h j) lowdi≡lowdj

    -- Every profile of the full leg list either pads a remaining-leg profile
    -- with a zero exponent, or puts a positive exponent on the deleted leg.
    split : (q : Profile (suc n) h) →
      Σ (Profile n h) (λ q′ → q ≡ low q′) ⊎ Outside Ss (exponents q)
    split (low q′) = inj₁ (q′ , E.refl)
    split (raise q″) with exponents q″
    ... | _ V.∷ _ = inj₂ (here (λ ()))

    excluded : ∀ j → (∀ i → j ≢ inject i) → Outside Ss (exponents (decode (suc n) h j))
    excluded j ∉inject with split (decode (suc n) h j)
    ... | inj₂ o = o
    ... | inj₁ (q′ , eqq) = ⊥-elim (∉inject (encode q′) j≡inject)
      where
      j≡inject : j ≡ inject (encode q′)
      j≡inject = E.trans (E.sym (encode-decode (suc n) h j))
        (E.trans (E.cong encode eqq)
          (E.cong (λ w → encode (low w)) (E.sym (decode-encode q′))))

  -- The degree-h coefficient restricts to `slots n h` copies of T, one per
  -- degree profile of the remaining legs.
  drop-constant-leg : Restricts (⟨ slots n h ⟩⊗ T) (λ x → coeff (F.act combined (lift T) x) h)
  drop-constant-leg = pruned-restriction h combined Ss T inject inject-injective excluded

  -- Both copy counts, as binomial coefficients.
  reduced-count : slots n h ≡ choose (h N.+ n) n
  reduced-count = slots≡choose n h

  original-count : slots (suc n) h ≡ choose (h N.+ suc n) (suc n)
  original-count = slots≡choose (suc n) h

------------------------------------------------------------------------
-- Deleting the leg: it is the only leg

-- With no remaining leg, `Profile 0 h = one` is the single profile, naming
-- the one slot of `expand h (A F.∷ F.[])`.
module _ {e d} (A : F.Matrix e d)
  (pos-zero : ∀ {k} → 0 N.< k → ∀ j i → coeff (A j i) k ≈ 0#)
  (T : Tensor (d ∷ [])) where

  private
    Ss : Supports {0ℓ} (A F.∷ F.[])
    Ss = constant-support pos-zero Pruning.∷ Pruning.[]

  -- At positive total degree the only slot asks the leg for a positive
  -- exponent, which is excluded: the action is the zero tensor.
  positive-degree-zero : ∀ {h} → 0 N.< h →
    IsZero (act (proj₁ (expand h (A F.∷ F.[])) (encode (one {t = h}))) T)
  positive-degree-zero {h} h>0 =
    profile-zero (A F.∷ F.[]) Ss one (here (NP.n>0⇒n≢0 h>0)) T

  -- At total degree zero the only slot keeps the degree-zero matrix of A,
  -- by `expand-maps` directly.
  degree-zero-retained : proj₁ (expand 0 (A F.∷ F.[])) (encode (one {t = 0})) ≋ᵐ
    select (A F.∷ F.[]) (0 V.∷ V.[])
  degree-zero-retained = expand-maps (A F.∷ F.[]) one
