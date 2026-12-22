{-# OPTIONS --safe --without-K #-}
-- A degree profile forced by per-leg lower degrees.
--
-- `Arithmetic.MapCoefficient.expand h As` writes the degree-h coefficient of the
-- action of polynomial matrices as a sum over slots, and
-- `Arithmetic.DegreeProfileExpansion` identifies slot `encode p` with the
-- exponent vector p, acting by the coefficient matrices of the legs taken at the
-- exponents of p (`expand-maps`, `coeff-profiles`).
--
-- Here the caller supplies, for each leg, a lower degree dᵢ together with a
-- proof that the coefficient matrix of that leg is the zero matrix at every
-- exponent strictly below dᵢ (`LowerDegrees`). The total degree considered is
-- h = d₀ + ⋯ + dₙ₋₁ = `total d`.
--
-- Mathematical content: an exponent vector v with the same total as d either
-- falls strictly below d on some leg, or dominates d entrywise
-- (`below-or-dominates`, by comparing one entry at a time); entrywise
-- domination together with equal totals forces v = d (`dominates-≡`, by
-- antisymmetry and cancellation of addition). So d is the only exponent vector
-- of total h that stays within every leg's range, and
-- `Arithmetic.DegreeProfilePruning.select-zero` kills every other profile.
--
-- Results:
--   * `coefficient-at-profile`: the degree-h coefficient of the action equals
--     the action of the single selected family `select As d`.
--   * `unique-degree-restriction`: the degree-h coefficient is a restriction of
--     one copy of T, namely `pruned-restriction` with the injection that names
--     the slot `encode (build d)` and nothing else.
--
-- No ring element is tested for being zero and no slot is searched for: the
-- lower degrees and their vanishing proofs are supplied by the caller. The
-- converse fails: a coefficient does not determine a profile, and without the
-- lower-degree hypotheses other profiles of total h contribute as well.
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.UniqueDegreeAction {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
open Tensor.Coefficients.Laws L using (C; coeff)
open import Tensor.Finite R
import Tensor.Finite P as F
open import Tensor.Extraction R P L using (slots)
open import Tensor.Restriction R using (Restricts)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_)
open import Arithmetic.SelectionScatter R using (sum-single)
open import Arithmetic.DegreeProfileExpansion R P L
  using (Profile; exponents; total; build; select; encode; decode;
         profile-total; exponents-surjective; exponents-injective;
         decode-encode; encode-decode; coeff-profiles)
import Arithmetic.DegreeProfilePruning R P L as Pruning
open Pruning using (LegSupport; Supports; Outside; Supp; off; select-zero; pruned-restriction)
open import Level using (0ℓ; _⊔_)
open import Data.Nat.Base as N using (ℕ)
import Data.Nat.Properties as NP
open import Data.List.Base using (_∷_; length)
open import Data.Fin.Base as Fin using (Fin)
import Data.Vec.Base as V
open V using (Vec)
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open PW using (Pointwise)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (yes; no)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_; _≢_)

private
  lift : ∀ {ds} → Tensor ds → F.Tensor ds
  lift T i = C (T i)

------------------------------------------------------------------------
-- Lower degrees supplied by the caller

-- One lower degree per leg: `below` says that the coefficient matrix of that
-- leg is the zero matrix at every exponent strictly below it.
data LowerDegrees : ∀ {es ds} → F.Maps es ds → Vec ℕ (length ds) → Set (c ⊔ ℓ) where
  []  : LowerDegrees F.[] V.[]
  _∷_ : ∀ {e d es ds} {A : F.Matrix e d} {As : F.Maps es ds} {k v} →
        (∀ {n} → n N.< k → ∀ j i → coeff (A j i) n ≈ 0#) →
        LowerDegrees As v → LowerDegrees (A F.∷ As) (k V.∷ v)

-- Reading each lower degree as a support: leg i may be nonzero only from
-- degree dᵢ upwards.
supports : ∀ {es ds} {As : F.Maps es ds} {d : Vec ℕ (length ds)} →
  LowerDegrees As d → Supports {0ℓ} As
supports []                    = Pruning.[]
supports (_∷_ {k = k} below l) =
  record { Supp = λ n → k N.≤ n ; off = λ ¬le → below (NP.≰⇒> ¬le) } Pruning.∷ supports l

------------------------------------------------------------------------
-- Exponent vectors of the same total: below d somewhere, or equal to d

-- Comparing one leg at a time. Either some leg asks for an exponent strictly
-- below its lower degree, which is exactly `Outside` for the supports above,
-- or every leg asks for at least its lower degree.
below-or-dominates : ∀ {es ds} {As : F.Maps es ds} {d : Vec ℕ (length ds)}
  (l : LowerDegrees As d) (v : Vec ℕ (length ds)) →
  Outside (supports l) v ⊎ Pointwise N._≤_ d v
below-or-dominates []       V.[]        = inj₂ PW.[]
below-or-dominates (_∷_ {k = k} below l) (n V.∷ v) with k NP.≤? n
... | no ¬le = inj₁ (Pruning.here ¬le)
... | yes le with below-or-dominates l v
...   | inj₁ o   = inj₁ (Pruning.there o)
...   | inj₂ dom = inj₂ (le PW.∷ dom)

private
  dominates-total : ∀ {n} {d v : Vec ℕ n} → Pointwise N._≤_ d v → total d N.≤ total v
  dominates-total PW.[]          = N.z≤n
  dominates-total (le PW.∷ dom)  = NP.+-mono-≤ le (dominates-total dom)

-- Entrywise domination plus equal totals leaves no slack: v is d.
dominates-≡ : ∀ {n} {d v : Vec ℕ n} → Pointwise N._≤_ d v → total v ≡ total d → d ≡ v
dominates-≡ PW.[] _ = E.refl
dominates-≡ {d = a V.∷ as} {v = b V.∷ bs} (le PW.∷ dom) eq =
  E.cong₂ V._∷_ a≡b (dominates-≡ dom tails)
  where
  b≤a : b N.≤ a
  b≤a = NP.+-cancelʳ-≤ (total bs) b a
    (NP.≤-trans (NP.≤-reflexive eq) (NP.+-mono-≤ NP.≤-refl (dominates-total dom)))

  a≡b : a ≡ b
  a≡b = NP.≤-antisym le b≤a

  tails : total bs ≡ total as
  tails = NP.+-cancelˡ-≡ a _ _
    (E.trans (E.cong (N._+ total bs) a≡b) eq)

------------------------------------------------------------------------
-- The surviving profile and the restriction it gives

module _ {d ds es} {As : F.Maps es (d ∷ ds)} {dv : Vec ℕ (N.suc (length ds))}
  (l : LowerDegrees As dv) (T : Tensor (d ∷ ds)) where

  private
    m = length ds
    h = total dv

  -- The exponent vector dv read as a degree profile of total degree h.
  profile : Profile m h
  profile = build dv

  -- The one slot it names.
  slot : Fin (slots m h)
  slot = encode profile

  private
    -- Every other slot names a profile that falls below some lower degree.
    excluded : ∀ j → j ≢ slot → Outside (supports l) (exponents (decode m h j))
    excluded j ne with below-or-dominates l (exponents (decode m h j))
    ... | inj₁ o   = o
    ... | inj₂ dom = ⊥-elim (ne j≡slot)
      where
      dv≡ : dv ≡ exponents (decode m h j)
      dv≡ = dominates-≡ dom (profile-total (decode m h j))

      q≡profile : decode m h j ≡ profile
      q≡profile = exponents-injective (decode m h j) profile
        (E.sym (E.trans (exponents-surjective dv) dv≡))

      j≡slot : j ≡ slot
      j≡slot = E.trans (E.sym (encode-decode m h j)) (E.cong encode q≡profile)

    slot-exponents : exponents (decode m h slot) ≡ dv
    slot-exponents =
      E.trans (E.cong exponents (decode-encode profile)) (exponents-surjective dv)

  -- The degree-h coefficient is the action of the single selected family.
  coefficient-at-profile : ∀ x → act (select As dv) T x ≈ coeff (F.act As (lift T) x) h
  coefficient-at-profile x = trans (sym collapse) (coeff-profiles h As T x)
    where
    f : Fin (slots m h) → Carrier
    f i = act (select As (exponents (decode m h i))) T x

    others : ∀ s → s ≢ slot → f s ≈ 0#
    others s ne = select-zero (supports l) (excluded s ne) T x

    at-slot : f slot ≈ act (select As dv) T x
    at-slot = E.subst (λ w → act (select As w) T x ≈ act (select As dv) T x)
      (E.sym slot-exponents) refl

    collapse : sum f ≈ act (select As dv) T x
    collapse = trans (sum-single slot f others) at-slot

  -- Hence one copy of T restricts to the degree-h coefficient, through the
  -- injection naming `slot` alone.
  unique-degree-restriction : Restricts (⟨ 1 ⟩⊗ T) (λ x → coeff (F.act As (lift T) x) h)
  unique-degree-restriction =
    pruned-restriction h As (supports l) T (λ _ → slot) one-slot-injective
      (λ j ne → excluded j (ne Fin.zero))
    where
    one-slot-injective : ∀ {i j : Fin 1} → slot ≡ slot → i ≡ j
    one-slot-injective {Fin.zero} {Fin.zero} _ = E.refl
