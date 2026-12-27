{-# OPTIONS --safe --without-K #-}

-- Representations of the permutations of Fin n, and equivariant families of tabloid vectors.
--
-- A `Representation n` is an abelian group W on which the signed permutations of Fin n act
-- by additive maps, compatibly with composition.  The sign takes no part in the action; `act p`
-- pairs the action of p with its sign, as the signed sums of Arithmetic.SignedEndomorphismSum
-- need.  A `TabloidVectors ρ ℓr` gives every tabloid (row assignment) r : Fin n → Fin ℓr a
-- vector, and σ · vec r = vec (r ∘ σ⁻¹).
--
-- The Garnir relations and straightening use only these laws, so they hold in every model:
--   * `functions V` with `functionVectors V e`: W = (Fin n → V), vec r = e ∘ r;
--   * the permutation module M^λ of Arithmetic.TabloidModule, where vec r is the function δ r.
-- References: G. D. James, LNM 682, §3–4 (permutation modules); W. Fulton, Young Tableaux, §7.

module Arithmetic.SignedRepresentation where

open import Algebra.Bundles using (AbelianGroup)
import Algebra.Construct.Pointwise as PW-Ab
import Algebra.Properties.Group as GroupProps
open import Data.Fin.Base using (Fin)
import Data.Fin.Permutation as FP
open import Data.Nat.Base using (ℕ)
open import Function.Bundles using (Inverse)
open import Level using (Level; suc; _⊔_)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as Eq

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList using (_≈ₛ_)
open import Arithmetic.SignedSumSetoid using (_≈ₑ_; mk≈ₑ)

open SPerm

record Representation (n : ℕ) (c ℓ : Level) : Set (suc (c ⊔ ℓ)) where
  infixr 8 _·_
  field
    W : AbelianGroup c ℓ
  open AbelianGroup W
  open Signed W
  field
    _·_    : SPerm (Fin n) → Carrier → Carrier
    ·-cong : ∀ p {x y} → x ≈ y → p · x ≈ p · y
    ·-∙    : ∀ p x y → p · (x ∙ y) ≈ p · x ∙ p · y
    ·-resp : ∀ {p q} → p ≈ₛ q → ∀ x → p · x ≈ q · x
    ·-∘    : ∀ p q x → (p ∘ₚ q) · x ≈ p · (q · x)
    ·-id   : ∀ x → idₚ · x ≈ x

  -- the action of p together with its sign
  act : SPerm (Fin n) → SEnd
  act p = record
    { fun = p ·_ ; fun-cong = ·-cong p ; fun-∙ = ·-∙ p
    ; fun-ε = GroupProps.identityʳ-unique group (p · ε) (p · ε)
        (trans (sym (·-∙ p ε ε)) (·-cong p (identityʳ ε)))
    ; sgn = sign p }

  act-cong : ∀ {p q} → p ≈ₛ q → _≈ₑ_ W (act p) (act q)
  act-cong e = mk≈ₑ (·-resp e) (_≈ₛ_.sign≈ e)

  act-∘ : ∀ p q → _≈ₑ_ W (act (p ∘ₚ q)) (act p ∘ act q)
  act-∘ p q = mk≈ₑ (·-∘ p q) Eq.refl

record TabloidVectors {n c ℓ} (ρ : Representation n c ℓ) (ℓr : ℕ) : Set (c ⊔ ℓ) where
  open Representation ρ
  open AbelianGroup W using (Carrier; _≈_)
  field
    vec      : (Fin n → Fin ℓr) → Carrier
    vec-cong : ∀ {r s} → (∀ x → r x ≡ s x) → vec r ≈ vec s
    act-vec  : ∀ σ r → σ · vec r ≈ vec (λ x → r (Inverse.from (π σ) x))

-- equal `to` maps have equal `from` maps
from-≡ : ∀ {n} {p q : SPerm (Fin n)} → p ≈ₛ q → ∀ x → FP._⟨$⟩ˡ_ (π p) x ≡ FP._⟨$⟩ˡ_ (π q) x
from-≡ {p = p} {q} e x = Eq.sym (Eq.trans (Eq.cong (FP._⟨$⟩ˡ_ (π q)) (Eq.sym u)) (FP.inverseˡ (π q)))
  where
  a = FP._⟨$⟩ˡ_ (π p) x
  u : FP._⟨$⟩ʳ_ (π q) a ≡ x
  u = Eq.trans (Eq.sym (_≈ₛ_.fun≈ e a)) (FP.inverseʳ (π p))

------------------------------------------------------------------------
-- The function space Fin n → V, (σ · f) x = f (σ⁻¹ x)

module _ {c ℓ} {n : ℕ} (V : AbelianGroup c ℓ) where
  open AbelianGroup V

  functions : Representation n c ℓ
  functions = record
    { W      = PW-Ab.abelianGroup (Fin n) V
    ; _·_    = λ p → Signed.SEnd.fun (actS (Fin n) V p)
    ; ·-cong = λ p → Signed.SEnd.fun-cong (actS (Fin n) V p)
    ; ·-∙    = λ p → Signed.SEnd.fun-∙ (actS (Fin n) V p)
    ; ·-resp = λ {p} {q} e f x → reflexive (Eq.cong f (from-≡ {p = p} {q} e x))
    ; ·-∘    = actS-∘ (Fin n) V
    ; ·-id   = actS-id (Fin n) V }

  functionVectors : ∀ {ℓr} → (Fin ℓr → Carrier) → TabloidVectors functions ℓr
  functionVectors e = record
    { vec      = λ r x → e (r x)
    ; vec-cong = λ eq x → reflexive (Eq.cong e (eq x))
    ; act-vec  = λ σ r x → refl }
