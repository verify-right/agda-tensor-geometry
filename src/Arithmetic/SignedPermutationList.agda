{-# OPTIONS --safe --without-K #-}

-- The list of all signed permutations of Fin n, and its saturation under right
-- multiplication by a transposition.
--
-- `allSPerms n` lists every permutation of Fin n once, with its sign
-- `sgnB` (Arithmetic.PermutationSign).  Elements are compared by `_≈ₛ_`: equal underlying
-- functions and equal signs (SPerm carries proofs, so propositional equality is too fine).
--
--   * allSPerms-complete: every p with sign p = sgnB p is `_≈ₛ_` to a listed element;
--   * allSPerms-unique:   the list has no repetitions;
--   * allSPerms-saturated: for i ≢ j and τ = (i j), allSPerms n ↭ Q ∪τ τ for some Q,
--     where Q ∪τ τ = concatMap (λ q → q ∷ q ∘ τ ∷ []) Q  (cf. `_∪τ_` of
--     Arithmetic.SignedTranspositionCancellation), and ↭ is the setoid permutation relation.
--     The pairing comes from the fixed-point-free involution p ↦ p∘τ (the cosets A_n, A_n·τ).

module Arithmetic.SignedPermutationList where

open import Data.Nat.Base using (ℕ)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Permutation as FP
open import Data.Fin.Permutation.Components using (transpose-inverse)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List; map; concatMap; _∷_; [])
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Any as Any
import Data.List.Relation.Unary.Any.Properties as AnyP
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
import Data.List.Relation.Unary.Unique.Setoid.Properties as UniqueSP
import Data.List.Relation.Binary.Permutation.Setoid as Perm
open import Function.Bundles using (Inverse)
open import Function.Construct.Composition using (_↔-∘_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)
open import Data.Product.Base using (∃; _×_; _,_; proj₂)
open import Level using (0ℓ)

open import Arithmetic.SignedPermutationAction using (SPerm; _∘ₚ_; transposition)
open SPerm
open import Arithmetic.PermutationSign using (sgnB; sgnB-∘; sgnB-transpose; sgnB-cong; tr-sym)
open import Arithmetic.PermutationEnumeration using (allPerms; allPerms-unique; allPerms-complete; PermSetoid)
open import Arithmetic.UniqueListPermutation

private variable n : ℕ

record _≈ₛ_ {X : Set} (p q : SPerm X) : Set where
  constructor mk≈
  field
    fun≈  : ∀ x → Inverse.to (π p) x ≡ Inverse.to (π q) x
    sign≈ : sign p ≡ sign q
open _≈ₛ_

SPermSetoid : ℕ → Setoid 0ℓ 0ℓ
SPermSetoid n = record
  { Carrier = SPerm (Fin n)
  ; _≈_ = _≈ₛ_
  ; isEquivalence = record
    { refl  = mk≈ (λ _ → refl) refl
    ; sym   = λ e → mk≈ (λ x → sym (fun≈ e x)) (sym (sign≈ e))
    ; trans = λ d e → mk≈ (λ x → trans (fun≈ d x) (fun≈ e x)) (trans (sign≈ d) (sign≈ e))
    }
  }

-- a permutation with its computed sign
sp : FP.Permutation n n → SPerm (Fin n)
π    (sp ρ) = ρ
sign (sp ρ) = sgnB (FP._⟨$⟩ʳ_ ρ)

allSPerms : ∀ n → List (SPerm (Fin n))
allSPerms n = map sp (allPerms n)

-- p has the sign of its underlying function
Honest : SPerm (Fin n) → Set
Honest p = sign p ≡ sgnB (Inverse.to (π p))

private
  inj : (ρ : FP.Permutation n n) → ∀ x y → FP._⟨$⟩ʳ_ ρ x ≡ FP._⟨$⟩ʳ_ ρ y → x ≡ y
  inj ρ x y e = trans (sym (FP.inverseˡ ρ)) (trans (cong (FP._⟨$⟩ˡ_ ρ) e) (FP.inverseˡ ρ))

  ≈-sp : ∀ {p : SPerm (Fin n)} {ρ} → Honest p → (∀ x → Inverse.to (π p) x ≡ FP._⟨$⟩ʳ_ ρ x) → p ≈ₛ sp ρ
  ≈-sp h e = mk≈ e (trans h (sgnB-cong e))

allSPerms-unique : ∀ n → UniqueS.Unique (SPermSetoid n) (allSPerms n)
allSPerms-unique n = UniqueSP.map⁺ (PermSetoid n) (SPermSetoid n) {f = sp} (λ e → fun≈ e) (allPerms-unique n)

allSPerms-complete : ∀ {n} (p : SPerm (Fin n)) → Honest p → Any (p ≈ₛ_) (allSPerms n)
allSPerms-complete p h = AnyP.map⁺ (Any.map (≈-sp h) (allPerms-complete _ (π p)))

------------------------------------------------------------------------
-- saturation under p ↦ p ∘ τ

module _ (i j : Fin n) (ne : ¬ i ≡ j) where
  private
    τ : SPerm (Fin n)
    τ = transposition i j ne
    S = SPermSetoid n
    f : SPerm (Fin n) → SPerm (Fin n)
    f p = p ∘ₚ τ

    τ-swap : ∀ x → Inverse.to (π τ) (Inverse.to (π τ) x) ≡ x
    τ-swap x = trans (cong (FP.transpose i j FP.⟨$⟩ʳ_) (tr-sym i j x)) (transpose-inverse i j)

  f-cong : ∀ {p q} → p ≈ₛ q → f p ≈ₛ f q
  f-cong e = mk≈ (λ x → trans (fun≈ e _) refl) (cong (_xor true) (sign≈ e))
    where open import Data.Bool.Base using (_xor_)

  f-inv : ∀ p → f (f p) ≈ₛ p
  f-inv p = mk≈ (λ x → cong (Inverse.to (π p)) (τ-swap x)) (xor-twice (sign p))
    where
    xor-twice : ∀ b → (b xor true) xor true ≡ b
    xor-twice true  = refl
    xor-twice false = refl

  f-free : ∀ p → ¬ f p ≈ₛ p
  f-free p e = go (sign p) (sign≈ e)
    where
    go : ∀ b → b xor true ≡ b → _
    go true  ()
    go false ()

  -- the list is closed under f: sgnB (π ∘ τ) = sgnB π xor sgnB τ
  allSPerms-closed : ∀ {z} → Any (z ≈ₛ_) (allSPerms n) → Any (f z ≈ₛ_) (allSPerms n)
  allSPerms-closed {z} a with Any.satisfied (AnyP.map⁻ a)
  ... | ρ , z≈ρ = closed-at ρ z≈ρ
    where
    ρτ : FP.Permutation n n → FP.Permutation n n
    ρτ ρ = ρ ↔-∘ FP.transpose i j

    closed-at : ∀ ρ → z ≈ₛ sp ρ → Any (f z ≈ₛ_) (allSPerms n)
    closed-at ρ z≈ρ = AnyP.map⁺ (Any.map step (allPerms-complete n (ρτ ρ)))
      where
      sgn-step : sign z xor true ≡ sgnB (Inverse.to (ρτ ρ))
      sgn-step = trans (cong₂ _xor_ (sign≈ z≈ρ) (sym (sgnB-transpose _ i j ne)))
                       (sym (sgnB-∘ {g = Inverse.to ρ} {h = FP._⟨$⟩ʳ_ (FP.transpose i j)} (inj ρ) (inj (FP.transpose i j))))

      step : ∀ {y} → ρτ ρ FP.≈ y → f z ≈ₛ sp y
      step {y} e = mk≈ (λ x → trans (fun≈ z≈ρ _) (e x)) (trans sgn-step (sgnB-cong e))

  allSPerms-saturated : ∃ λ Q → Perm._↭_ S (allSPerms n) (concatMap (λ q → q ∷ (q ∘ₚ τ) ∷ []) Q)
  allSPerms-saturated = pairing S f f-cong f-inv f-free (allSPerms n) (allSPerms-unique n) allSPerms-closed
