{-# OPTIONS --safe --without-K #-}

-- The coset hypothesis of Garnir vanishing for the Young subgroup S_1 × S_n ⊂ S_{1+n}.
--
-- Arithmetic.GarnirCosetReduction.coset-from-bag needs lists R₀, H₀ in S_m with R₀ ⋆ₚ H₀ unique
-- and having the same members as allSPerms m.  For H₀ = S_1 × S_n, the stabiliser of 0, the
-- shuffles are the cycles r_j = insert 0 j id (j ∈ Fin (1+n)): r_j sends 0 to j and is increasing
-- on {1,…,n}.  They satisfy
--     r_j ∘ insert 0 0 p  ≈ₛ  insert 0 j p,
-- because both send 0 to j and (suc k) to punchIn j (p k), and have sign sgnB r_j xor sgnB p
-- (sgnB-∘).  Since allPerms (1+n) is by definition the list of the insert 0 j p
-- (Arithmetic.PermutationEnumeration), R₀ ⋆ₚ H₀ is pointwise ≈ₛ-equal to allSPerms (1+n).
-- This is the case a = 1 of S_{a+b} = Sh(a,b) · (S_a × S_b) (Sagan, The Symmetric Group,
-- 2nd ed., §1.1, §2.9); the general case is not proved here.

module Arithmetic.ShuffleTransversal where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Permutation as FP
open import Data.Fin.Base using (punchIn)
open import Data.List.Base using (List; []; _∷_; map; concatMap; _++_; allFin)
import Data.List.Relation.Binary.Pointwise as PW
import Data.List.Relation.Binary.Permutation.Setoid as Perm
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PermP
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
import Data.List.Membership.Setoid as Membership
open import Function.Bundles using (Inverse)
import Algebra.Construct.Pointwise as PW-Ab
open import Data.Nat.Base using (ℕ)
open import Data.List.Properties using (map-++)
import Relation.Binary.PropositionalEquality as Eq
open import Relation.Binary.PropositionalEquality

open import Arithmetic.SignedPermutationAction using (SPerm; _∘ₚ_)
open SPerm
open import Arithmetic.SignedPermutationList using (_≈ₛ_; mk≈; SPermSetoid; allSPerms; allSPerms-unique; sp)
open import Arithmetic.PermutationSign using (sgnB; sgnB-∘; sgnB-cong)
open import Arithmetic.PermutationEnumeration using (allPerms; blocks)
open import Arithmetic.UniqueListPermutation using (Unique-↭; ∈-↭)
open import Arithmetic.SignedPermutationExtend using (Emb)
open import Arithmetic.SignedPermutationAction using (actS)
open import Arithmetic.SignedSumSetoid
open import Arithmetic.SignedPermutationExtend using (extend)
open import Arithmetic.GarnirCosetReduction using (coset-from-bag)
open import Arithmetic.SignedRepresentation using (Representation)

-- the product list of Arithmetic.GarnirCosetReduction (`_⋆ₚ_`, which sits in a parametrised module)
_⋆'_ : ∀ {m} → List (SPerm (Fin m)) → List (SPerm (Fin m)) → List (SPerm (Fin m))
R ⋆' H = concatMap (λ r → map (r ∘ₚ_) H) R

-- shuffles and the Young subgroup S_1 × S_n (stabiliser of 0)
R₀ : ∀ (n : ℕ) → List (SPerm (Fin (suc n)))
R₀ n = map (λ j → sp (FP.insert zero j (FP.id {n = n}))) (allFin (suc n))

H₀ : ∀ (n : ℕ) → List (SPerm (Fin (suc n)))
H₀ n = map (λ p → sp (FP.insert zero zero p)) (allPerms n)

private
  perm-inj : ∀ {n} (ρ : FP.Permutation n n) → ∀ x y → FP._⟨$⟩ʳ_ ρ x ≡ FP._⟨$⟩ʳ_ ρ y → x ≡ y
  perm-inj ρ x y e = trans (sym (FP.inverseˡ ρ)) (trans (cong (FP._⟨$⟩ˡ_ ρ) e) (FP.inverseˡ ρ))

  -- r_j ∘ (1 ⊕ p) = insert 0 j p, pointwise
  factor-pt : ∀ {n} (j : Fin (suc n)) (p : FP.Permutation n n) (z : Fin (suc n)) →
    FP._⟨$⟩ʳ_ (FP.insert zero j (FP.id {n = n})) (FP._⟨$⟩ʳ_ (FP.insert zero zero p) z)
    ≡ FP._⟨$⟩ʳ_ (FP.insert zero j p) z
  factor-pt {n} j p zero    = refl
  factor-pt {n} j p (suc k) =
    trans (cong (FP._⟨$⟩ʳ_ (FP.insert zero j (FP.id {n = n}))) (FP.insert-punchIn zero zero p k))
      (trans (FP.insert-punchIn zero j (FP.id {n = n}) (FP._⟨$⟩ʳ_ p k))
             (sym (FP.insert-punchIn zero j p k)))

  factor : ∀ {n} (j : Fin (suc n)) (p : FP.Permutation n n) →
    (sp (FP.insert zero j (FP.id {n = n})) ∘ₚ sp (FP.insert zero zero p)) ≈ₛ sp (FP.insert zero j p)
  factor {n} j p = mk≈ (factor-pt j p)
    (trans (sym (sgnB-∘ {g = FP._⟨$⟩ʳ_ (FP.insert zero j (FP.id {n = n}))} {h = FP._⟨$⟩ʳ_ (FP.insert zero zero p)}
                   (perm-inj (FP.insert zero j (FP.id {n = n}))) (perm-inj (FP.insert zero zero p))))
           (sgnB-cong (factor-pt j p)))

  inner : ∀ {n} (j : Fin (suc n)) (P : List (FP.Permutation n n)) →
    PW.Pointwise _≈ₛ_
      (map (sp (FP.insert zero j (FP.id {n = n})) ∘ₚ_) (map (λ p → sp (FP.insert zero zero p)) P))
      (map (λ p → sp (FP.insert zero j p)) P)
  inner {n} j []      = PW.[]
  inner {n} j (p ∷ P) = factor j p PW.∷ inner j P

  outer : ∀ {n} (P : List (FP.Permutation n n)) (js : List (Fin (suc n))) →
    PW.Pointwise _≈ₛ_
      (concatMap (λ r → map (r ∘ₚ_) (map (λ p → sp (FP.insert zero zero p)) P))
                 (map (λ j → sp (FP.insert zero j (FP.id {n = n}))) js))
      (map sp (blocks P js))
  outer {n} P []       = PW.[]
  outer {n} P (j ∷ js) =
    Eq.subst (PW.Pointwise _≈ₛ_ _)
      (Eq.sym (map-++ sp (map (FP.insert zero j) P) (blocks P js)))
      (PW.++⁺ (Eq.subst (PW.Pointwise _≈ₛ_ _) (Eq.sym (map-map-sp j P)) (inner j P)) (outer P js))
    where
    map-map-sp : ∀ (j : Fin (suc n)) (P : List (FP.Permutation n n)) →
      map sp (map (FP.insert zero j) P) ≡ map (λ p → sp (FP.insert zero j p)) P
    map-map-sp j []      = refl
    map-map-sp j (p ∷ P) = cong (sp (FP.insert zero j p) ∷_) (map-map-sp j P)

-- R₀ ⋆ₚ H₀ is pointwise ≈ₛ-equal to allSPerms (1+n)
shuffle-pointwise : ∀ n → PW.Pointwise _≈ₛ_ (R₀ n ⋆' H₀ n) (allSPerms (suc n))
shuffle-pointwise n = outer (allPerms n) (allFin (suc n))

shuffle-↭ : ∀ n → Perm._↭_ (SPermSetoid (suc n)) (R₀ n ⋆' H₀ n) (allSPerms (suc n))
shuffle-↭ n = Perm.refl (shuffle-pointwise n)

shuffle-unique : ∀ n → UniqueS.Unique (SPermSetoid (suc n)) (R₀ n ⋆' H₀ n)
shuffle-unique n = Unique-↭ (SPermSetoid (suc n)) (Perm.↭-sym (SPermSetoid (suc n)) (shuffle-↭ n)) (allSPerms-unique (suc n))

-- the `coset` field of Garnir vanishing for a = 1
coset-1+n : ∀ {c ℓ} {n N : ℕ} (ρ : Representation _ c ℓ) (E : Emb (suc n) N) →
  _
coset-1+n {n = n} ρ E = coset-from-bag ρ E (R₀ n) (H₀ n) (shuffle-unique n)
  (∈-↭ (SPermSetoid (suc n)) (shuffle-↭ n))
  (∈-↭ (SPermSetoid (suc n)) (Perm.↭-sym (SPermSetoid (suc n)) (shuffle-↭ n)))
