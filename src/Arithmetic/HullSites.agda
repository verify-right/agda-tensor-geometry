{-# OPTIONS --safe --without-K #-}
-- Sign compatibility of site gaps and hull edges with the sectors of a site list.
--
-- A sector (A , B) of `sectors sites` is `Compat` with every pair difference of the sites
-- (Arithmetic.CroftonComplete.sectors-complete). This module extends that to
--
--   gap-compat    every gap x − y with x, y ∈ sites (pair differences are taken in one
--                 order only, so the reversed gap uses Compat A B (−e) ⇐ Compat A B e;
--                 x = y and e = 0 are trivially Compat),
--   edge-compat   every edge of a walk whose vertices lie in sites, since an edge is the
--                 gap between two consecutive vertices (`edge-gaps`).
module Arithmetic.HullSites where

import Arithmetic.ClipArcsArith as CA
open import Arithmetic.CroftonComplete using (sectors-complete)
open import Arithmetic.CroftonCyclicSum using (neg-⊟)
open import Arithmetic.CroftonSectors using (Compat; pairDiffs; sectors; 0v; _⊟_)
open import Arithmetic.ProjectionChain using (Vec; dot; neg; vertices)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ; ∈-map⁺)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
import Data.Product.Properties as ProdP
import Data.Rational.Base as ℚ
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

private
  dot0 : ∀ u → dot u 0v ≡ 0ℚ
  dot0 (u₁ , u₂) = go u₁ u₂
    where
    go : ∀ u₁ u₂ → u₁ ℚ.* 0ℚ ℚ.+ u₂ ℚ.* 0ℚ ≡ 0ℚ
    go = solve-∀

  vec≟ : (u v : Vec) → Dec (u ≡ v)
  vec≟ = ProdP.≡-dec Q._≟_ Q._≟_

⊟-self : ∀ x → x ⊟ x ≡ 0v
⊟-self (x₁ , x₂) = cong₂ _,_ (go x₁) (go x₂)
  where
  go : ∀ x → x ℚ.- x ≡ 0ℚ
  go = solve-∀

-- Compat is invariant under negation, and holds for the zero vector.
compat-neg : ∀ {A B e} → Compat A B e → Compat A B (neg e)
compat-neg {A} {B} {e} (inj₁ (a , b)) =
  inj₂ (subst (ℚ._≤ 0ℚ) (sym (CA.dot-neg A e)) (Q.neg-antimono-≤ a) ,
        subst (ℚ._≤ 0ℚ) (sym (CA.dot-neg B e)) (Q.neg-antimono-≤ b))
compat-neg {A} {B} {e} (inj₂ (a , b)) =
  inj₁ (subst (0ℚ ℚ.≤_) (sym (CA.dot-neg A e)) (Q.neg-antimono-≤ a) ,
        subst (0ℚ ℚ.≤_) (sym (CA.dot-neg B e)) (Q.neg-antimono-≤ b))

compat-zero : ∀ A B → Compat A B 0v
compat-zero A B = inj₁ (Q.≤-reflexive (sym (dot0 A)) , Q.≤-reflexive (sym (dot0 B)))

-- Two members of a list are equal or one of the two gaps is a pair difference.
pair-cases : ∀ L {x y} → x ∈ L → y ∈ L → x ≡ y ⊎ (x ⊟ y ∈ pairDiffs L ⊎ y ⊟ x ∈ pairDiffs L)
pair-cases []       ()
pair-cases (p ∷ ps) (here refl) (here refl) = inj₁ refl
pair-cases (p ∷ ps) (here refl) (there y∈)  =
  inj₂ (inj₁ (∈-++⁺ˡ (∈-map⁺ (λ q → p ⊟ q) y∈)))
pair-cases (p ∷ ps) (there x∈)  (here refl) =
  inj₂ (inj₂ (∈-++⁺ˡ (∈-map⁺ (λ q → p ⊟ q) x∈)))
pair-cases (p ∷ ps) (there x∈)  (there y∈)  with pair-cases ps x∈ y∈
... | inj₁ eq           = inj₁ eq
... | inj₂ (inj₁ d)     = inj₂ (inj₁ (∈-++⁺ʳ _ d))
... | inj₂ (inj₂ d)     = inj₂ (inj₂ (∈-++⁺ʳ _ d))

private
  AllC : Vec → List (Vec × Vec) → Set
  AllC e = All (λ p → Compat (proj₁ p) (proj₂ p) e)

  all-zero : ∀ ps {e} → e ≡ 0v → AllC e ps
  all-zero []              _    = []
  all-zero ((A , B) ∷ ps) refl = compat-zero A B ∷ all-zero ps refl

  all-neg : ∀ ps {e} → AllC e ps → AllC (neg e) ps
  all-neg []       []       = []
  all-neg (p ∷ ps) (c ∷ cs) = compat-neg {proj₁ p} {proj₂ p} c ∷ all-neg ps cs

  all-≡ : ∀ ps {u v} → u ≡ v → AllC u ps → AllC v ps
  all-≡ ps refl h = h

  -- sectors-complete for a pair difference that may vanish
  compat-pairDiff : ∀ sites {e} → e ∈ pairDiffs sites → AllC e (sectors sites)
  compat-pairDiff sites {e} d with vec≟ e 0v
  ... | yes z = all-zero (sectors sites) z
  ... | no nz = sectors-complete sites d nz

-- Every sector is Compat with every gap x − y of two sites.
gap-compat : ∀ sites {x y} → x ∈ sites → y ∈ sites → AllC (x ⊟ y) (sectors sites)
gap-compat sites {x} {y} x∈ y∈ with pair-cases sites x∈ y∈
... | inj₁ refl     = all-zero (sectors sites) (⊟-self x)
... | inj₂ (inj₁ d) = compat-pairDiff sites d
... | inj₂ (inj₂ d) = all-≡ (sectors sites) (neg-⊟ y x) (all-neg (sectors sites) (compat-pairDiff sites d))

-- The edges of a walk with vertices in L are gaps of members of L.
head∈ : ∀ q es → q ∈ vertices q es
head∈ q []                = here refl
head∈ q ((e₁ , e₂) ∷ es) = here refl

edge-gaps : ∀ L p es → (∀ {v} → v ∈ vertices p es → v ∈ L) →
  All (λ e → ∃ λ x → ∃ λ y → x ∈ L × y ∈ L × e ≡ x ⊟ y) es
edge-gaps L p []              vin = []
edge-gaps L p (e@(e₁ , e₂) ∷ es) vin =
  ((proj₁ p ℚ.+ e₁ , proj₂ p ℚ.+ e₂) , p , vin (there (head∈ _ es)) , vin (here refl) ,
    cong₂ _,_ (go e₁ (proj₁ p)) (go e₂ (proj₂ p)))
  ∷ edge-gaps L (proj₁ p ℚ.+ e₁ , proj₂ p ℚ.+ e₂) es (λ m → vin (there m))
  where
  go : ∀ e a → e ≡ (a ℚ.+ e) ℚ.- a
  go = solve-∀
