{-# OPTIONS --safe --without-K #-}
-- Every sector of the standard ray list keeps the order of the sites.
--
-- For two sites p, q the difference p − q is zero, a pair difference of the
-- sites, or the negative of one (`pair-cases`). `sectors-complete`
-- (Arithmetic.CroftonComplete) gives `Compat A B e` for every nonzero pair
-- difference e; `Compat` is trivial for e = 0 and symmetric under e ↦ −e.
-- Hence `SiteCompat sites s` holds for every sector s of `sectors sites`, the
-- hypothesis of Arithmetic.CroftonRefine.refine-price.
module Arithmetic.CroftonSiteCompat where

open import Arithmetic.CroftonComplete using (sectors-complete)
open import Arithmetic.CroftonRefine using (SiteCompat)
open import Arithmetic.CroftonSectors using (Compat; _⊟_; 0v; pairDiffs; sectors)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as MP
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

-- two sites: equal, or a pair difference in either order
pair-cases : ∀ sites {p q} → p ∈ sites → q ∈ sites →
  p ≡ q ⊎ (p ⊟ q) ∈ pairDiffs sites ⊎ (q ⊟ p) ∈ pairDiffs sites
pair-cases (x ∷ xs) (here refl) (here refl) = inj₁ refl
pair-cases (x ∷ xs) {p} (here refl) (there hq) =
  inj₂ (inj₁ (MP.∈-++⁺ˡ (MP.∈-map⁺ (λ q → p ⊟ q) hq)))
pair-cases (x ∷ xs) {_} {q} (there hp) (here refl) =
  inj₂ (inj₂ (MP.∈-++⁺ˡ (MP.∈-map⁺ (λ p → q ⊟ p) hp)))
pair-cases (x ∷ xs) (there hp) (there hq) with pair-cases xs hp hq
... | inj₁ eq          = inj₁ eq
... | inj₂ (inj₁ m)    = inj₂ (inj₁ (MP.∈-++⁺ʳ (map (λ q → x ⊟ q) xs) m))
... | inj₂ (inj₂ m)    = inj₂ (inj₂ (MP.∈-++⁺ʳ (map (λ q → x ⊟ q) xs) m))

private
  dot-zero : ∀ A → dot A 0v ≡ 0ℚ
  dot-zero (a , b) = go a b
    where go : ∀ a b → a * 0ℚ + b * 0ℚ ≡ 0ℚ
          go = solve-∀

  dot-flip : ∀ A p q → dot A (p ⊟ q) ≡ - dot A (q ⊟ p)
  dot-flip (a , b) (p₁ , p₂) (q₁ , q₂) = go a b p₁ p₂ q₁ q₂
    where go : ∀ a b p₁ p₂ q₁ q₂ →
                 a * (p₁ - q₁) + b * (p₂ - q₂) ≡ - (a * (q₁ - p₁) + b * (q₂ - p₂))
          go = solve-∀

  dot-self : ∀ A p → dot A (p ⊟ p) ≡ 0ℚ
  dot-self (a , b) (p₁ , p₂) = go a b p₁ p₂
    where go : ∀ a b p₁ p₂ → a * (p₁ - p₁) + b * (p₂ - p₂) ≡ 0ℚ
          go = solve-∀

  neg≤0 : ∀ {x} → 0ℚ ≤ x → - x ≤ 0ℚ
  neg≤0 {x} h = Q.≤-trans (Q.neg-antimono-≤ h) (Q.≤-reflexive refl)

  0≤neg : ∀ {x} → x ≤ 0ℚ → 0ℚ ≤ - x
  0≤neg {x} h = Q.≤-trans (Q.≤-reflexive refl) (Q.neg-antimono-≤ h)

compat-zero : ∀ A B {e} → dot A e ≡ 0ℚ → dot B e ≡ 0ℚ → Compat A B e
compat-zero A B ha hb = inj₁ (Q.≤-reflexive (sym ha) , Q.≤-reflexive (sym hb))

-- Compat A B (p ⊟ q) and Compat A B (q ⊟ p) are equivalent; one direction suffices by symmetry.
compat-flip : ∀ A B p q → Compat A B (q ⊟ p) → Compat A B (p ⊟ q)
compat-flip A B p q (inj₁ (ha , hb)) = inj₂
  ( subst (_≤ 0ℚ) (sym (dot-flip A p q)) (neg≤0 ha)
  , subst (_≤ 0ℚ) (sym (dot-flip B p q)) (neg≤0 hb))
compat-flip A B p q (inj₂ (ha , hb)) = inj₁
  ( subst (0ℚ ≤_) (sym (dot-flip A p q)) (0≤neg ha)
  , subst (0ℚ ≤_) (sym (dot-flip B p q)) (0≤neg hb))

-- A sector is compatible with every pair difference, zero ones included.
compat-pairDiff : ∀ sites {A B} → (A , B) ∈ sectors sites → ∀ {e} → e ∈ pairDiffs sites → Compat A B e
compat-pairDiff sites {A} {B} mAB {e} me = go (proj₁ e Q.≟ 0ℚ) (proj₂ e Q.≟ 0ℚ)
  where
  go : Dec (proj₁ e ≡ 0ℚ) → Dec (proj₂ e ≡ 0ℚ) → Compat A B e
  go (yes h₁) (yes h₂) = compat-zero A B {e} (subst (λ z → dot A z ≡ 0ℚ) (sym z) (dot-zero A))
                                        (subst (λ z → dot B z ≡ 0ℚ) (sym z) (dot-zero B))
    where z : e ≡ 0v
          z = cong₂ _,_ h₁ h₂
  go (no n) _ = All.lookup (sectors-complete sites me (λ z → n (cong proj₁ z))) mAB
  go _ (no n) = All.lookup (sectors-complete sites me (λ z → n (cong proj₂ z))) mAB

-- Theorem. Every sector of `sectors sites` keeps the order of the sites.
sectors-siteCompat : ∀ sites {s} → s ∈ sectors sites → SiteCompat sites s
sectors-siteCompat sites {A , B} m p q mp mq with pair-cases sites mp mq
... | inj₁ refl      = compat-zero A B {p ⊟ p} (dot-self A p) (dot-self B p)
... | inj₂ (inj₁ d)  = compat-pairDiff sites m d
... | inj₂ (inj₂ d)  = compat-flip A B p q (compat-pairDiff sites m d)

sectors-siteCompat-all : ∀ sites → All (SiteCompat sites) (sectors sites)
sectors-siteCompat-all sites = All.tabulate (sectors-siteCompat sites)
