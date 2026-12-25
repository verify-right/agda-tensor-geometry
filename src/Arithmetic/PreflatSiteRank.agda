{-# OPTIONS --safe --without-K #-}

-- A prefix of the ordered sites selects every leg at any point in the prefix.
-- For example, the prefixes [p] and [p,p] both select all legs at p.
open import Data.Nat.Base using (ℕ)
module Arithmetic.PreflatSiteRank (k : ℕ) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonDedupOrder using (_≟v_)
open import Arithmetic.CroftonDedupCuts using (Same; SetDet)
open import Arithmetic.PreflatPosition k
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 k using (Obj)
open import Data.Bool.Base using (Bool)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List)
open import Data.List.Membership.DecPropositional _≟v_ using (_∈?_)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (does; yes; no)

member : List Point → Point → Bool
member L x = does (x ∈? L)

member-cong : ∀ {L M} → Same L M → ∀ x → member L x ≡ member M x
member-cong {L} {M} same x with x ∈? L | x ∈? M
... | yes _ | yes _ = refl
... | no _  | no _  = refl
... | yes p | no q  = ⊥-elim (q (proj₁ (same x) p))
... | no p  | yes q = ⊥-elim (p (proj₂ (same x) q))

siteRank : Place Point → Obj → List Point → ℕ
siteRank y X L = rank-at (member L) y X

siteRank-set : ∀ y X → SetDet (siteRank y X)
siteRank-set y X {L} {M} same =
  rank-at-cong {f = member L} {member M} (member-cong same) y X

siteRank-push : ∀ y h X L → siteRank y (push∗ h X) L ≡ siteRank (y ∘ʰ h) X L
siteRank-push y h X L = rank-push (member L) y h X
