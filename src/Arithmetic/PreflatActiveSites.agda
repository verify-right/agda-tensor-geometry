{-# OPTIONS --safe --without-K #-}

-- A placement uses exactly the points in its image. Pulling it back
-- along h can remove points, but the remaining points select the same
-- legs whether we test the entire prefix or keep only occupied points.
open import Data.Nat.Base using (ℕ)
module Arithmetic.PreflatActiveSites (k : ℕ) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonDedupOrder using (_≟v_; dedupSites)
open import Arithmetic.PreflatPosition k using (Place; _∘ʰ_)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 k using (IsZeroᵒ)
open import Arithmetic.PreflatSiteRank k using (member; siteRank)
open import Arithmetic.PreflatExtremeRank k using (siteRank-agree; siteRank-empty; siteRank-full)
open import Data.Bool.Base using (Bool; true; T)
open import Data.List.Base using (List; []; tabulate; filterᵇ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using
  (∈-deduplicate⁻; ∈-deduplicate⁺; ∈-tabulate⁺; ∈-tabulate⁻; ∈-filter⁺; ∈-filter⁻)
open import Data.List.Membership.DecPropositional _≟v_ using (_∈?_)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Relation.Nullary using (¬_; Dec; does; yes; no)
open import Relation.Nullary.Decidable using (T?; dec-true)

active : Place Point → List Point
active y = dedupSites (tabulate y)

keep : Place Point → Point → Bool
keep y = member (tabulate y)

active-leg : ∀ y i → y i ∈ active y
active-leg y i = ∈-deduplicate⁺ _≟v_ (∈-tabulate⁺ {f = y} i)

private
  kept : ∀ y x → x ∈ active y → keep y x ≡ true
  kept y x p = dec-true (x ∈? tabulate y) (∈-deduplicate⁻ _≟v_ (tabulate y) p)

  witness : ∀ {P : Set} (d : Dec P) → does d ≡ true → P
  witness (yes p) _ = p
  witness (no _) ()

  occupied : ∀ y x → keep y x ≡ true → x ∈ active y
  occupied y x e = ∈-deduplicate⁺ _≟v_ (witness (x ∈? tabulate y) e)

active-push : ∀ y h x →
  (x ∈ active (y ∘ʰ h) → (x ∈ active y) × (keep (y ∘ʰ h) x ≡ true)) ×
  (x ∈ active y → keep (y ∘ʰ h) x ≡ true → x ∈ active (y ∘ʰ h))
active-push y h x = (λ p → subset p , kept z x p) , (λ _ → occupied z x)
  where
  z = y ∘ʰ h
  subset : x ∈ active z → x ∈ active y
  subset p with ∈-tabulate⁻ {f = z} (∈-deduplicate⁻ _≟v_ (tabulate z) p)
  ... | i , e = subst (_∈ active y) (sym e) (active-leg y (h i))

siteRank-filter : ∀ z X L → siteRank z X L ≡ siteRank z X (filterᵇ (keep z) L)
siteRank-filter z X L = siteRank-agree z X L (filterᵇ (keep z) L) λ i →
  (λ p → ∈-filter⁺ (T? ∘ keep z) p (subst T (sym (kept z (z i) (active-leg z i))) tt)) ,
  (λ q → proj₁ (∈-filter⁻ (T? ∘ keep z) {xs = L} q))

siteRank-[] : ∀ z X → ¬ IsZeroᵒ X → siteRank z X [] ≡ 1
siteRank-[] z X nz = siteRank-empty z X [] nz (λ i ())

siteRank-active : ∀ z X → ¬ IsZeroᵒ X → siteRank z X (active z) ≡ 1
siteRank-active z X nz = siteRank-full z X (active z) nz (active-leg z)
