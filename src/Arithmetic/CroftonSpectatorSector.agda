{-# OPTIONS --safe --without-K #-}
-- Cut ranks of an EPR wire between two legs u ≠ v with trivial spectators.
--
-- `Wire rk u v d` says that the rank function rk of the cuts S (lists of sites)
--
--   rk S = d   if S separates u from v (contains exactly one of them),
--   rk S = 1   otherwise.
--
-- Consequences used by the finite Crofton price:
--
--   ranks     every rank is d or 1.
--   cuts-of   in any repetition-free list L containing u and v, the terms of rank d
--             among the cut terms of L are the gaps from the first to the second
--             of u, v (Arithmetic.CroftonSpectatorCuts.spectator-cuts), when d ≠ 1.
module Arithmetic.CroftonSpectatorSector where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonPrice using (cutTerms)
import Arithmetic.CroftonSpectatorCuts as SC
open import Arithmetic.CroftonSpectatorSplit {Point}
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
import Data.List.Membership.DecPropositional as MD
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Product.Properties using (≡-dec)
open import Data.Rational.Base using (ℚ)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)

record Wire (rk : List Point → ℕ) (u v : Point) (d : ℕ) : Set where
  field
    sep₁ : ∀ S → u ∈ S → v ∉ S → rk S ≡ d
    sep₂ : ∀ S → v ∈ S → u ∉ S → rk S ≡ d
    neu  : ∀ S → u ∉ S → v ∉ S → rk S ≡ 1
    both : ∀ S → u ∈ S → v ∈ S → rk S ≡ 1

module _ {rk : List Point → ℕ} {u v : Point} {d : ℕ} (wire : Wire rk u v d) where
  open Wire wire

  ranks : ∀ S → (rk S ≡ d) ⊎ (rk S ≡ 1)
  ranks S = go (u ∈? S) (v ∈? S)
    where
    _∈?_ : ∀ p S → Dec (p ∈ S)
    _∈?_ = MD._∈?_ (≡-dec Q._≟_ Q._≟_)
    go : Dec (u ∈ S) → Dec (v ∈ S) → (rk S ≡ d) ⊎ (rk S ≡ 1)
    go (yes a) (yes b) = inj₂ (both S a b)
    go (yes a) (no b)  = inj₁ (sep₁ S a b)
    go (no a)  (yes b) = inj₁ (sep₂ S b a)
    go (no a)  (no b)  = inj₂ (neu S a b)

  -- every term of the cuts has rank d or 1
  ranks-cut : ∀ {W : Set} (w : Point → W) sub pre ps →
    All (λ t → (proj₁ t ≡ d) ⊎ (proj₁ t ≡ 1)) (cutTerms rk w sub pre ps)
  ranks-cut w sub pre []            = []
  ranks-cut w sub pre (p ∷ [])      = []
  ranks-cut w sub pre (p ∷ q ∷ ps) = ranks _ ∷ ranks-cut w sub (pre ++ p ∷ []) (q ∷ ps)

  -- Terms of rank d: the gaps from x to y, where {x , y} = {u , v}, x first.
  Cuts : ∀ {W : Set} → (Point → W) → (Point → Point → Point) → ℕ → List Point → Set
  Cuts w sub d L = ∃ λ L₁ → ∃ λ x → ∃ λ L₂ → ∃ λ y → ∃ λ L₃ →
    (L ≡ L₁ ++ x ∷ L₂ ++ y ∷ L₃) × ((x ≡ u × y ≡ v) ⊎ (x ≡ v × y ≡ u))
    × (SC.filterD d (cutTerms rk w sub [] L) ≡ SC.tag d (SC.gaps w sub x (L₂ ++ y ∷ [])))

  cuts-of : ∀ {W : Set} (w : Point → W) sub → d ≢ 1 → u ≢ v → ∀ L → u ∈ L → v ∈ L → Unique L → Cuts w sub d L
  cuts-of w sub d≢1 uv L mu mv uL = go (split-two mu mv uv uL)
    where
    go : Split u v L → Cuts w sub d L
    go (L₁ , x , L₂ , y , L₃ , eq , n₁ , n₂ , n₃ , inj₁ (refl , refl)) =
      L₁ , x , L₂ , y , L₃ , eq , inj₁ (refl , refl) ,
      subst (λ M → SC.filterD d (cutTerms rk w sub [] M) ≡ SC.tag d (SC.gaps w sub x (L₂ ++ y ∷ []))) (sym eq)
        (SC.spectator-cuts rk w sub d x y d≢1 uv sep₁ neu both L₁ L₂ L₃ n₁ (All.map proj₂ n₂))
    go (L₁ , x , L₂ , y , L₃ , eq , n₁ , n₂ , n₃ , inj₂ (refl , refl)) =
      L₁ , x , L₂ , y , L₃ , eq , inj₂ (refl , refl) ,
      subst (λ M → SC.filterD d (cutTerms rk w sub [] M) ≡ SC.tag d (SC.gaps w sub x (L₂ ++ y ∷ []))) (sym eq)
        (SC.spectator-cuts rk w sub d x y d≢1 (λ e → uv (sym e)) sep₂ (λ S a b → neu S b a) (λ S a b → both S b a)
          L₁ L₂ L₃ (All.map (λ { (a , b) → b , a }) n₁) (All.map proj₁ n₂))
