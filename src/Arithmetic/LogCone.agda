{-# OPTIONS --safe --without-K #-}
-- The cone order on formal sums of logarithms.
--
-- A vector v : ℕ → ℤ is a formal sum Σ_p v(p)·log₂ p over prime indices p (finite support is not needed
-- for these laws). Given a set `Gen` of generators g = λ(n) − λ(m) with n ≥ m ≥ 1, define
--     x ≤ y   iff   y − x = Σ_j c_j·g_j   with c_j ∈ ℕ, g_j ∈ Gen.
-- Reflexivity, transitivity, translation invariance and cancellation hold for every `Gen`.
-- Antisymmetry needs a separation property: every finite list of generators admits an additive functional
-- L : (ℕ → ℤ) → ℤ that is strictly positive on each nonzero generator. For Gen = {λ(n)−λ(m)} such an L is the
-- integer separation lemma (k_p = ⌊log₂ p^N⌋); here it is a hypothesis `Separator`.
module Arithmetic.LogCone where

open import Data.Integer.Base as ℤ using (ℤ; _+_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Unary using (Pred)
open import Level using (0ℓ)

Vec : Set
Vec = ℕ → ℤ

infix 4 _≈_
_≈_ : Vec → Vec → Set
u ≈ v = ∀ i → u i ≡ v i

_⊕_ : Vec → Vec → Vec
(u ⊕ v) i = u i + v i

𝟎 : Vec
𝟎 _ = 0ℤ

scale : ℕ → Vec → Vec
scale zero g = 𝟎
scale (suc c) g = g ⊕ scale c g

-- A certificate: a list of (coefficient, generator).
Cert : Set
Cert = List (ℕ × Vec)

sum : Cert → Vec
sum [] = 𝟎
sum ((c , g) ∷ r) = scale c g ⊕ sum r

sum-++ : ∀ a b → sum (a ++ b) ≈ sum a ⊕ sum b
sum-++ [] b i = sym (ZP.+-identityˡ (sum b i))
sum-++ ((c , g) ∷ a) b i = trans (cong (scale c g i +_) (sum-++ a b i)) (sym (ZP.+-assoc (scale c g i) (sum a i) (sum b i)))

cancelˡ : ∀ a x y → a + x ≡ a + y → x ≡ y
cancelˡ a x y h = trans (sym (ZP.+-identityˡ x)) (trans (cong (_+ x) (sym (ZP.+-inverseˡ a)))
  (trans (ZP.+-assoc (ℤ.- a) a x) (trans (cong (ℤ.- a +_) h)
    (trans (sym (ZP.+-assoc (ℤ.- a) a y)) (trans (cong (_+ y) (ZP.+-inverseˡ a)) (ZP.+-identityˡ y))))))

cancelʳ : ∀ a x y → x + a ≡ y + a → x ≡ y
cancelʳ a x y h = cancelˡ a x y (trans (ZP.+-comm a x) (trans h (ZP.+-comm y a)))

module _ (Gen : Pred Vec 0ℓ) where

  Certified : Cert → Set
  Certified = All (λ cg → Gen (proj₂ cg))

  infix 4 _≤_
  _≤_ : Vec → Vec → Set
  x ≤ y = ∃ λ s → Certified s × (∀ i → y i ≡ x i + sum s i)

  ≤-refl : ∀ {x} → x ≤ x
  ≤-refl {x} = [] , [] , λ i → sym (ZP.+-identityʳ (x i))

  ≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
  ≤-trans {x} {y} {z} (s , cs , e) (t , ct , f) = s ++ t , ++⁺ cs ct , λ i →
    trans (f i) (trans (cong (_+ sum t i) (e i))
      (trans (ZP.+-assoc (x i) (sum s i) (sum t i)) (cong (x i +_) (sym (sum-++ s t i)))))

  -- translation invariance and cancellation
  ≤-translate : ∀ {x y} z → x ≤ y → x ⊕ z ≤ y ⊕ z
  ≤-translate {x} {y} z (s , cs , e) = s , cs , λ i →
    trans (cong (_+ z i) (e i)) (trans (ZP.+-assoc (x i) (sum s i) (z i))
      (trans (cong (x i +_) (ZP.+-comm (sum s i) (z i))) (sym (ZP.+-assoc (x i) (z i) (sum s i)))))

  ≤-cancel : ∀ {x y} z → x ⊕ z ≤ y ⊕ z → x ≤ y
  ≤-cancel {x} {y} z (s , cs , e) = s , cs , λ i → cancelʳ (z i) (y i) (x i + sum s i)
    (trans (e i) (trans (ZP.+-assoc (x i) (z i) (sum s i)) (trans (cong (x i +_) (ZP.+-comm (z i) (sum s i)))
      (sym (ZP.+-assoc (x i) (sum s i) (z i))))))

  -- Antisymmetry from separation.
  record Functional : Set where
    field
      L : Vec → ℤ
      L-cong : ∀ {u v} → u ≈ v → L u ≡ L v
      L-+ : ∀ u v → L (u ⊕ v) ≡ L u + L v

  module _ (F : Functional) where
    open Functional F

    L-𝟎 : L 𝟎 ≡ 0ℤ
    L-𝟎 = cancelˡ (L 𝟎) (L 𝟎) 0ℤ (trans (sym (L-+ 𝟎 𝟎)) (trans (L-cong (λ _ → refl)) (sym (ZP.+-identityʳ (L 𝟎)))))

    -- g is "good" if it is zero or L-positive.
    Good : Vec → Set
    Good g = g ≈ 𝟎 ⊎ 0ℤ ℤ.< L g

    L-nonneg : ∀ {g} → Good g → 0ℤ ℤ.≤ L g
    L-nonneg (inj₁ z) = ZP.≤-reflexive (sym (trans (L-cong z) L-𝟎))
    L-nonneg (inj₂ p) = ZP.<⇒≤ p

    scale-nonneg : ∀ {g} → Good g → ∀ c → 0ℤ ℤ.≤ L (scale c g)
    scale-nonneg gd zero = ZP.≤-reflexive (sym L-𝟎)
    scale-nonneg {g} gd (suc c) = ZP.≤-trans (ZP.≤-reflexive refl) (ZP.≤-trans (ZP.+-mono-≤ (L-nonneg gd) (scale-nonneg gd c))
      (ZP.≤-reflexive (sym (L-+ g (scale c g)))))

    scale-zero : ∀ {g} → g ≈ 𝟎 → ∀ c → scale c g ≈ 𝟎
    scale-zero z zero i = refl
    scale-zero {g} z (suc c) i = trans (cong₂ _+_ (z i) (scale-zero z c i)) refl

    scale-vanish : ∀ {g} → Good g → ∀ c → L (scale c g) ≡ 0ℤ → scale c g ≈ 𝟎
    scale-vanish (inj₁ z) c h = scale-zero z c
    scale-vanish (inj₂ p) zero h i = refl
    scale-vanish {g} (inj₂ p) (suc c) h = ⊥-elim (ZP.<-irrefl refl (subst (0ℤ ℤ.<_) h′ lt))
      where
      h′ : L g + L (scale c g) ≡ 0ℤ
      h′ = trans (sym (L-+ g (scale c g))) h
      lt : 0ℤ ℤ.< L g + L (scale c g)
      lt = ZP.+-mono-<-≤ p (scale-nonneg (inj₂ p) c)

    +-both-zero : ∀ {u v} → 0ℤ ℤ.≤ u → 0ℤ ℤ.≤ v → u + v ≡ 0ℤ → u ≡ 0ℤ × v ≡ 0ℤ
    +-both-zero {u} {v} pu pv h = ZP.≤-antisym (subst (u ℤ.≤_) h (ZP.≤-trans (ZP.≤-reflexive (sym (ZP.+-identityʳ u))) (ZP.+-mono-≤ (ZP.≤-refl {u}) pv))) pu
      , ZP.≤-antisym (subst (v ℤ.≤_) h (ZP.≤-trans (ZP.≤-reflexive (sym (ZP.+-identityˡ v))) (ZP.+-mono-≤ pu (ZP.≤-refl {v})))) pv

    sum-nonneg : ∀ s → All (λ cg → Good (proj₂ cg)) s → 0ℤ ℤ.≤ L (sum s)
    sum-nonneg [] [] = ZP.≤-reflexive (sym L-𝟎)
    sum-nonneg ((c , g) ∷ s) (gd ∷ r) = ZP.≤-trans (ZP.+-mono-≤ (scale-nonneg gd c) (sum-nonneg s r))
      (ZP.≤-reflexive (sym (L-+ (scale c g) (sum s))))

    -- A nonnegative combination of good generators with L-value 0 is zero.
    sum-vanish : ∀ s → All (λ cg → Good (proj₂ cg)) s → L (sum s) ≡ 0ℤ → sum s ≈ 𝟎
    sum-vanish [] [] h i = refl
    sum-vanish ((c , g) ∷ s) (gd ∷ r) h i =
      trans (cong₂ _+_ (scale-vanish gd c (proj₁ both) i) (sum-vanish s r (proj₂ both) i)) refl
      where
      both = +-both-zero (scale-nonneg gd c) (sum-nonneg s r) (trans (sym (L-+ (scale c g) (sum s))) h)

  -- Separation: every certified list is good for some functional.
  Separator : Set
  Separator = ∀ s → Certified s → ∃ λ (F : Functional) → All (λ cg → Good F (proj₂ cg)) s

  ≤-antisym : Separator → ∀ {x y} → x ≤ y → y ≤ x → x ≈ y
  ≤-antisym sep {x} {y} (s , cs , e) (t , ct , f) i =
    trans (sym (ZP.+-identityʳ (x i))) (trans (cong (x i +_) (sym (sum-vanish F s gs (proj₁ Lz) i))) (sym (e i)))
    where
    sep′ = sep (s ++ t) (++⁺ cs ct)
    F = proj₁ sep′
    open Functional F using (L; L-cong; L-+)
    gst = ++⁻ s (proj₂ sep′)
    gs = proj₁ gst
    gt = proj₂ gst
    st≈0 : sum (s ++ t) ≈ 𝟎
    st≈0 j = cancelˡ (x j) (sum (s ++ t) j) 0ℤ
      (trans (cong (x j +_) (sum-++ s t j))
        (trans (sym (ZP.+-assoc (x j) (sum s j) (sum t j)))
          (trans (cong (_+ sum t j) (sym (e j))) (trans (sym (f j)) (sym (ZP.+-identityʳ (x j)))))))
    L0 : L (sum (s ++ t)) ≡ 0ℤ
    L0 = trans (L-cong st≈0) (L-𝟎 F)
    Lz : L (sum s) ≡ 0ℤ × L (sum t) ≡ 0ℤ
    Lz = +-both-zero F (sum-nonneg F s gs) (sum-nonneg F t gt)
      (trans (sym (L-+ (sum s) (sum t))) (trans (L-cong (λ j → sym (sum-++ s t j))) L0))
