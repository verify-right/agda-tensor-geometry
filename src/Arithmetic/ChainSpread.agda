{-# OPTIONS --safe --without-K #-}
-- The spread of a closed chain of rational increments.
--
-- A chain starts at s ∈ ℚ and adds the increments a₀, a₁, … in turn. Its
-- vertices are s, s + a₀, s + a₀ + a₁, … and its spread is
--
--   spread s as = (largest vertex) − (smallest vertex).
--
-- Theorem `spread-twice`. If as = X ++ Y ++ Z has sum 0, with X and Z
-- nonnegative and Y nonpositive (or the reverse signs), then
--
--   spread s as + spread s as = Σ |aᵢ|.
--
-- Proof. Along a nonnegative block the chain rises from its first to its
-- last vertex, and along a nonpositive block it falls (`vmax-up`, `vmin-up`,
-- `vmax-dn`, `vmin-dn`). Extrema of a concatenation combine by ⊔ and ⊓
-- (`vmax-++`, `vmin-++`). For X ++ Y ++ Z the maximum is s + ΣX and the
-- minimum is s + ΣX + ΣY, so the spread is −ΣY. Since ΣX + ΣY + ΣZ = 0,
-- Σ|aᵢ| = ΣX − ΣY + ΣZ = −2ΣY.
--
-- Use. For a polygon whose edges are sorted by angle and a direction u,
-- the increments aᵢ = ⟨u, eᵢ⟩ have this sign pattern
-- (Arithmetic.ProjectionChain), so the spread of the vertex projections
-- is half the sum of the absolute edge projections. The identity is the
-- projection formula used in the proof of Theorem 5.3 of "Euclidean
-- geometry in the asymptotic spectrum of tensors" (OpenAI, 2026).
module Arithmetic.ChainSpread where

open import Data.List.Base using (List; []; _∷_; _++_; foldr)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _⊔_; _⊓_; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary.Negation.Core using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Definitions

sumℚ : List ℚ → ℚ
sumℚ = foldr _+_ 0ℚ

absSum : List ℚ → ℚ
absSum []       = 0ℚ
absSum (a ∷ as) = ∣ a ∣ + absSum as

-- Largest and smallest vertex of the chain from s.
vmax vmin : ℚ → List ℚ → ℚ
vmax s []       = s
vmax s (a ∷ as) = s ⊔ vmax (s + a) as
vmin s []       = s
vmin s (a ∷ as) = s ⊓ vmin (s + a) as

spread : ℚ → List ℚ → ℚ
spread s as = vmax s as - vmin s as

-- Doubling is injective.
double-inj : ∀ {a b} → a + a ≡ b + b → a ≡ b
double-inj {a} {b} eq with Q.<-cmp a b
... | tri≈ _ ab _ = ab
... | tri< a<b _ _ = contradiction eq (Q.<⇒≢ (Q.+-mono-< a<b a<b))
... | tri> _ _ b<a = contradiction (sym eq) (Q.<⇒≢ (Q.+-mono-< b<a b<a))

------------------------------------------------------------------------
-- Sums and concatenation

sum-++ : ∀ as bs → sumℚ (as ++ bs) ≡ sumℚ as + sumℚ bs
sum-++ []       bs = sym (Q.+-identityˡ (sumℚ bs))
sum-++ (a ∷ as) bs = trans (cong (a +_) (sum-++ as bs)) (sym (Q.+-assoc a (sumℚ as) (sumℚ bs)))

s≤vmax : ∀ s as → s ≤ vmax s as
s≤vmax s []       = Q.≤-refl
s≤vmax s (a ∷ as) = Q.p≤p⊔q s _

vmin≤s : ∀ s as → vmin s as ≤ s
vmin≤s s []       = Q.≤-refl
vmin≤s s (a ∷ as) = Q.p⊓q≤p s _

private
  shift : ∀ s a t → (s + a) + t ≡ s + (a + t)
  shift = Q.+-assoc

vmax-++ : ∀ s as bs → vmax s (as ++ bs) ≡ vmax s as ⊔ vmax (s + sumℚ as) bs
vmax-++ s [] bs =
  sym (trans (cong (λ h → s ⊔ vmax h bs) (Q.+-identityʳ s))
             (Q.p≤q⇒p⊔q≡q (s≤vmax s bs)))
vmax-++ s (a ∷ as) bs =
  trans (cong (s ⊔_) (trans (vmax-++ (s + a) as bs)
                            (cong (vmax (s + a) as ⊔_) (cong (λ h → vmax h bs) (shift s a (sumℚ as))))))
        (sym (Q.⊔-assoc s (vmax (s + a) as) _))

vmin-++ : ∀ s as bs → vmin s (as ++ bs) ≡ vmin s as ⊓ vmin (s + sumℚ as) bs
vmin-++ s [] bs =
  sym (trans (cong (λ h → s ⊓ vmin h bs) (Q.+-identityʳ s))
             (Q.p≥q⇒p⊓q≡q (vmin≤s s bs)))
vmin-++ s (a ∷ as) bs =
  trans (cong (s ⊓_) (trans (vmin-++ (s + a) as bs)
                            (cong (vmin (s + a) as ⊓_) (cong (λ h → vmin h bs) (shift s a (sumℚ as))))))
        (sym (Q.⊓-assoc s (vmin (s + a) as) _))

------------------------------------------------------------------------
-- Monotone blocks

nonNeg-step : ∀ {s a t} → 0ℚ ≤ a → 0ℚ ≤ t → s ≤ s + (a + t)
nonNeg-step {s} {a} {t} 0≤a 0≤t =
  Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ s)))
    (Q.+-monoʳ-≤ s (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ 0ℚ))) (Q.+-mono-≤ 0≤a 0≤t)))

nonNeg-sum : ∀ {as} → All (0ℚ ≤_) as → 0ℚ ≤ sumℚ as
nonNeg-sum []         = Q.≤-refl
nonNeg-sum (h ∷ hs) =
  Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ 0ℚ))) (Q.+-mono-≤ h (nonNeg-sum hs))

nonPos-sum : ∀ {as} → All (_≤ 0ℚ) as → sumℚ as ≤ 0ℚ
nonPos-sum []         = Q.≤-refl
nonPos-sum (h ∷ hs) =
  Q.≤-trans (Q.+-mono-≤ h (nonPos-sum hs)) (Q.≤-reflexive (Q.+-identityʳ 0ℚ))

vmax-up : ∀ s {as} → All (0ℚ ≤_) as → vmax s as ≡ s + sumℚ as
vmax-up s []       = sym (Q.+-identityʳ s)
vmax-up s {a ∷ as} (h ∷ hs) =
  trans (cong (s ⊔_) (trans (vmax-up (s + a) hs) (shift s a (sumℚ as))))
        (Q.p≤q⇒p⊔q≡q (nonNeg-step {s} {a} {sumℚ as} h (nonNeg-sum hs)))

vmin-up : ∀ s {as} → All (0ℚ ≤_) as → vmin s as ≡ s
vmin-up s []       = refl
vmin-up s {a ∷ as} (h ∷ hs) =
  trans (cong (s ⊓_) (vmin-up (s + a) hs))
        (Q.p≤q⇒p⊓q≡p (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ s)))
                                 (Q.+-monoʳ-≤ s h)))

vmax-dn : ∀ s {as} → All (_≤ 0ℚ) as → vmax s as ≡ s
vmax-dn s []       = refl
vmax-dn s {a ∷ as} (h ∷ hs) =
  trans (cong (s ⊔_) (vmax-dn (s + a) hs))
        (Q.p≥q⇒p⊔q≡p (Q.≤-trans (Q.+-monoʳ-≤ s h) (Q.≤-reflexive (Q.+-identityʳ s))))

nonPos-step : ∀ {s a t} → a ≤ 0ℚ → t ≤ 0ℚ → s + (a + t) ≤ s
nonPos-step {s} {a} {t} a≤0 t≤0 =
  Q.≤-trans (Q.+-monoʳ-≤ s (Q.≤-trans (Q.+-mono-≤ a≤0 t≤0) (Q.≤-reflexive (Q.+-identityʳ 0ℚ))))
            (Q.≤-reflexive (Q.+-identityʳ s))

vmin-dn : ∀ s {as} → All (_≤ 0ℚ) as → vmin s as ≡ s + sumℚ as
vmin-dn s []       = sym (Q.+-identityʳ s)
vmin-dn s {a ∷ as} (h ∷ hs) =
  trans (cong (s ⊓_) (trans (vmin-dn (s + a) hs) (shift s a (sumℚ as))))
        (Q.p≥q⇒p⊓q≡q (nonPos-step {s} {a} {sumℚ as} h (nonPos-sum hs)))

absSum-nonNeg : ∀ {as} → All (0ℚ ≤_) as → absSum as ≡ sumℚ as
absSum-nonNeg []       = refl
absSum-nonNeg (h ∷ hs) = cong₂ _+_ (Q.0≤p⇒∣p∣≡p h) (absSum-nonNeg hs)

absSum-nonPos : ∀ {as} → All (_≤ 0ℚ) as → absSum as ≡ - sumℚ as
absSum-nonPos []       = refl
absSum-nonPos {a ∷ as} (h ∷ hs) =
  trans (cong₂ _+_ (trans (sym (Q.∣-p∣≡∣p∣ a)) (Q.0≤p⇒∣p∣≡p (Q.neg-antimono-≤ h))) (absSum-nonPos hs))
        (sym (Q.neg-distrib-+ a (sumℚ as)))

absSum-++ : ∀ as bs → absSum (as ++ bs) ≡ absSum as + absSum bs
absSum-++ []       bs = sym (Q.+-identityˡ (absSum bs))
absSum-++ (a ∷ as) bs = trans (cong (∣ a ∣ +_) (absSum-++ as bs)) (sym (Q.+-assoc ∣ a ∣ (absSum as) (absSum bs)))

------------------------------------------------------------------------
-- The two sign patterns of a closed convex chain

private
  lemma-total : ∀ s x y z → x + y + z ≡ 0ℚ → (s + x) + y + z ≡ s
  lemma-total s x y z h =
    trans (lemma s x y z) (trans (cong (s +_) h) (Q.+-identityʳ s))
    where
    lemma : ∀ s x y z → (s + x) + y + z ≡ s + (x + y + z)
    lemma = solve-∀

  lemma-spread : ∀ s x y → (s + x) - ((s + x) + y) ≡ - y
  lemma-spread = solve-∀

  lemma-spread′ : ∀ s x y → ((s + x) + y) - (s + x) ≡ y
  lemma-spread′ = solve-∀

  lemma-abs : ∀ x y z → x + y + z ≡ 0ℚ → x + ((- y) + z) ≡ (- y) + (- y)
  lemma-abs x y z h = trans (lem x y z) (trans (cong (λ w → (- y) + (- y) + w) h) (Q.+-identityʳ _))
    where
    lem : ∀ x y z → x + ((- y) + z) ≡ (- y) + (- y) + (x + y + z)
    lem = solve-∀

  lemma-abs′ : ∀ x y z → x + y + z ≡ 0ℚ → (- x) + (y + (- z)) ≡ y + y
  lemma-abs′ x y z h =
    trans (sym (Q.+-identityʳ _)) (trans (cong (((- x) + (y + (- z))) +_) (sym h)) (lem x y z))
    where
    lem : ∀ x y z → (- x) + (y + (- z)) + (x + y + z) ≡ y + y
    lem = solve-∀

  0≤sum⇒≤ : ∀ {s x} → 0ℚ ≤ x → s ≤ s + x
  0≤sum⇒≤ {s} {x} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ s))) (Q.+-monoʳ-≤ s h)

  sum≤0⇒≤ : ∀ {s x} → x ≤ 0ℚ → s + x ≤ s
  sum≤0⇒≤ {s} {x} h = Q.≤-trans (Q.+-monoʳ-≤ s h) (Q.≤-reflexive (Q.+-identityʳ s))

-- Nonnegative, nonpositive, nonnegative blocks of total sum zero.
module PNP {X Y Z : List ℚ} (hX : All (0ℚ ≤_) X) (hY : All (_≤ 0ℚ) Y) (hZ : All (0ℚ ≤_) Z)
           (s : ℚ) (tot : sumℚ X + sumℚ Y + sumℚ Z ≡ 0ℚ) where
  private
    x = sumℚ X
    y = sumℚ Y
    z = sumℚ Z

  vmax-pnp : vmax s (X ++ Y ++ Z) ≡ s + x
  vmax-pnp =
    trans (vmax-++ s X (Y ++ Z))
     (trans (cong₂ _⊔_ (vmax-up s hX)
              (trans (vmax-++ (s + x) Y Z)
                     (cong₂ _⊔_ (vmax-dn (s + x) hY) (vmax-up (s + x + y) hZ))))
       (trans (cong (λ w → (s + x) ⊔ ((s + x) ⊔ w)) (lemma-total s x y z tot))
         (trans (cong ((s + x) ⊔_) (Q.p≥q⇒p⊔q≡p (0≤sum⇒≤ {s} {x} (nonNeg-sum hX))))
                (Q.⊔-idem (s + x)))))

  below : (s + x) + y ≤ s
  below = Q.≤-trans (Q.≤-reflexive (Q.+-assoc s x y)) (sum≤0⇒≤ xy≤0)
    where
    xy≤0 : x + y ≤ 0ℚ
    xy≤0 = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (x + y))))
             (Q.≤-trans (Q.+-monoʳ-≤ (x + y) (nonNeg-sum hZ)) (Q.≤-reflexive tot))

  vmin-pnp : vmin s (X ++ Y ++ Z) ≡ (s + x) + y
  vmin-pnp =
    trans (vmin-++ s X (Y ++ Z))
     (trans (cong₂ _⊓_ (vmin-up s hX)
              (trans (vmin-++ (s + x) Y Z)
                     (cong₂ _⊓_ (vmin-dn (s + x) hY) (vmin-up (s + x + y) hZ))))
       (trans (cong (s ⊓_) (Q.⊓-idem ((s + x) + y)))
              (Q.p≥q⇒p⊓q≡q below)))

  spread-pnp : spread s (X ++ Y ++ Z) ≡ - y
  spread-pnp = trans (cong₂ _-_ vmax-pnp vmin-pnp) (lemma-spread s x y)

  abs-pnp : absSum (X ++ Y ++ Z) ≡ (- y) + (- y)
  abs-pnp =
    trans (absSum-++ X (Y ++ Z))
     (trans (cong (absSum X +_) (absSum-++ Y Z))
      (trans (cong₂ (λ a b → a + (b + absSum Z)) (absSum-nonNeg hX) (absSum-nonPos hY))
       (trans (cong (λ w → x + ((- y) + w)) (absSum-nonNeg hZ))
              (lemma-abs x y z tot))))

  spread-twice-pnp : spread s (X ++ Y ++ Z) + spread s (X ++ Y ++ Z) ≡ absSum (X ++ Y ++ Z)
  spread-twice-pnp = trans (cong (λ w → w + w) spread-pnp) (sym abs-pnp)

-- Nonpositive, nonnegative, nonpositive blocks of total sum zero.
module NPN {X Y Z : List ℚ} (hX : All (_≤ 0ℚ) X) (hY : All (0ℚ ≤_) Y) (hZ : All (_≤ 0ℚ) Z)
           (s : ℚ) (tot : sumℚ X + sumℚ Y + sumℚ Z ≡ 0ℚ) where
  private
    x = sumℚ X
    y = sumℚ Y
    z = sumℚ Z

  xy≥0 : 0ℚ ≤ x + y
  xy≥0 = Q.≤-trans (Q.≤-reflexive (sym tot))
           (Q.≤-trans (Q.+-monoʳ-≤ (x + y) (nonPos-sum hZ)) (Q.≤-reflexive (Q.+-identityʳ (x + y))))

  above : s ≤ (s + x) + y
  above = Q.≤-trans (0≤sum⇒≤ xy≥0) (Q.≤-reflexive (sym (Q.+-assoc s x y)))

  vmax-npn : vmax s (X ++ Y ++ Z) ≡ (s + x) + y
  vmax-npn =
    trans (vmax-++ s X (Y ++ Z))
     (trans (cong₂ _⊔_ (vmax-dn s hX)
              (trans (vmax-++ (s + x) Y Z)
                     (cong₂ _⊔_ (vmax-up (s + x) hY) (vmax-dn (s + x + y) hZ))))
       (trans (cong (s ⊔_) (Q.⊔-idem ((s + x) + y)))
              (Q.p≤q⇒p⊔q≡q above)))

  vmin-npn : vmin s (X ++ Y ++ Z) ≡ s + x
  vmin-npn =
    trans (vmin-++ s X (Y ++ Z))
     (trans (cong₂ _⊓_ (vmin-dn s hX)
              (trans (vmin-++ (s + x) Y Z)
                     (cong₂ _⊓_ (vmin-up (s + x) hY) (vmin-dn (s + x + y) hZ))))
       (trans (cong (λ w → (s + x) ⊓ ((s + x) ⊓ w)) (lemma-total s x y z tot))
         (trans (cong ((s + x) ⊓_) (Q.p≤q⇒p⊓q≡p (sum≤0⇒≤ {s} {x} (nonPos-sum hX))))
                (Q.⊓-idem (s + x)))))

  spread-npn : spread s (X ++ Y ++ Z) ≡ y
  spread-npn = trans (cong₂ _-_ vmax-npn vmin-npn) (lemma-spread′ s x y)

  abs-npn : absSum (X ++ Y ++ Z) ≡ y + y
  abs-npn =
    trans (absSum-++ X (Y ++ Z))
     (trans (cong (absSum X +_) (absSum-++ Y Z))
      (trans (cong₂ (λ a b → a + (b + absSum Z)) (absSum-nonPos hX) (absSum-nonNeg hY))
       (trans (cong (λ w → (- x) + (y + w)) (absSum-nonPos hZ))
              (lemma-abs′ x y z tot))))

  spread-twice-npn : spread s (X ++ Y ++ Z) + spread s (X ++ Y ++ Z) ≡ absSum (X ++ Y ++ Z)
  spread-twice-npn = trans (cong (λ w → w + w) spread-npn) (sym abs-npn)

------------------------------------------------------------------------
-- Unimodal chains

-- A chain is unimodal when its increments are two blocks of one sign
-- around a block of the other sign.
data Unimodal : List ℚ → Set where
  pnp : ∀ {X Y Z} → All (0ℚ ≤_) X → All (_≤ 0ℚ) Y → All (0ℚ ≤_) Z → Unimodal (X ++ Y ++ Z)
  npn : ∀ {X Y Z} → All (_≤ 0ℚ) X → All (0ℚ ≤_) Y → All (_≤ 0ℚ) Z → Unimodal (X ++ Y ++ Z)

private
  sum3 : ∀ X Y Z → sumℚ (X ++ Y ++ Z) ≡ sumℚ X + sumℚ Y + sumℚ Z
  sum3 X Y Z = trans (sum-++ X (Y ++ Z))
                 (trans (cong (sumℚ X +_) (sum-++ Y Z)) (sym (Q.+-assoc (sumℚ X) (sumℚ Y) (sumℚ Z))))

-- Theorem. A closed unimodal chain has twice its spread equal to the sum
-- of the absolute increments, from every starting value.
spread-twice : ∀ {as} → Unimodal as → sumℚ as ≡ 0ℚ → ∀ s → spread s as + spread s as ≡ absSum as
spread-twice (pnp {X} {Y} {Z} hX hY hZ) tot s =
  PNP.spread-twice-pnp hX hY hZ s (trans (sym (sum3 X Y Z)) tot)
spread-twice (npn {X} {Y} {Z} hX hY hZ) tot s =
  NPN.spread-twice-npn hX hY hZ s (trans (sym (sum3 X Y Z)) tot)

------------------------------------------------------------------------
-- vmax and vmin are the extreme vertices

-- The vertices of the chain from s.
chain : ℚ → List ℚ → List ℚ
chain s []       = s ∷ []
chain s (a ∷ as) = s ∷ chain (s + a) as

vmax-ub : ∀ s as → All (_≤ vmax s as) (chain s as)
vmax-ub s []       = Q.≤-refl ∷ []
vmax-ub s (a ∷ as) =
  Q.p≤p⊔q s _ ∷ All.map (λ {z} (h : z ≤ vmax (s + a) as) → Q.≤-trans h (Q.p≤q⊔p s (vmax (s + a) as))) (vmax-ub (s + a) as)

vmin-lb : ∀ s as → All (vmin s as ≤_) (chain s as)
vmin-lb s []       = Q.≤-refl ∷ []
vmin-lb s (a ∷ as) =
  Q.p⊓q≤p s _ ∷ All.map (λ {z} (h : vmin (s + a) as ≤ z) → Q.≤-trans (Q.p⊓q≤q s (vmin (s + a) as)) h) (vmin-lb (s + a) as)

vmax-mem : ∀ s as → vmax s as ∈ chain s as
vmax-mem s []       = here refl
vmax-mem s (a ∷ as) with Q.⊔-sel s (vmax (s + a) as)
... | inj₁ eq = here eq
... | inj₂ eq = there (subst (_∈ chain (s + a) as) (sym eq) (vmax-mem (s + a) as))

vmin-mem : ∀ s as → vmin s as ∈ chain s as
vmin-mem s []       = here refl
vmin-mem s (a ∷ as) with Q.⊓-sel s (vmin (s + a) as)
... | inj₁ eq = here eq
... | inj₂ eq = there (subst (_∈ chain (s + a) as) (sym eq) (vmin-mem (s + a) as))
