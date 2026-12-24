{-# OPTIONS --safe --without-K #-}
-- Sums of products of cylinders over a commutative ring R (paper 161, Definition 1.1, specialised to a fixed block partition).
--
-- A point is a tuple x = (x₀,…,x_{T−1}) of blocks, x_i : X i.  A cylinder in block i is a function that ignores block i.
-- It is represented by its factor g : Rest i → R on the other blocks (`Rest i`), so independence of block i holds by construction;
-- as a function of x it is `g (restrict i x)`.
-- A term is a T-tuple of cylinders, one in each block i; its value is their product.  A certificate `Cyl f` is a list of r terms with
-- f x ≈ Σ_j Π_i h_{j,i}(x).  Scope-preserving laws, all with explicit term counts:
--   * `add`        : r + r′ terms for f + g;
--   * `mul`        : r·r′ terms for f·g (a product of two cylinders in block i is a cylinder in block i);
--   * `block-substitute` : substitution x_t := φ_t(x′_t) keeps the number of terms;
--   * `const`, `scale`   : c·f has the terms of f (T ≥ 1).
-- Non-claim: substitutions that mix blocks do not preserve cylinders (see `Tensor.CylinderExample`).
open import Algebra.Bundles using (CommutativeRing)
module Tensor.Cylinder {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_*_ to _*ℕ_; _+_ to _+ℕ_)
open import Algebra.FoldMap as FoldMap using (rules)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; length)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Level using (_⊔_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Relation.Binary.PropositionalEquality as ≡
import Data.List.Properties as LP
import Data.Nat.Properties as ℕP
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.IntegerSolver R using (solve; _:+_; _:*_; _:=_)

------------------------------------------------------------------------
-- Finite sums and products

sumL : List Carrier → Carrier
sumL [] = 0#
sumL (a ∷ as) = a + sumL as

sumL-++ : ∀ as bs → sumL (as ++ bs) ≈ sumL as + sumL bs
sumL-++ = FoldMap.Laws.++-homo +-monoid {h = sumL} (rules refl λ _ _ → refl)

sumL-scale : ∀ a bs → sumL (map (a *_) bs) ≈ a * sumL bs
sumL-scale a [] = sym (zeroʳ a)
sumL-scale a (b ∷ bs) = trans (+-cong refl (sumL-scale a bs)) (sym (distribˡ a b _))

prodF : ∀ {n} → (Fin n → Carrier) → Carrier
prodF {zero} a = 1#
prodF {suc n} a = a zero * prodF (λ i → a (suc i))

prodF-* : ∀ {n} (a b : Fin n → Carrier) → prodF a * prodF b ≈ prodF (λ i → a i * b i)
prodF-* {zero} a b = *-identityˡ 1#
prodF-* {suc n} a b = trans
  (solve 4 (λ p q r s → (p :* q) :* (r :* s) := (p :* r) :* (q :* s)) refl (a zero) (prodF (λ i → a (suc i))) (b zero) (prodF (λ i → b (suc i))))
  (*-cong refl (prodF-* (λ i → a (suc i)) (λ i → b (suc i))))

prodF-1 : ∀ n → prodF {n} (λ _ → 1#) ≈ 1#
prodF-1 zero = refl
prodF-1 (suc n) = trans (*-cong refl (prodF-1 n)) (*-identityˡ 1#)

------------------------------------------------------------------------
-- Points, restriction, terms

module _ {T : ℕ} (X : Fin T → Set) where

  Pt : Set
  Pt = ∀ i → X i

  -- The blocks other than i.
  Rest : Fin T → Set
  Rest i = ∀ j → j ≢ i → X j

  restrict : ∀ i → Pt → Rest i
  restrict i x j _ = x j

  -- One cylinder in each block.
  Term : Set c
  Term = ∀ i → Rest i → Carrier

  evalTerm : Term → Pt → Carrier
  evalTerm t x = prodF (λ i → t i (restrict i x))

  evalSum : List Term → Pt → Carrier
  evalSum ts x = sumL (map (λ t → evalTerm t x) ts)

  -- f is a sum of r products of cylinders.
  record Cyl (f : Pt → Carrier) : Set (c ⊔ ℓ) where
    constructor cyl
    field
      terms : List Term
      sound : ∀ x → f x ≈ evalSum terms x
    r : ℕ
    r = length terms
  open Cyl public

  ----------------------------------------------------------------------
  -- add

  evalSum-++ : ∀ as bs x → evalSum (as ++ bs) x ≈ evalSum as x + evalSum bs x
  evalSum-++ [] bs x = sym (+-identityˡ _)
  evalSum-++ (a ∷ as) bs x = trans (+-cong refl (evalSum-++ as bs x)) (sym (+-assoc _ _ _))

  add : ∀ {f g} → Cyl f → Cyl g → Cyl (λ x → f x + g x)
  add (cyl ts s) (cyl us u) = cyl (ts ++ us) (λ x → trans (+-cong (s x) (u x)) (sym (evalSum-++ ts us x)))

  ----------------------------------------------------------------------
  -- mul

  mulTerm : Term → Term → Term
  mulTerm t u i rest = t i rest * u i rest

  evalTerm-mul : ∀ t u x → evalTerm (mulTerm t u) x ≈ evalTerm t x * evalTerm u x
  evalTerm-mul t u x = sym (prodF-* (λ i → t i (restrict i x)) (λ i → u i (restrict i x)))

  mulCert : List Term → List Term → List Term
  mulCert ts us = concatMap (λ t → map (mulTerm t) us) ts

  evalSum-scale : ∀ t us x → evalSum (map (mulTerm t) us) x ≈ evalTerm t x * evalSum us x
  evalSum-scale t [] x = sym (zeroʳ _)
  evalSum-scale t (u ∷ us) x = trans (+-cong (evalTerm-mul t u x) (evalSum-scale t us x)) (sym (distribˡ _ _ _))

  evalSum-mul : ∀ ts us x → evalSum (mulCert ts us) x ≈ evalSum ts x * evalSum us x
  evalSum-mul [] us x = sym (zeroˡ _)
  evalSum-mul (t ∷ ts) us x = begin
    evalSum (map (mulTerm t) us ++ mulCert ts us) x
      ≈⟨ evalSum-++ (map (mulTerm t) us) (mulCert ts us) x ⟩
    evalSum (map (mulTerm t) us) x + evalSum (mulCert ts us) x
    ≈⟨ +-cong (evalSum-scale t us x) (evalSum-mul ts us x) ⟩
    evalTerm t x * evalSum us x + evalSum ts x * evalSum us x
      ≈⟨ sym (distribʳ _ _ _) ⟩
    (evalTerm t x + evalSum ts x) * evalSum us x ∎

  length-mulCert : ∀ ts us → length (mulCert ts us) ≡ length ts *ℕ length us
  length-mulCert [] us = ≡.refl
  length-mulCert (t ∷ ts) us = ≡.trans (LP.length-++ (map (mulTerm t) us) {mulCert ts us})
    (≡.cong₂ _+ℕ_ (LP.length-map (mulTerm t) us) (length-mulCert ts us))

  mul : ∀ {f g} → Cyl f → Cyl g → Cyl (λ x → f x * g x)
  mul (cyl ts s) (cyl us u) = cyl (mulCert ts us) (λ x → trans (*-cong (s x) (u x)) (sym (evalSum-mul ts us x)))

  ----------------------------------------------------------------------
  -- block-substitute

module _ {T : ℕ} {X Y : Fin T → Set} (φ : ∀ i → Y i → X i) where

  substPt : Pt Y → Pt X
  substPt y i = φ i (y i)

  substRest : ∀ i → Rest Y i → Rest X i
  substRest i rest j p = φ j (rest j p)

  substTerm : Term X → Term Y
  substTerm t i rest = t i (substRest i rest)

  -- Precomposition by a blockwise map: the term count and the scope of every factor are unchanged.
  block-substitute : ∀ {f} → (k : Cyl X f) → Cyl Y (λ y → f (substPt y))
  block-substitute (cyl ts s) = cyl (map substTerm ts) (λ y → trans (s (substPt y)) (go ts y))
    where
    go : ∀ ts y → evalSum X ts (substPt y) ≈ evalSum Y (map substTerm ts) y
    go [] y = refl
    go (t ∷ ts) y = +-cong refl (go ts y)

  length-block-substitute : ∀ {f} (k : Cyl X f) → length (terms (block-substitute k)) ≡ length (terms k)
  length-block-substitute k = LP.length-map substTerm (terms k)

------------------------------------------------------------------------
-- Constants and scaling (T ≥ 1): the constant c sits in block 0, the other factors are 1.

module _ {t : ℕ} (X : Fin (suc t) → Set) where

  constTerm : Carrier → Term X
  constTerm c zero _ = c
  constTerm c (suc i) _ = 1#

  const : ∀ c → Cyl X (λ _ → c)
  const c = cyl (constTerm c ∷ []) (λ x → sym (trans (+-identityʳ _) (trans (*-cong refl (prodF-1 t)) (*-identityʳ c))))

  scale : ∀ c {f} → Cyl X f → Cyl X (λ x → c * f x)
  scale c k = mul X (const c) k

  length-scale : ∀ c {f} (k : Cyl X f) → length (terms (scale c k)) ≡ length (terms k)
  length-scale c k = ≡.trans (length-mulCert X (constTerm c ∷ []) (terms k)) (ℕP.+-identityʳ _)
