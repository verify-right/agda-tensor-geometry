{-# OPTIONS --safe --without-K #-}
-- A product of ordinary and high factors splits as the ordinary subproduct times a multiple of a power
-- of two.
--
-- Each entry of the list is one of two kinds, recorded by the constructors of `Entry`:
--   * `ordinary f`: a decomposed factor f of `Arithmetic.TemplateRemainder` (X = Z + G + L with
--     ∣X∣ ≤ M and ∣L∣ ≤ e). It contributes its remainder Z + G to the product.
--   * `high x e w`: an integer x with a witness w that 2^e divides x (`Divides2^` of
--     `Arithmetic.HighCorrectionProduct`).
-- A high entry cannot be built without its divisibility witness, and an ordinary entry cannot be built
-- without its two bounds, so no side condition on the list is needed. A dedicated sum type is used rather
-- than `Arithmetic.CorrectionWidth.Tag`, because the two kinds carry different data.
--
-- With T the ordinary subproduct Π(Zᵢ + Gᵢ) and E the sum of the high exponents, the results are
--     Π(all entries) ≡ T · Π(high xⱼ)                         (`product-split`)
--     Π(all entries) ≡ T · (c · 2^E)  for some integer c       (`template-product`)
--     ∣T∣ ≤ Π(Mᵢ + eᵢ)                                          (`template-product-bound`)
-- The first is induction on the list: an ordinary head joins T by associativity, and a high head moves
-- past T by commutativity. The second rewrites Π(high xⱼ) with `high-correction-product-∣`. The bound
-- on T is `Arithmetic.TemplateRemainder.product-bound` applied to the ordinary entries. Neither c nor the
-- high entries need a magnitude bound; c is an exact integer quotient, possibly zero or negative.
--
-- This is elementary bookkeeping for the template-plus-correction expansion of a product, not a port
-- of a numbered theorem. Context: "Arithmetic tensor geometry",
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
module Arithmetic.TemplateProduct where

open import Data.Integer.Base using (ℤ; _+_; _*_)
import Data.Integer.Properties as ZP
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Arithmetic.HeightCalculus using (Bound)
open import Arithmetic.TemplateRemainder using (Factor; template; capacity; product-bound)
open import Arithmetic.HighCorrectionProduct as HCP
  using (two; _^_; _∣_; Divides2^; total-exponent; total-product; high-correction-product-∣)

------------------------------------------------------------------------
-- Entries and their values.

data Entry : Set where
  ordinary : Factor → Entry
  high     : (x : ℤ) (e : ℕ) → Divides2^ (x , e) → Entry

-- An ordinary entry contributes its remainder Z + G; a high entry contributes x.
value : Entry → ℤ
value (ordinary f) = Factor.Z f + Factor.G f
value (high x _ _) = x

-- The product of all entries.
product : List Entry → ℤ
product es = HCP.product (map value es)

------------------------------------------------------------------------
-- The ordinary and high sublists.

ordinary-part : List Entry → List Factor
ordinary-part []                 = []
ordinary-part (ordinary f ∷ es)  = f ∷ ordinary-part es
ordinary-part (high _ _ _ ∷ es)  = ordinary-part es

high-part : List Entry → List (ℤ × ℕ)
high-part []                 = []
high-part (ordinary _ ∷ es)  = high-part es
high-part (high x e _ ∷ es)  = (x , e) ∷ high-part es

high-witnesses : ∀ es → All Divides2^ (high-part es)
high-witnesses []                 = []
high-witnesses (ordinary _ ∷ es)  = high-witnesses es
high-witnesses (high _ _ w ∷ es)  = w ∷ high-witnesses es

-- The sum E of the high exponents.
high-exponent : List Entry → ℕ
high-exponent es = total-exponent (high-part es)

------------------------------------------------------------------------
-- Exact splitting of the product.

private
  -- x · (t · h) ≡ t · (x · h).
  swap-head : ∀ x t h → x * (t * h) ≡ t * (x * h)
  swap-head x t h =
    trans (sym (ZP.*-assoc x t h)) (trans (cong (_* h) (ZP.*-comm x t)) (ZP.*-assoc t x h))

-- Π(all entries) ≡ Π(ordinary remainders) · Π(high entries).
product-split : ∀ es → product es ≡ template (ordinary-part es) * total-product (high-part es)
product-split []                 = refl
product-split (ordinary f ∷ es)  =
  trans (cong (value (ordinary f) *_) (product-split es))
        (sym (ZP.*-assoc (value (ordinary f)) (template (ordinary-part es)) (total-product (high-part es))))
product-split (high x e _ ∷ es)  =
  trans (cong (x *_) (product-split es))
        (swap-head x (template (ordinary-part es)) (total-product (high-part es)))

-- Π(all entries) ≡ Π(ordinary remainders) · (c · 2^E) for an integer c.
template-product : ∀ es →
  Σ[ c ∈ ℤ ] product es ≡ template (ordinary-part es) * (c * two ^ high-exponent es)
template-product es =
  proj₁ hc , trans (product-split es) (cong (template (ordinary-part es) *_) (proj₂ hc))
  where hc = high-correction-product-∣ (high-part es) (high-witnesses es)

-- The same splitting together with the row-18 bound ∣Π(Zᵢ + Gᵢ)∣ ≤ Π(Mᵢ + eᵢ) on the ordinary
-- subproduct.
template-product-bound : ∀ es →
  Σ[ c ∈ ℤ ] (product es ≡ template (ordinary-part es) * (c * two ^ high-exponent es))
           × Bound (capacity (ordinary-part es)) (template (ordinary-part es))
template-product-bound es =
  proj₁ (template-product es) , proj₂ (template-product es) , product-bound (ordinary-part es)
