{-# OPTIONS --safe --without-K #-}
-- The perimeter of the hexagon of Arithmetic.FarPointHexagon.
--
-- Eto, The Integers We Thought We Knew, Lemma A.6(d):
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- In an ordered domain K with embedding ι let a be a length of (t − ρ, ρ)
-- (Arithmetic.OrderedDomainLength.IsLenK). The six edges of the hexagon have
-- lengths ι(2ρ), a, a, ι(2ρ), a, a, so
--
--     perimeter = 4ρ + 4a = H + H,    H = ι(ρ+ρ) + (a + a).
--
-- H is the half perimeter used by Arithmetic.FarPointBound. A tower K that
-- contains a for given ρ, t exists by Arithmetic.FiniteLengthTower.
module Arithmetic.FarPointHexagonPer where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EuclidLength using (norm²)
open import Arithmetic.FarPointHexagon using (hexEdges)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Arithmetic.ProjectionChain using (neg)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (_++_; _∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _<_) renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_; _*_ to _*ℚ_; -_ to -ℚ_; _-_ to _-ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#; _≤_) renaming (_+_ to _⊕_; _*_ to _⊗_)
  open Lemmas K hiding (_<_)
  open Embedding E
  open Lengths K E using (IsLenK; mkLen; lengths; group)
  open LengthLaws (lengths) using (len-neg)

  private
    Lw = lengths

    ι-nonneg : ∀ {x} → 0ℚ ≤ℚ x → 0# ≤ ι x
    ι-nonneg h = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ h)

  -- The horizontal edge (x, 0), x ≥ 0, has length ι x.
  len-horizontal : ∀ x → 0ℚ ≤ℚ x → IsLenK (x , 0ℚ) (ι x)
  len-horizontal x 0≤x = mkLen (ι-nonneg 0≤x)
    (trans (sym (ι-* x x)) (cong ι (sym (Q.+-identityʳ (x *ℚ x)))))

  -- Reflecting the first coordinate keeps the length.
  len-reflect : ∀ {x y a} → IsLenK (x , y) a → IsLenK (-ℚ x , y) a
  len-reflect {x} {y} (mkLen nn sq) = mkLen nn (trans sq (cong ι (lem x y)))
    where lem : ∀ x y → x *ℚ x +ℚ y *ℚ y ≡ (-ℚ x) *ℚ (-ℚ x) +ℚ y *ℚ y
          lem = solve-∀

  module _ (ρ t : ℚ) (0<ρ : 0ℚ < ρ) (ρ<t : ρ < t) {a : Carrier}
           (la : IsLenK (t -ℚ ρ , ρ) a) where
    private
      0≤2ρ : 0ℚ ≤ℚ ρ +ℚ ρ
      0≤2ρ = Lemmas.add⁺ ℚ-domain (Q.<⇒≤ 0<ρ) (Q.<⇒≤ 0<ρ)
      le₁ = len-horizontal (ρ +ℚ ρ) 0≤2ρ
      le₃ = len-reflect la
      H : Carrier
      H = ι (ρ +ℚ ρ) ⊕ (a ⊕ a)

    -- The perimeter of the hexagon is H + H.
    hexagon-per : Per group Lw (hexEdges ρ t 0<ρ ρ<t) (H ⊕ H)
    hexagon-per = subst (Per group Lw _) (sym tot)
      (cons le₁ (cons la (cons le₃ (cons (len-neg le₁) (cons (len-neg la) (cons (len-neg le₃) nil))))))
      where
      open Per
      open S using (solve; _:+_; _:*_; :-_; _:=_; con)
      tot : H ⊕ H ≡ ι (ρ +ℚ ρ) ⊕ (a ⊕ (a ⊕ (ι (ρ +ℚ ρ) ⊕ (a ⊕ (a ⊕ 0#)))))
      tot = solve 2 (λ x y → ((x :+ (y :+ y)) :+ (x :+ (y :+ y))) := (x :+ (y :+ (y :+ (x :+ (y :+ (y :+ con (+ 0)))))))) refl (ι (ρ +ℚ ρ)) a
