{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 for a finite set S on the line y = cy (a segment), from 1-D price laws.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- For S on the line y = cy the set S′ = S ∪ {L, R} lies on that line, and
-- the width of a set Z on the line is the length of the segment conv Z,
-- w Z = ι (max x − min x) (the 1-D case of Arithmetic.WidthMask.wMask-flat).
-- The trace from S′ to S has two cuts, at the end points a = min S and
-- c = max S:  S′ ⇒ S ∪ {R} ⇒ S.  The hexagon bound is
-- 2t ≤ 2ρ + 2a′ for a′ the length of (t − ρ, ρ).
--
-- Price laws used (`PriceLaws1D`), for sets on the line:
--   cut-sub  price Z ≤ price Z′ + price Z⁻ when Z ⊆ Z′ ∪ Z⁻ and the widths add up
--            (Lemma A.8, one dimension);
--   flat≤    price Z ≤ w Z                  (Lemma A.9, one dimension).
-- Together they give e Z′ ≤ e Z, e = w − price, for each cut.
module Arithmetic.A10Collinear where

open import Arithmetic.A10Compare using (module Excess)
open import Arithmetic.A10Finite using (InSquare; far-set)
open import Arithmetic.A10Limit using (HasRoots)
open import Arithmetic.A10Trace using (farT⁺; farT⁺->)
open import Arithmetic.A6toA10 using (module Assemble)
open import Arithmetic.FarPointHexagon using (L; R)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_; _++_; []; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _⊔_; _⊓_)
  renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _<_ to _<ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

------------------------------------------------------------------------
-- Extent of a finite set of points along the x-axis

hiS loS : ℚ → List Vec → ℚ
hiS s = foldr (λ z m → proj₁ z ⊔ m) s
loS s = foldr (λ z m → proj₁ z ⊓ m) s

hiS-seed : ∀ s Zs → s ≤ℚ hiS s Zs
hiS-seed s [] = Q.≤-refl
hiS-seed s (z ∷ Zs) = Q.≤-trans (hiS-seed s Zs) (Q.p≤q⊔p (proj₁ z) _)

hiS-ub : ∀ {s Zs z} → z ∈ Zs → proj₁ z ≤ℚ hiS s Zs
hiS-ub (here refl) = Q.p≤p⊔q _ _
hiS-ub {s} {z ∷ Zs} (there h) = Q.≤-trans (hiS-ub {s} h) (Q.p≤q⊔p (proj₁ z) _)

hiS-lub : ∀ {s B} Zs → s ≤ℚ B → (∀ {z} → z ∈ Zs → proj₁ z ≤ℚ B) → hiS s Zs ≤ℚ B
hiS-lub [] s≤B h = s≤B
hiS-lub (z ∷ Zs) s≤B h = Q.⊔-lub (h (here refl)) (hiS-lub Zs s≤B (h ∘ there))

loS-seed : ∀ s Zs → loS s Zs ≤ℚ s
loS-seed s [] = Q.≤-refl
loS-seed s (z ∷ Zs) = Q.≤-trans (Q.p⊓q≤q (proj₁ z) _) (loS-seed s Zs)

loS-lb : ∀ {s Zs z} → z ∈ Zs → loS s Zs ≤ℚ proj₁ z
loS-lb (here refl) = Q.p⊓q≤p _ _
loS-lb {s} {z ∷ Zs} (there h) = Q.≤-trans (Q.p⊓q≤q (proj₁ z) _) (loS-lb {s} h)

loS-glb : ∀ {s B} Zs → B ≤ℚ s → (∀ {z} → z ∈ Zs → B ≤ℚ proj₁ z) → B ≤ℚ loS s Zs
loS-glb [] B≤s h = B≤s
loS-glb (z ∷ Zs) B≤s h = Q.⊓-glb (h (here refl)) (loS-glb Zs B≤s (h ∘ there))

-- The minimum is attained.
loS-attained : ∀ s Zs → (loS s Zs ≡ s) ⊎ Σ Vec (λ z → z ∈ Zs × proj₁ z ≡ loS s Zs)
loS-attained s [] = inj₁ refl
loS-attained s (z ∷ Zs) with Q.⊓-sel (proj₁ z) (loS s Zs)
... | inj₁ e = inj₂ (z , here refl , sym e)
... | inj₂ e with loS-attained s Zs
...   | inj₁ e′ = inj₁ (trans e e′)
...   | inj₂ (z′ , m , e′) = inj₂ (z′ , there m , trans e′ (sym e))

hi lo width : List Vec → ℚ
hi [] = 0ℚ
hi (p ∷ Zs) = hiS (proj₁ p) Zs
lo [] = 0ℚ
lo (p ∷ Zs) = loS (proj₁ p) Zs
width Z = hi Z -ℚ lo Z

hi-ub : ∀ {Z z} → z ∈ Z → proj₁ z ≤ℚ hi Z
hi-ub {p ∷ Zs} (here refl) = hiS-seed _ Zs
hi-ub {p ∷ Zs} (there h) = hiS-ub h

hi-lub : ∀ {B} p Zs → (∀ {z} → z ∈ (p ∷ Zs) → proj₁ z ≤ℚ B) → hi (p ∷ Zs) ≤ℚ B
hi-lub p Zs h = hiS-lub Zs (h (here refl)) (h ∘ there)

lo-lb : ∀ {Z z} → z ∈ Z → lo Z ≤ℚ proj₁ z
lo-lb {p ∷ Zs} (here refl) = loS-seed _ Zs
lo-lb {p ∷ Zs} (there h) = loS-lb h

lo-glb : ∀ {B} p Zs → (∀ {z} → z ∈ (p ∷ Zs) → B ≤ℚ proj₁ z) → B ≤ℚ lo (p ∷ Zs)
lo-glb p Zs h = loS-glb Zs (h (here refl)) (h ∘ there)

lo-attained : ∀ p Zs → Σ Vec (λ z → z ∈ (p ∷ Zs) × proj₁ z ≡ lo (p ∷ Zs))
lo-attained p Zs with loS-attained (proj₁ p) Zs
... | inj₁ e = p , here refl , sym e
... | inj₂ (z , m , e) = z , there m , e
