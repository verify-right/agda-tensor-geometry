{-# OPTIONS --safe --without-K #-}
-- Lemmas shared by the constructions of the crossings of a line with conv Z
-- (Arithmetic.EdgeCutCrossings, Arithmetic.EdgeCutCrossingsOrdered).
--
-- * Z as a site vector with all sites selected: `hull-sites`, `in-Z`, `index`.
-- * Chord lemmas. If conv Z ∩ line(p, q) ⊆ [x₁, x₂] (`chord`), then conv Z ∩ line ⊆ conv [x₁, x₂]
--   (`Chord.LH`), and x₁ ≠ x₂ whenever p ≠ q lie in conv Z (`Chord.distinct`).
module Arithmetic.EdgeCutLine where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.Orientation using (orient; orient-same₂; orient-same₃)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.SegmentEndpoints using (Seg)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (⊤) renaming (_∈_ to _∈ˢ_)
open import Data.Fin.Subset.Properties using (∈⊤)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_; _≤_; _-_; _+_; _*_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Vec.Base as V
open import Data.Vec.Membership.Propositional.Properties using (∈-fromList⁻; ∈-lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open Calc QPlane using (Conv; gen; conv-mono; conv-mix)

-- The index of a member in the site vector of a list.
index : ∀ (Z : List Point) {x} → x ∈ Z → ∃ λ i → V.lookup (V.fromList Z) i ≡ x
index (_ ∷ _) (here refl) = zero , refl
index (_ ∷ Z) (there m) = let i , e = index Z m in suc i , e

member : ∀ (Z : List Point) (i : Fin (length Z)) → V.lookup (V.fromList Z) i ∈ Z
member Z i = ∈-fromList⁻ (∈-lookup i (V.fromList Z))

hull-sites : ∀ Z {x} → InHull Z x → Conv (sites (V.lookup (V.fromList Z)) ⊤) x
hull-sites Z h = conv-mono (λ m → let i , e = index Z m in i , ∈⊤ , e) (hull→conv h)

in-Z : ∀ Z {x} → Conv (sites (V.lookup (V.fromList Z)) ⊤) x → InHull Z x
in-Z Z h = conv→hull (conv-mono (λ { (i , _ , refl) → member Z i }) h)

cancel : ∀ k d → (k - d) + d ≡ k
cancel = solve-∀

lt-sub : ∀ {d k} → 0ℚ < k - d → d < k
lt-sub {d} {k} h = subst₂ _<_ (Q.+-identityˡ d) (cancel k d) (Q.+-monoˡ-< d h)

gt-sub : ∀ {d k} → k - d < 0ℚ → k < d
gt-sub {d} {k} h = subst₂ _<_ (cancel k d) (Q.+-identityˡ d) (Q.+-monoˡ-< d h)

dot-on-line : ∀ {k d} → k - d ≡ 0ℚ → d ≡ k
dot-on-line {k} {d} h = trans (rev k d) (trans (cong (k -_) h) (z k))
  where
  rev : ∀ k d → d ≡ k - (k - d)
  rev = solve-∀
  z : ∀ k → k - 0ℚ ≡ k
  z = solve-∀

line-on : ∀ {k d} → d ≡ k → k - d ≡ 0ℚ
line-on {k} {d} h = trans (cong (k -_) h) (Q.+-inverseʳ k)

combo : ∀ α β y → α + β ≡ 1ℚ → add (scale α y) (scale β y) ≡ y
combo α β (y₁ , y₂) s = cong₂ _,_ (l α β y₁ s) (l α β y₂ s)
  where
  l : ∀ α β y → α + β ≡ 1ℚ → α * y + β * y ≡ y
  l α β y s = trans (sym (Q.*-distribʳ-+ y α β)) (trans (cong (_* y) s) (Q.*-identityˡ y))

-- Consequences of the chord property conv Z ∩ line(p, q) ⊆ [x₁, x₂].
module Chord (p q : Point) (Z : List Point) (x₁ x₂ : Point)
  (chord : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ → Seg x₁ x₂ x) where

  LH : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ → InHull (x₁ ∷ x₂ ∷ []) x
  LH {x} h l = go (chord h l)
    where
    go : Seg x₁ x₂ x → InHull (x₁ ∷ x₂ ∷ []) x
    go (α , β , nα , nβ , s , e) = conv→hull (subst (Conv (∈L (x₁ ∷ x₂ ∷ []))) (sym e)
      (conv-mix α β nα nβ s (gen (here refl)) (gen (there (here refl)))))

  distinct : InHull Z p → InHull Z q → (p ≡ q → ⊥) → x₁ ≡ x₂ → ⊥
  distinct ip iq p≢q e = p≢q (trans (pt ip (orient-same₂ p q)) (sym (pt iq (orient-same₃ p q))))
    where
    pt′ : ∀ {x} → Seg x₁ x₂ x → x ≡ x₁
    pt′ (α , β , _ , _ , s , eq) = trans eq (trans (cong (λ y → add (scale α x₁) (scale β y)) (sym e)) (combo α β x₁ s))
    pt : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ → x ≡ x₁
    pt h l = pt′ (chord h l)
