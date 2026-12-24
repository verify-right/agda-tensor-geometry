{-# OPTIONS --safe --without-K #-}
-- The flat bound of Lemma A.9 for the price δL = wL (the width of the hull polygon).
--
-- Eto, The Integers We Thought We Knew, Lemmas A.9-A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- For Z on the line y = cy the hull polygon of Z is the segment between the extreme points
-- a, c of Z (`PlanarHullCollinear.extreme-pair`), so wL Z = wL {a, c} = ‖c − a‖ (`pair-wL`)
-- = ι |c₁ − a₁| ≤ ι (width Z). `flat-wL` is the field `flat≤` of
-- `A10Collinear⁺.Line⁺.PriceLaws1D⁺` for the price wL.
-- Assumptions: `AddPoint` and `Sub` (Arithmetic.WListPrice), which give `ListPrice wL`.
open import Arithmetic.A10Collinear using (module Line; hi; lo; width; hi-ub; lo-lb)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; ∣_∣) renaming (_<_ to _<ℚ_; _≤_ to _≤ℚ_; _-_ to _-ℚ_; _*_ to _*ℚ_; _+_ to _+ℚ_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)

module Arithmetic.WidthFlat (M : OrderedDomain) (EM : Embedding M)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v))
  (D : DistribOverSum (Lengths.group M EM) (Lengths.scaling M EM))
  (ℓ : Vec → OrderedDomain.Carrier M) (isℓ : ∀ e → Lengths.IsLenK M EM e (ℓ e))
  (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) where

open import Arithmetic.ConvexSplit using (diff)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (hull-seg; InHull)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.ListPrice using (module ListPrice)
open import Arithmetic.TriplePriceLeaf using (pair-wL)
open import Arithmetic.PlanarHullCollinear using (Collinear; ExtremePair; extreme-pair; hull⊆seg)
import Arithmetic.WListPrice as WP0
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

private
  module RD = OrderedDomain M
  module RL = Lemmas M
  module Len = Lengths M EM
  module Ln = Line M EM cx cy ρ 0<ρ
  open Embedding EM using (ι; ι-0; ι-*; ι-≤)
  module WP = WP0 Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ

  abs-cases : ∀ d → (∣ d ∣ ≡ d) ⊎ (∣ d ∣ ≡ ℚ.- d)
  abs-cases d with Q.≤-total 0ℚ d
  ... | inj₁ h = inj₁ (Q.0≤p⇒∣p∣≡p h)
  ... | inj₂ h = inj₂ (trans (sym (Q.∣-p∣≡∣p∣ d)) (Q.0≤p⇒∣p∣≡p (Q.neg-antimono-≤ h)))

  sq-abs : ∀ d → ∣ d ∣ *ℚ ∣ d ∣ ≡ d *ℚ d
  sq-abs d with abs-cases d
  ... | inj₁ e = cong (λ t → t *ℚ t) e
  ... | inj₂ e = trans (cong (λ t → t *ℚ t) e) (neg-sq d)
    where neg-sq : ∀ d → (ℚ.- d) *ℚ (ℚ.- d) ≡ d *ℚ d
          neg-sq = solve-∀

  -- |c − a| ≤ h − l when a, c ∈ [l, h].
  abs-le : ∀ {a c l h} → l ≤ℚ a → a ≤ℚ h → l ≤ℚ c → c ≤ℚ h → ∣ c -ℚ a ∣ ≤ℚ h -ℚ l
  abs-le {a} {c} {l} {h} la ah lc ch with abs-cases (c -ℚ a)
  ... | inj₁ e = Q.≤-trans (Q.≤-reflexive e) (Q.+-mono-≤ ch (Q.neg-antimono-≤ la))
  ... | inj₂ e = Q.≤-trans (Q.≤-reflexive (trans e (neg-diff c a))) (Q.+-mono-≤ ah (Q.neg-antimono-≤ lc))
    where neg-diff : ∀ c a → ℚ.- (c -ℚ a) ≡ a -ℚ c
          neg-diff = solve-∀

  y0 : ∀ (a c : Vec) → proj₂ a ≡ cy → proj₂ c ≡ cy → proj₂ c -ℚ proj₂ a ≡ 0ℚ
  y0 a c ea ec = trans (cong₂ _-ℚ_ ec ea) (Q.+-inverseʳ cy)

  -- A horizontal vector has length ι |d|.
  horiz-len : ∀ (a c : Vec) → proj₂ a ≡ cy → proj₂ c ≡ cy → ℓ (diff c a) ≡ ι ∣ proj₁ c -ℚ proj₁ a ∣
  horiz-len a c ea ec = LengthLaws.len-unique Len.lengths (isℓ (diff c a)) (Len.mkLen
    (RL.≤-trans (RL.≤-reflexive (sym ι-0)) (ι-≤ (Q.0≤∣p∣ (proj₁ c -ℚ proj₁ a))))
    (trans (sym (ι-* ∣ d ∣ ∣ d ∣)) (cong ι (trans (sq-abs d)
      (sym (trans (cong (λ t → d *ℚ d +ℚ t *ℚ t) (y0 a c ea ec)) (Q.+-identityʳ (d *ℚ d))))))))
    where d = proj₁ c -ℚ proj₁ a

  line⇒collinear : ∀ {Z} → Ln.OnLine Z → Collinear Z
  line⇒collinear {Z} onl {p} {q} {r} mp mq mr = trans (cong₂ (λ s t → orient s t r) (pt mp) (pt mq))
    (trans (cong (orient (proj₁ p , cy) (proj₁ q , cy)) (pt mr)) (flat3 (proj₁ p) (proj₁ q) (proj₁ r)))
    where
    pt : ∀ {z} → z ∈ Z → z ≡ (proj₁ z , cy)
    pt {z} m = cong (proj₁ z ,_) (onl m)
    ex : ∀ a b c y → (b -ℚ a) *ℚ (y -ℚ y) -ℚ (y -ℚ y) *ℚ (c -ℚ a) ≡ 0ℚ
    ex = solve-∀
    flat3 : ∀ a b c → orient (a , cy) (b , cy) (c , cy) ≡ 0ℚ
    flat3 a b c = ex a b c cy

module _ (AP : WP.AddPoint) (SB : WP.Sub) where
  private lp = WP.wList-ListPrice AP SB

  -- wL Z ≤ ι (width Z) for Z on the line y = cy.
  flat-wL : ∀ {Z} → Ln.OnLine Z → RD._≤_ (WP.wL Z) (Ln.w Z)
  flat-wL {[]} _ = RL.≤-trans (RL.≤-reflexive (sym ι-0)) (ι-≤ Q.≤-refl)
  flat-wL {z ∷ zs} onl = go (extreme-pair (line⇒collinear onl) (here refl))
    where
    go : (Σ Vec λ a → Σ Vec λ c → ExtremePair (z ∷ zs) a c) → RD._≤_ (WP.wL (z ∷ zs)) (Ln.w (z ∷ zs))
    go (a , c , ep@(a∈ , c∈ , _)) = RL.≤-trans
      (RL.≤-reflexive (trans (WP.wL-hull {z ∷ zs} {a ∷ c ∷ []} f g)
        (trans (pair-wL Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ total WP.wL lp a c) (horiz-len a c (onl a∈) (onl c∈)))))
      (ι-≤ (abs-le (lo-lb a∈) (hi-ub a∈) (lo-lb c∈) (hi-ub c∈)))
      where
      f : ∀ {y} → InHull (z ∷ zs) y → InHull (a ∷ c ∷ []) y
      f h = hull-seg {a ∷ c ∷ []} (here refl) (there (here refl)) (hull⊆seg (line⇒collinear onl) ep h)
      g : ∀ {y} → InHull (a ∷ c ∷ []) y → InHull (z ∷ zs) y
      g = hull-sub {a ∷ c ∷ []} {z ∷ zs} (λ { (here refl) → a∈ ; (there (here refl)) → c∈ })

  -- The wire law of Assemble.Price: the two far points (cx ∓ t, cy) are at distance t + t.
  wire-wL : ∀ t → 0ℚ ≤ℚ t → WP.wL ((cx -ℚ t , cy) ∷ (cx +ℚ t , cy) ∷ []) ≡ ι (t +ℚ t)
  wire-wL t 0≤t = trans (pair-wL Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ total WP.wL lp (cx -ℚ t , cy) (cx +ℚ t , cy))
    (trans (horiz-len (cx -ℚ t , cy) (cx +ℚ t , cy) refl refl)
      (cong ι (trans (cong ∣_∣ (span cx t)) (Q.0≤p⇒∣p∣≡p (Q.+-mono-≤ 0≤t 0≤t)))))
    where
    span : ∀ c t → (c +ℚ t) -ℚ (c -ℚ t) ≡ t +ℚ t
    span = solve-∀

  -- Monotonicity on all lists, the empty one included.
  mono-wL : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → RD._≤_ (WP.wL Z) (WP.wL Z′)
  mono-wL {[]} {[]} _ = RL.≤-refl
  mono-wL {[]} {z ∷ zs} _ = RL.≤-trans (RL.≤-reflexive (sym (point z)))
    (grows {z ∷ []} {z ∷ zs} {z} (here refl) (λ { (here refl) → here refl }))
    where open ListPrice lp
  mono-wL {z ∷ zs} {Z′} sub = ListPrice.grows lp {z ∷ zs} {Z′} {z} (here refl) sub
