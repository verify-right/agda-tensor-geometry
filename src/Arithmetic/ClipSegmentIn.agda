{-# OPTIONS --safe --without-K #-}
-- Where a chord of the convex walk meets the cut line.
--
-- Let T be a `TOrderedRotation` of a convex polygon, X a cut of its walk by
-- ⟨u,·⟩ = c, x₁ and x₂ the crossing points of the exit and entry edges.
--
-- Theorem `chord-in-gen`. If a, b are vertices of the walk and s a + t b
-- (s, t ≥ 0, s + t = 1) lies on the line ⟨u,·⟩ = c, then
-- s a + t b ∈ conv {x₁, x₂} ⊆ Conv (Gen X).
--
-- Proof. Every vertex lies to the left of the exit edge ed and of the entry
-- edge ed′ (Arithmetic.ClipVertexLeft, from the cyclic order of
-- Arithmetic.ClipChordSide), hence so does every convex combination. For y on
-- the line and x = q + t·a on the line,
--     ⟨u,u⟩ cross a (y − q) = (vd x − vd y) ⟨u,a⟩,     vd p = u₂p₁ − u₁p₂,
-- so ⟨u,ed⟩ < 0 gives vd x₁ ≤ vd y and ⟨u,ed′⟩ > 0 gives vd y ≤ vd x₂.
-- Arithmetic.ClipLineSegment.between finishes.
module Arithmetic.ClipSegmentIn where

open import Arithmetic.ClipChordPosition using (cut-norm-pos)
open import Arithmetic.ClipChordSide using (ed-cyclic; ed′-cyclic; exit-neg; entry-pos)
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipHull using (Gen; x₁; x₂)
open import Arithmetic.ClipLineSegment using (between)
open import Arithmetic.ClipConvGen using (conv-ge₁)
open import Arithmetic.Zonogon using (∈L)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (TOrderedRotation; SortedRotation)
open import Arithmetic.ClipVertexLeft using (left-of)
open import Arithmetic.ClipExit using (Walk; cons)
open import Arithmetic.ClipWalk using (walk-++; walk-total; walk-unique)
open import Arithmetic.ClipZeroOrder using (ZeroOrder; vd; UOrd; DOrd)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale; diff)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; vertices; edges; Sorted)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Properties using (++-assoc)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative; nonPositive; positive; negative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Empty using (⊥-elim)

open Calc QPlane using (Conv; gen; conv-mix)

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} x y = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative x}} b {{nonNegative y}}}}

  -- Side identity.
  side-id : ∀ u₁ u₂ a₁ a₂ q₁ q₂ t y₁ y₂ →
    (u₁ * u₁ + u₂ * u₂) * (a₁ * (y₂ - q₂) - a₂ * (y₁ - q₁))
    ≡ ((u₁ * y₁ + u₂ * y₂) - (u₁ * (q₁ + t * a₁) + u₂ * (q₂ + t * a₂))) * (a₁ * u₂ - a₂ * u₁)
      + ((u₂ * (q₁ + t * a₁) - u₁ * (q₂ + t * a₂)) - (u₂ * y₁ - u₁ * y₂)) * (u₁ * a₁ + u₂ * a₂)
  side-id = solve-∀

  shift : ∀ b a → (b - a) + a ≡ b
  shift = solve-∀

  eq< : ∀ {x y z w : ℚ} → x ≡ y → z ≡ w → x ≤ z → y ≤ w
  eq< refl refl k = k

  -- 0 ≤ b − a gives a ≤ b; b − a ≤ 0 gives b ≤ a.
  sub≤ : ∀ {a b} → a ≤ b → 0ℚ ≤ b - a
  sub≤ {a} {b} h = eq< (Q.+-inverseʳ a) refl (Q.+-mono-≤ h (Q.≤-refl { - a }))

  from-pos : ∀ {a b} → 0ℚ ≤ b - a → a ≤ b
  from-pos {a} {b} h = eq< (Q.+-identityˡ a) (shift b a) (Q.+-mono-≤ h (Q.≤-refl {a}))

  from-neg : ∀ {a b} → b - a ≤ 0ℚ → b ≤ a
  from-neg {a} {b} h = eq< (shift b a) (Q.+-identityˡ a) (Q.+-mono-≤ h (Q.≤-refl {a}))

  div⁺ : ∀ {Δ W} → 0ℚ < W → 0ℚ ≤ Δ * W → 0ℚ ≤ Δ
  div⁺ {Δ} {W} 0<W h with Q.<-cmp Δ 0ℚ
  ... | tri< Δ<0 _ _ = ⊥-elim (Q.≤⇒≯ h (Q.negative⁻¹ (Δ * W) {{Q.neg*pos⇒neg Δ {{negative Δ<0}} W {{positive 0<W}}}}))
  ... | tri≈ _ e _ = Q.≤-reflexive (sym e)
  ... | tri> _ _ g = Q.<⇒≤ g

  div⁻ : ∀ {Δ W} → W < 0ℚ → 0ℚ ≤ Δ * W → Δ ≤ 0ℚ
  div⁻ {Δ} {W} W<0 h with Q.<-cmp Δ 0ℚ
  ... | tri< Δ<0 _ _ = Q.<⇒≤ Δ<0
  ... | tri≈ _ e _ = Q.≤-reflexive e
  ... | tri> _ _ g = ⊥-elim (Q.≤⇒≯ h (Q.negative⁻¹ (Δ * W) {{Q.pos*neg⇒neg Δ {{positive g}} W {{negative W<0}}}}))

  -- ⟨u,u⟩ cross a (y − q) = (vd x − vd y) ⟨u,a⟩ for y, x = q + t a on one level line.
  side-eq : ∀ u a q t y → dot u y ≡ dot u (add q (scale t a)) →
    dot u u * cross a (diff y q) ≡ (vd u (add q (scale t a)) - vd u y) * dot u a
  side-eq (u₁ , u₂) (a₁ , a₂) (q₁ , q₂) t (y₁ , y₂) line =
    trans (side-id u₁ u₂ a₁ a₂ q₁ q₂ t y₁ y₂) (trans (cong₂ _+_ z0 refl) (Q.+-identityˡ _))
    where
    sub0 : ∀ {a b : ℚ} → a ≡ b → a - b ≡ 0ℚ
    sub0 {a} refl = Q.+-inverseʳ a
    z0 : ((u₁ * y₁ + u₂ * y₂) - (u₁ * (q₁ + t * a₁) + u₂ * (q₂ + t * a₂))) * (a₁ * u₂ - a₂ * u₁) ≡ 0ℚ
    z0 = trans (cong (_* (a₁ * u₂ - a₂ * u₁)) (sub0 line)) (Q.*-zeroˡ (a₁ * u₂ - a₂ * u₁))

  -- Exit side: ⟨u,a⟩ < 0 and y to the left of a give vd x ≤ vd y.
  exit-side : ∀ u a q t y → 0ℚ < dot u u → dot u a < 0ℚ → dot u y ≡ dot u (add q (scale t a)) →
    0ℚ ≤ cross a (diff y q) → vd u (add q (scale t a)) ≤ vd u y
  exit-side u a q t y n d<0 line left =
    from-neg {vd u y} (div⁻ d<0 (eq< refl (side-eq u a q t y line) (nn* (Q.<⇒≤ n) left)))

  -- Entry side: ⟨u,a⟩ > 0 gives vd y ≤ vd x.
  entry-side : ∀ u a q t y → 0ℚ < dot u u → 0ℚ < dot u a → dot u y ≡ dot u (add q (scale t a)) →
    0ℚ ≤ cross a (diff y q) → vd u y ≤ vd u (add q (scale t a))
  entry-side u a q t y n 0<d line left =
    from-pos (div⁺ 0<d (eq< refl (side-eq u a q t y line) (nn* (Q.<⇒≤ n) left)))

------------------------------------------------------------------------
-- The closed walk of a cut

private
  reassoc : ∀ p S e m → add p (add S (add e m)) ≡ add (add (add p S) e) m
  reassoc (p₁ , p₂) (s₁ , s₂) (e₁ , e₂) (m₁ , m₂) = cong₂ _,_ (l p₁ s₁ e₁ m₁) (l p₂ s₂ e₂ m₂)
    where
    l : ∀ p s e m → p + (s + (e + m)) ≡ ((p + s) + e) + m
    l = solve-∀

  lin-cross : ∀ a₁ a₂ q₁ q₂ s t x₁ x₂ y₁ y₂ → s + t ≡ 1ℚ →
    a₁ * ((s * x₂ + t * y₂) - q₂) - a₂ * ((s * x₁ + t * y₁) - q₁)
    ≡ s * (a₁ * (x₂ - q₂) - a₂ * (x₁ - q₁)) + t * (a₁ * (y₂ - q₂) - a₂ * (y₁ - q₁))
  lin-cross a₁ a₂ q₁ q₂ s t x₁ x₂ y₁ y₂ h =
    trans (id a₁ a₂ q₁ q₂ s t x₁ x₂ y₁ y₂)
      (trans (cong (λ k → S + (k - 1ℚ) * K) h) (trans (cong (λ k → S + k * K) (Q.+-inverseʳ 1ℚ))
        (trans (cong (S +_) (Q.*-zeroˡ K)) (Q.+-identityʳ S))))
    where
    S K : ℚ
    S = s * (a₁ * (x₂ - q₂) - a₂ * (x₁ - q₁)) + t * (a₁ * (y₂ - q₂) - a₂ * (y₁ - q₁))
    K = a₁ * q₂ - a₂ * q₁
    id : ∀ a₁ a₂ q₁ q₂ s t x₁ x₂ y₁ y₂ →
      a₁ * ((s * x₂ + t * y₂) - q₂) - a₂ * ((s * x₁ + t * y₁) - q₁)
      ≡ (s * (a₁ * (x₂ - q₂) - a₂ * (x₁ - q₁)) + t * (a₁ * (y₂ - q₂) - a₂ * (y₁ - q₁))) + ((s + t) - 1ℚ) * (a₁ * q₂ - a₂ * q₁)
    id = solve-∀

  -- Convex combinations of points to the left of a stay to its left.
  left-comb : ∀ a q s t x y → 0ℚ ≤ s → 0ℚ ≤ t → s + t ≡ 1ℚ → 0ℚ ≤ cross a (diff x q) → 0ℚ ≤ cross a (diff y q) →
    0ℚ ≤ cross a (diff (add (scale s x) (scale t y)) q)
  left-comb (a₁ , a₂) (q₁ , q₂) s t (x₁ , x₂) (y₁ , y₂) ns nt h lx ly =
    subst (0ℚ ≤_) (sym (lin-cross a₁ a₂ q₁ q₂ s t x₁ x₂ y₁ y₂ h))
      (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ (nn* ns lx) (nn* nt ly)))

-- The half-plane left of the directed line through a and q₀ is convex: it contains the hull of
-- any list of its points.
left-hull : ∀ (V : List Point) a q₀ → (∀ {v} → v ∈ V → 0ℚ ≤ cross a (diff v q₀)) →
  ∀ {x} → Conv (∈L V) x → 0ℚ ≤ cross a (diff x q₀)
left-hull V (a₁ , a₂) (q₁ , q₂) h {x₁ , x₂} cx =
  eq< refl (sym (ident a₁ a₂ q₁ q₂ x₁ x₂)) (sub≤ (conv-ge₁ (- a₂ , a₁) (a₁ * q₂ - a₂ * q₁) {∈L V} cx
    (λ {v} m → from-pos (eq< refl (ident a₁ a₂ q₁ q₂ (proj₁ v) (proj₂ v)) (h m)))))
  where
  ident : ∀ a₁ a₂ q₁ q₂ x₁ x₂ → a₁ * (x₂ - q₂) - a₂ * (x₁ - q₁) ≡ ((- a₂) * x₁ + a₁ * x₂) - (a₁ * q₂ - a₂ * q₁)
  ident = solve-∀

module _ {u c p₀ D U} (fall : All (λ e → dot u e ≤ 0ℚ) D) (rise : All (λ e → 0ℚ ≤ dot u e) U)
  (sD : AllPairs Sorted D) (sU : AllPairs Sorted U) (oU : AllPairs (UOrd u) U) (oD : AllPairs (DOrd u) D)
  (X : Cut u c p₀ D U) where
  open Cut X

  private
    M : List Vec
    M = D₃ ++ U₁

    walk-all : Walk p₀ (D₁ ++ ed ∷ (M ++ ed′ ∷ U₃)) p₀
    walk-all = walk-++ walk-pre (cons (walk-++ walk-mid (cons walk-post)))

    closed : add p₀ (sumV (D₁ ++ ed ∷ (M ++ ed′ ∷ U₃))) ≡ p₀
    closed = sym (walk-unique walk-all (walk-total p₀ (D₁ ++ ed ∷ (M ++ ed′ ∷ U₃))))

    q≡ : q ≡ add p₀ (sumV D₁)
    q≡ = walk-unique walk-pre (walk-total p₀ D₁)

    r≡ : r ≡ add p₀ (sumV (D₁ ++ ed ∷ M))
    r≡ = trans (walk-unique walk-mid (walk-total (add q ed) M))
           (trans (cong (λ z → add (add z ed) (sumV M)) q≡)
             (trans (sym (reassoc p₀ (sumV D₁) ed (sumV M))) (cong (add p₀) (sym (trans (sumV-++ D₁ (ed ∷ M)) refl)))))

    vert : ∀ {v} → v ∈ vertices p₀ (D ++ U) → v ∈ vertices p₀ (D₁ ++ ed ∷ (M ++ ed′ ∷ U₃))
    vert m = subst (λ E → _ ∈ vertices p₀ E) edges-eq m

    -- vertices lie to the left of the exit edge and of the entry edge
    left-ed : ∀ {v} → v ∈ vertices p₀ (D ++ U) → 0ℚ ≤ cross ed (diff v q)
    left-ed {v} m = subst (λ z → 0ℚ ≤ cross ed (diff v z)) (sym q≡)
      (left-of p₀ D₁ (M ++ ed′ ∷ U₃) (ed-cyclic fall rise sD sU oU X) closed (vert m))

    left-ed′ : ∀ {v} → v ∈ vertices p₀ (D ++ U) → 0ℚ ≤ cross ed′ (diff v r)
    left-ed′ {v} m = subst (λ z → 0ℚ ≤ cross ed′ (diff v z)) (sym r≡)
      (left-of p₀ (D₁ ++ ed ∷ M) U₃ (ed′-cyclic fall rise sD sU oD X) (subst (λ E → add p₀ (sumV E) ≡ p₀) (sym (++-assoc D₁ (ed ∷ M) (ed′ ∷ U₃))) closed)
        (subst (λ E → _ ∈ vertices p₀ E) (sym (++-assoc D₁ (ed ∷ M) (ed′ ∷ U₃))) (vert m)))

  left-hull′ : ∀ a q₀ → (∀ {v} → v ∈ vertices p₀ (D ++ U) → 0ℚ ≤ cross a (diff v q₀)) →
    ∀ {x} → Conv (∈L (vertices p₀ (D ++ U))) x → 0ℚ ≤ cross a (diff x q₀)
  left-hull′ a q₀ h cx = left-hull (vertices p₀ (D ++ U)) a q₀ h cx

  -- Theorem. A chord of points of the hull meets the line in conv {x₁, x₂}.
  chord-seg : ∀ {a b σ τ} → Conv (∈L (vertices p₀ (D ++ U))) a → Conv (∈L (vertices p₀ (D ++ U))) b →
    0ℚ ≤ σ → 0ℚ ≤ τ → σ + τ ≡ 1ℚ → dot u (add (scale σ a) (scale τ b)) ≡ c →
    ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × add (scale σ a) (scale τ b) ≡ add (scale α (x₁ X)) (scale β (x₂ X))
  chord-seg {a} {b} {σ} {τ} ca cb ns nt h line =
    between {u} {c} {x₁ X} {x₂ X} {add (scale σ a) (scale τ b)} (cut-norm-pos X) exit-line entry-line line lo hi
    where
    z : Point
    z = add (scale σ a) (scale τ b)
    lo : vd u (x₁ X) ≤ vd u z
    lo = exit-side u ed q t z (cut-norm-pos X) (exit-neg X) (trans line (sym exit-line))
           (left-comb ed q σ τ a b ns nt h (left-hull′ ed q left-ed ca) (left-hull′ ed q left-ed cb))
    hi : vd u z ≤ vd u (x₂ X)
    hi = entry-side u ed′ r s z (cut-norm-pos X) (entry-pos X) (trans line (sym entry-line))
           (left-comb ed′ r σ τ a b ns nt h (left-hull′ ed′ r left-ed′ ca) (left-hull′ ed′ r left-ed′ cb))

  -- The chord lies in the hull of the generators.
  chord-in-gen : ∀ {a b σ τ} → Conv (∈L (vertices p₀ (D ++ U))) a → Conv (∈L (vertices p₀ (D ++ U))) b →
    0ℚ ≤ σ → 0ℚ ≤ τ → σ + τ ≡ 1ℚ → dot u (add (scale σ a) (scale τ b)) ≡ c →
    Conv (Gen X) (add (scale σ a) (scale τ b))
  chord-in-gen ca cb ns nt h line = fin (chord-seg ca cb ns nt h line)
    where
    fin : ∀ {z} → (∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × z ≡ add (scale α (x₁ X)) (scale β (x₂ X))) →
      Conv (Gen X) z
    fin (α , β , nα , nβ , sum , eq) = subst (Conv (Gen X)) (sym eq)
      (conv-mix α β nα nβ sum (gen (inj₂ (inj₁ refl))) (gen (inj₂ (inj₂ refl))))
