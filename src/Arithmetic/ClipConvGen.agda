{-# OPTIONS --safe --without-K #-}
-- Clipping a hull by the half-plane c ≤ ⟨u,·⟩, stated in the calculus of
-- Arithmetic.ConvexCalculus.
--
-- Theorem `clip-gen`. Let W and G be sets of points such that Conv G contains
--   (i)  every p ∈ W with c ≤ ⟨u,p⟩, and
--   (ii) every z = λa + μb on the line ⟨u,z⟩ = c with a, b ∈ W,
--        ⟨u,a⟩ > c > ⟨u,b⟩, λ, μ ≥ 0, λ + μ = 1.
-- Then Conv W ∩ {c ≤ ⟨u,·⟩} ⊆ Conv G.
--
-- Proof. Arithmetic.ConvexClipTransport (Clip.Transport.clip-identity) writes
-- Conv W ∩ {f ≥ 0}, f = ⟨u,·⟩ − c, as Conv V₊, where V₊ is the part of W in the
-- half-plane together with the crossings κ((−f b)a + (f a)b), κ(f a − f b) = 1.
-- These crossings are of the form (ii). The two calculi have the same weighted
-- lists (`to`, `from`); Conv (Conv G) ⊆ Conv G finishes.
--
-- Theorem `conv-ge₁`. A convex combination of points with c ≤ ⟨u,·⟩ satisfies it.
module Arithmetic.ClipConvGen where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexClipPlanar using (QPlane; Form)
open import Arithmetic.ConvexClipTransport using (module Clip)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionBlend using (affine)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative; positive; negative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} x y = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative x}} b {{nonNegative y}}}}

  inv-nn : ∀ {d κ} → 0ℚ < d → κ * d ≡ 1ℚ → 0ℚ ≤ κ
  inv-nn {d} {κ} pd κd with Q.<-cmp κ 0ℚ
  ... | tri< κ<0 _ _ = ⊥-elim (Q.≤⇒≯ (Q.nonNegative⁻¹ 1ℚ) (subst (_< 0ℚ) κd
        (Q.negative⁻¹ (κ * d) {{Q.neg*pos⇒neg κ {{negative κ<0}} d {{positive pd}}}})))
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym eq)
  ... | tri> _ _ gt = Q.<⇒≤ gt

  subst≤ : ∀ {x y z t : ℚ} → x ≡ y → z ≡ t → x ≤ z → y ≤ t
  subst≤ refl refl k = k

  subst< : ∀ {x y z t : ℚ} → x ≡ y → z ≡ t → x < z → y < t
  subst< refl refl k = k

module _ (u : Vec) (c : ℚ) where
  private
    module K = Clip QPlane (Form (affine (proj₁ u) (proj₂ u) 0ℚ)) c
    module C = Calc QPlane

    to : ∀ {W} → List (C.Item W) → List (K.Item W)
    to [] = []
    to (C.item w nn p m ∷ r) = K.item w nn p m ∷ to r

    from : ∀ {W} → List (K.Item W) → List (C.Item W)
    from [] = []
    from (K.item w nn p m ∷ r) = C.item w nn p m ∷ from r

    to-⟦⟧ : ∀ {W} (ws : List (C.Item W)) → K.⟦ to ws ⟧ ≡ C.⟦ ws ⟧
    to-⟦⟧ [] = refl
    to-⟦⟧ (C.item w nn p m ∷ r) = cong (add (scale w p)) (to-⟦⟧ r)

    to-mass : ∀ {W} (ws : List (C.Item W)) → K.mass (to ws) ≡ C.mass ws
    to-mass [] = refl
    to-mass (C.item w nn p m ∷ r) = cong (w +_) (to-mass r)

    from-⟦⟧ : ∀ {W} (ws : List (K.Item W)) → C.⟦ from ws ⟧ ≡ K.⟦ ws ⟧
    from-⟦⟧ [] = refl
    from-⟦⟧ (K.item w nn p m ∷ r) = cong (add (scale w p)) (from-⟦⟧ r)

    from-mass : ∀ {W} (ws : List (K.Item W)) → C.mass (from ws) ≡ K.mass ws
    from-mass [] = refl
    from-mass (K.item w nn p m ∷ r) = cong (w +_) (from-mass r)

    from₁ : ∀ {V y} → K.Conv V y → C.Conv V y
    from₁ (vs , mv , ev) = from vs , trans (from-mass vs) mv , trans (from-⟦⟧ vs) ev

    ge-f : ∀ {a} → c ≤ a → 0ℚ ≤ a - c
    ge-f {a} h = subst (_≤ a - c) (Q.+-inverseʳ c) (Q.+-mono-≤ h (Q.≤-refl { - c }))

    shift : ∀ a c → (a - c) + c ≡ a
    shift = solve-∀

    f-ge : ∀ {a} → 0ℚ ≤ a - c → c ≤ a
    f-ge {a} h = subst≤ (Q.+-identityˡ c) (shift a c) (Q.+-mono-≤ h (Q.≤-refl {c}))

    f-gt : ∀ {a} → 0ℚ < a - c → c < a
    f-gt {a} h = subst< (Q.+-identityˡ c) (shift a c) (Q.+-mono-<-≤ h (Q.≤-refl {c}))

    f-lt : ∀ {a} → a - c < 0ℚ → a < c
    f-lt {a} h = subst< (shift a c) (Q.+-identityˡ c) (Q.+-mono-<-≤ h (Q.≤-refl {c}))

    cross-pt : ∀ κ A B a b → scale κ (add (scale (- B) a) (scale A b)) ≡ add (scale (κ * (- B)) a) (scale (κ * A) b)
    cross-pt κ A B (a₁ , a₂) (b₁ , b₂) = cong₂ _,_ (l κ A B a₁ b₁) (l κ A B a₂ b₂)
      where
      l : ∀ κ A B a b → κ * ((- B) * a + A * b) ≡ (κ * (- B)) * a + (κ * A) * b
      l = solve-∀

    on-line : ∀ κ a b → κ * ((dot u a - c) - (dot u b - c)) ≡ 1ℚ →
      dot u (add (scale (κ * (- (dot u b - c))) a) (scale (κ * (dot u a - c)) b)) ≡ c
    on-line κ (a₁ , a₂) (b₁ , b₂) κd =
      trans (l (proj₁ u) (proj₂ u) κ c a₁ a₂ b₁ b₂) (trans (cong (_* c) κd) (Q.*-identityˡ c))
      where
      l : ∀ u₁ u₂ κ c a₁ a₂ b₁ b₂ →
        u₁ * ((κ * (- ((u₁ * b₁ + u₂ * b₂) - c))) * a₁ + (κ * ((u₁ * a₁ + u₂ * a₂) - c)) * b₁)
        + u₂ * ((κ * (- ((u₁ * b₁ + u₂ * b₂) - c))) * a₂ + (κ * ((u₁ * a₁ + u₂ * a₂) - c)) * b₂)
        ≡ (κ * (((u₁ * a₁ + u₂ * a₂) - c) - ((u₁ * b₁ + u₂ * b₂) - c))) * c
      l = solve-∀

    sum1 : ∀ κ A B → κ * (A - B) ≡ 1ℚ → κ * (- B) + κ * A ≡ 1ℚ
    sum1 κ A B h = trans (l κ A B) h
      where
      l : ∀ κ A B → κ * (- B) + κ * A ≡ κ * (A - B)
      l = solve-∀

    dot-cons : ∀ w p r → dot u (add (scale w p) r) ≡ w * dot u p + dot u r
    dot-cons w (p₁ , p₂) (r₁ , r₂) = l (proj₁ u) (proj₂ u) w p₁ p₂ r₁ r₂
      where
      l : ∀ u₁ u₂ w p₁ p₂ r₁ r₂ →
        u₁ * (w * p₁ + r₁) + u₂ * (w * p₂ + r₂) ≡ w * (u₁ * p₁ + u₂ * p₂) + (u₁ * r₁ + u₂ * r₂)
      l = solve-∀

  -- A weighted list of points of the half-plane lies in it, with mass-weighted bound.
  conv-ge : ∀ {W} (ws : List (C.Item W)) → (∀ {p} → W p → c ≤ dot u p) →
    c * C.mass ws ≤ dot u (C.⟦ ws ⟧)
  conv-ge [] h = Q.≤-reflexive (trans (Q.*-zeroʳ c) (sym (z (proj₁ u) (proj₂ u))))
    where
    z : ∀ u₁ u₂ → u₁ * 0ℚ + u₂ * 0ℚ ≡ 0ℚ
    z = solve-∀
  conv-ge (C.item w nn p m ∷ r) h =
    subst≤ (sym (Q.*-distribˡ-+ c w (C.mass r))) (sym (dot-cons w p C.⟦ r ⟧))
      (Q.+-mono-≤ (subst (c * w ≤_) (Q.*-comm (dot u p) w) (Q.*-monoʳ-≤-nonNeg w {{nonNegative nn}} (h m))) (conv-ge r h))

  conv-ge₁ : ∀ {W x} → C.Conv W x → (∀ {p} → W p → c ≤ dot u p) → c ≤ dot u x
  conv-ge₁ (ws , m , refl) h = subst (_≤ _) (trans (cong (c *_) m) (Q.*-identityʳ c)) (conv-ge ws h)

  -- Theorem. Clipping a hull.
  clip-gen : ∀ {W G : Point → Set} →
    (∀ {p} → W p → c ≤ dot u p → C.Conv G p) →
    (∀ {a b s t} → W a → W b → c < dot u a → dot u b < c → 0ℚ ≤ s → 0ℚ ≤ t → s + t ≡ 1ℚ →
       dot u (add (scale s a) (scale t b)) ≡ c → C.Conv G (add (scale s a) (scale t b))) →
    ∀ {x} → C.Conv W x → c ≤ dot u x → C.Conv G x
  clip-gen {W} {G} gen-in cross-in {x} (ws , m , e) ge =
    C.conv-idem (C.conv-mono step (from₁ (K.Transport.clip-identity W
      ((to ws , trans (to-mass ws) m , trans (to-⟦⟧ ws) e) , ge-f ge))))
    where
    step : ∀ {p} → K.Transport.V₊ W p → C.Conv G p
    step {p} (inj₁ (mw , pos)) = gen-in mw (f-ge pos)
    step (inj₂ (a , b , wa , wb , pa , nb , κ , κd , refl)) = go a b wa wb pa nb κ κd
      where
      go : ∀ a b → W a → W b → 0ℚ < dot u a - c → dot u b - c < 0ℚ → ∀ κ →
        κ * ((dot u a - c) - (dot u b - c)) ≡ 1ℚ →
        C.Conv G (scale κ (add (scale (- (dot u b - c)) a) (scale (dot u a - c) b)))
      go a b wa wb pa nb κ κd =
        subst (C.Conv G) (sym (cross-pt κ (dot u a - c) (dot u b - c) a b))
          (cross-in wa wb (f-gt pa) (f-lt nb) (nn* κ≥ (Q.<⇒≤ (Q.neg-antimono-< nb))) (nn* κ≥ (Q.<⇒≤ pa))
            (sum1 κ (dot u a - c) (dot u b - c) κd) (on-line κ a b κd))
        where
        κ≥ : 0ℚ ≤ κ
        κ≥ = inv-nn (Q.+-mono-≤-< (Q.<⇒≤ pa) (Q.neg-antimono-< nb)) κd
