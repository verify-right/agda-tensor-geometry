{-# OPTIONS --safe --without-K #-}
-- The planar clipped hull from the proportional-transport identity.
--
-- Arithmetic.CutGeometryClipping proves  Upper f (Hull V) ⊆ Hull Gen⁺  for
-- the inductive binary-mix hull `Hull` over Point = ℚ × ℚ.  Arithmetic.
-- ConvexClipTransport proves the same identity for weighted lists over any
-- ℚ-module.  This module connects the two:
--
--   * Point = ℚ × ℚ is a ℚ-module (`QPlane`) and an affine form is a linear
--     form plus a constant (`Form`);
--   * `hull→conv` and `conv→hull` convert between the binary-mix hull and
--     weighted lists (the latter by normalisation, with a zero-mass case);
--   * `Cut.cut` agrees with the crossing κ·(−f v · u + f u · v),
--     κ = 1/(f u − f v) (`cross-bridge`), so `Gen⁺` and the transport
--     generators V₊ coincide (`gen⁺→V₊`, `V₊→gen⁺`);
--   * `clip-planar` restates the planar `clip` and derives it from the
--     transport identity.
module Arithmetic.ConvexClipPlanar where

open import Arithmetic.ConvexClipTransport
open import Arithmetic.ConvexSplit using (Point; Split; parts; add; scale; module Blend)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Arithmetic.CutGeometry using (Hull; gen; mix; Upper)
open import Arithmetic.CutGeometryClip using (Gen⁺)
import Arithmetic.CutGeometryClip as Old
open import Arithmetic.CutIntersection using (module Cut)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_;
  nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Unit.Base using (tt)

------------------------------------------------------------------------
-- ℚ² as a module, affine forms as linear forms

private
  pt≡ : ∀ {a b c d : ℚ} → a ≡ c → b ≡ d → (a , b) ≡ (c , d)
  pt≡ = cong₂ _,_

  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} x y = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative x}} b {{nonNegative y}}}}

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

  0<1 : 0ℚ < 1ℚ
  0<1 = toWitness {a? = 0ℚ Q.<? 1ℚ} tt

  -- an inverse of a positive number
  inv : ∀ {d} → 0ℚ < d → Σ ℚ λ κ → κ * d ≡ 1ℚ × 0ℚ ≤ κ
  inv {d} pd = (1/ d) {{nz}} , Q.*-inverseˡ d {{nz}} ,
    Q.nonNegative⁻¹ ((1/ d) {{nz}}) {{Q.pos⇒nonNeg ((1/ d) {{nz}}) {{Q.1/pos⇒pos d {{positive pd}}}}}}
    where nz = Q.pos⇒nonZero d {{positive pd}}

QPlane : QModule
QPlane = record
  { P = Point ; 𝟎 = 0ℚ , 0ℚ ; _⊕_ = add ; _⊙_ = scale
  ; ⊕-assoc = λ { (a , b) (c , d) (e , g) → pt≡ (Q.+-assoc a c e) (Q.+-assoc b d g) }
  ; ⊕-comm = λ { (a , b) (c , d) → pt≡ (Q.+-comm a c) (Q.+-comm b d) }
  ; ⊕-identityˡ = λ { (a , b) → pt≡ (Q.+-identityˡ a) (Q.+-identityˡ b) }
  ; ⊙-zero = λ { (a , b) → pt≡ (Q.*-zeroˡ a) (Q.*-zeroˡ b) }
  ; ⊙-one = λ { (a , b) → pt≡ (Q.*-identityˡ a) (Q.*-identityˡ b) }
  ; ⊙-assoc = λ s t → λ { (a , b) → pt≡ (Q.*-assoc s t a) (Q.*-assoc s t b) }
  ; ⊙-distribʳ = λ s t → λ { (a , b) → pt≡ (Q.*-distribʳ-+ a s t) (Q.*-distribʳ-+ b s t) }
  ; ⊙-distribˡ = λ s → λ { (a , b) (c , d) → pt≡ (Q.*-distribˡ-+ s a c) (Q.*-distribˡ-+ s b d) } }

-- the linear part (x , y) ↦ cx·x + cy·y of an affine form
Form : AffineForm → Linear QPlane
Form (affine cx cy c0) = record
  { ℓ = λ { (x , y) → cx * x + cy * y }
  ; ℓ-⊕ = λ { (a , b) (c , d) → lin cx cy a b c d }
  ; ℓ-⊙ = λ s → λ { (a , b) → hom cx cy s a b }
  ; ℓ-𝟎 = trans (cong₂ _+_ (Q.*-zeroʳ cx) (Q.*-zeroʳ cy)) (Q.+-identityˡ 0ℚ) }
  where
  lin : ∀ cx cy a b c d → cx * (a + c) + cy * (b + d) ≡ (cx * a + cy * b) + (cx * c + cy * d)
  lin = solve-∀
  hom : ∀ cx cy s a b → cx * (s * a) + cy * (s * b) ≡ s * (cx * a + cy * b)
  hom = solve-∀

------------------------------------------------------------------------

module Planar (φ : AffineForm) where
  private ef = AffineForm.eval φ
  open Clip QPlane (Form φ) (- AffineForm.c0 φ)
  open QModule QPlane
  open Item

  -- the transport form is the evaluation of φ
  f≡ef : ∀ x → f x ≡ ef x
  f≡ef (x , y) = alg (AffineForm.cx φ) (AffineForm.cy φ) (AffineForm.c0 φ) x y
    where alg : ∀ cx cy c0 x y → (cx * x + cy * y) - (- c0) ≡ cx * x + cy * y + c0
          alg = solve-∀

  ---------------------------------------------------------------------
  -- Hull → Conv

  scaleItems : ∀ {W} (s : ℚ) → 0ℚ ≤ s → List (Item W) → List (Item W)
  scaleItems s s≥ [] = []
  scaleItems s s≥ (item w nn p m ∷ r) = item (s * w) (nn* s≥ nn) p m ∷ scaleItems s s≥ r

  ⟦scale⟧ : ∀ {W} s (s≥ : 0ℚ ≤ s) (ws : List (Item W)) → ⟦ scaleItems s s≥ ws ⟧ ≡ s ⊙ ⟦ ws ⟧
  ⟦scale⟧ s s≥ [] = sym (⊙-𝟎 s)
  ⟦scale⟧ s s≥ (item w nn p m ∷ r) =
    trans (cong₂ _⊕_ (⊙-assoc s w p) (⟦scale⟧ s s≥ r)) (sym (⊙-distribˡ s _ _))

  mass-scale : ∀ {W} s (s≥ : 0ℚ ≤ s) (ws : List (Item W)) → mass (scaleItems s s≥ ws) ≡ s * mass ws
  mass-scale s s≥ [] = sym (Q.*-zeroʳ s)
  mass-scale s s≥ (item w nn p m ∷ r) = trans (cong (s * w +_) (mass-scale s s≥ r)) (sym (Q.*-distribˡ-+ s w _))

  hull→conv : ∀ {V x} → Hull V x → Conv V x
  hull→conv {V} (gen {p} v) = item 1ℚ (Q.<⇒≤ 0<1) p v ∷ [] ,
    Q.+-identityʳ 1ℚ , trans (⊕-comm (1ℚ ⊙ p) 𝟎) (trans (⊕-identityˡ (1ℚ ⊙ p)) (⊙-one p))
  hull→conv (mix s {p} {q} hp hq) with hull→conv hp | hull→conv hq
  ... | ws1 , m1 , c1 | ws2 , m2 , c2 =
    scaleItems u left⁺ ws1 ++ scaleItems v right⁺ ws2 ,
    trans (mass++ (scaleItems u left⁺ ws1) (scaleItems v right⁺ ws2))
      (trans (cong₂ _+_ (mass-scale u left⁺ ws1) (mass-scale v right⁺ ws2))
        (trans (cong₂ (λ a b → u * a + v * b) m1 m2)
          (trans (cong₂ _+_ (Q.*-identityʳ u) (Q.*-identityʳ v)) unit))) ,
    trans (⟦++⟧ (scaleItems u left⁺ ws1) (scaleItems v right⁺ ws2))
      (cong₂ _⊕_ (trans (⟦scale⟧ u left⁺ ws1) (cong (u ⊙_) c1))
                 (trans (⟦scale⟧ v right⁺ ws2) (cong (v ⊙_) c2)))
    where open Split s

  ---------------------------------------------------------------------
  -- Conv → Hull, by normalisation

  mass-nn : ∀ {W} (ws : List (Item W)) → 0ℚ ≤ mass ws
  mass-nn [] = Q.≤-refl
  mass-nn (i ∷ r) = nn+ (nn i) (mass-nn r)

  -- nonnegative weights of total mass 0 give the zero combination
  massless : ∀ {W} (ws : List (Item W)) → mass ws ≡ 0ℚ → ⟦ ws ⟧ ≡ 𝟎
  massless [] _ = refl
  massless (i ∷ r) e = trans (cong₂ _⊕_ (trans (cong (λ t → t ⊙ pt i) w0) (⊙-zero (pt i))) (massless r r0)) (⊕-identityˡ 𝟎)
    where
    w0 : w i ≡ 0ℚ
    w0 = Q.≤-antisym (Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ _)))
           (Q.+-monoʳ-≤ (w i) (mass-nn r))) (Q.≤-reflexive e)) (nn i)
    r0 : mass r ≡ 0ℚ
    r0 = Q.≤-antisym (Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ _)))
           (Q.+-monoˡ-≤ (mass r) (nn i))) (Q.≤-reflexive e)) (mass-nn r)

  private
    -- coordinates of  r·(w·p + c)  when r·(w + m′) = 1 and r′·m′ = 1
    mixco : ∀ r r′ w m′ a c → r′ * m′ ≡ 1ℚ →
      r * (w * a + c) ≡ (r * w) * a + (r * m′) * (r′ * c)
    mixco r r′ w m′ a c h = trans (alg r w a c)
      (cong (λ t → (r * w) * a + t) (sym (trans (alg2 r m′ r′ c) (trans (cong (λ t → r * (t * c)) (Q.*-comm m′ r′ ))
         (trans (cong (λ t → r * (t * c)) h) (cong (r *_) (Q.*-identityˡ c)))))))
      where
      alg : ∀ r w a c → r * (w * a + c) ≡ (r * w) * a + r * c
      alg = solve-∀
      alg2 : ∀ r m′ r′ c → (r * m′) * (r′ * c) ≡ r * ((m′ * r′) * c)
      alg2 = solve-∀

    unit-ok : ∀ r w m′ → r * (w + m′) ≡ 1ℚ → (r * w) + (r * m′) ≡ 1ℚ
    unit-ok r w m′ h = trans (sym (Q.*-distribˡ-+ r w m′)) h

    left-ok : ∀ r w m′ → r * (w + m′) ≡ 1ℚ → (w + m′) * (r * w) ≡ w
    left-ok r w m′ h = trans (alg r (w + m′) w) (trans (cong (_* w) h) (Q.*-identityˡ w))
      where alg : ∀ r t w → t * (r * w) ≡ (r * t) * w
            alg = solve-∀

    right-ok : ∀ r w m′ → r * (w + m′) ≡ 1ℚ → (w + m′) * (r * m′) ≡ m′
    right-ok r w m′ h = trans (alg r (w + m′) m′) (trans (cong (_* m′) h) (Q.*-identityˡ m′))
      where alg : ∀ r t w → t * (r * w) ≡ (r * t) * w
            alg = solve-∀

  -- r·⟦ws⟧ is in the hull when r·mass ws = 1
  normalise : ∀ {V} (ws : List (Item V)) (r m : ℚ) → 0ℚ ≤ r → mass ws ≡ m → r * m ≡ 1ℚ → Hull V (r ⊙ ⟦ ws ⟧)
  normalise [] r m r≥ refl h = ⊥-elim (Q.<-irrefl (sym (trans (sym h) (Q.*-zeroʳ r))) 0<1)
  normalise {V} (item w nn p mem ∷ rest) r m r≥ refl h with Q.<-cmp 0ℚ (mass rest)
  ... | tri> _ _ n = ⊥-elim (Q.≤⇒≯ (mass-nn rest) n)
  ... | tri≈ _ e _ = subst (Hull V) (sym eq) (gen mem)
    where
    z : ⟦ rest ⟧ ≡ 𝟎
    z = massless rest (sym e)
    rw : r * w ≡ 1ℚ
    rw = trans (cong (r *_) (trans (sym (Q.+-identityʳ w)) (cong (w +_) e))) h
    eq : r ⊙ (w ⊙ p ⊕ ⟦ rest ⟧) ≡ p
    eq rewrite z = pt≡ (trans (cong (r *_) (Q.+-identityʳ _)) (trans (sym (Q.*-assoc r w (proj₁ p))) (trans (cong (λ t → t * proj₁ p) rw) (Q.*-identityˡ _))))
                       (trans (cong (r *_) (Q.+-identityʳ _)) (trans (sym (Q.*-assoc r w (proj₂ p))) (trans (cong (λ t → t * proj₂ p) rw) (Q.*-identityˡ _))))
  ... | tri< 0<m′ _ _ with inv 0<m′
  ...   | r′ , r′m′ , r′≥ = subst (Hull V) (sym eq) (mix s (gen mem) (normalise rest r′ (mass rest) r′≥ refl r′m′))
    where
    s : Split w (mass rest)
    s = parts (r * w) (r * mass rest)
          (nn* r≥ nn) (nn* r≥ (mass-nn rest))
          (unit-ok r w (mass rest) h) (left-ok r w (mass rest) h) (right-ok r w (mass rest) h)
    eq : r ⊙ (w ⊙ p ⊕ ⟦ rest ⟧) ≡ Blend.mix s p (r′ ⊙ ⟦ rest ⟧)
    eq = pt≡ (mixco r r′ w (mass rest) (proj₁ p) (proj₁ ⟦ rest ⟧) r′m′)
             (mixco r r′ w (mass rest) (proj₂ p) (proj₂ ⟦ rest ⟧) r′m′)

  conv→hull : ∀ {V x} → Conv V x → Hull V x
  conv→hull {V} (ws , m1 , refl) =
    subst (Hull V) (⊙-one ⟦ ws ⟧) (normalise ws 1ℚ 1ℚ (Q.<⇒≤ 0<1) m1 (Q.*-identityˡ 1ℚ))

  ---------------------------------------------------------------------
  -- Cut.cut is the κ-crossing

  private
    uκ : ∀ κ a b U → κ * (a + b) ≡ 1ℚ → (a + b) * U ≡ a → U ≡ κ * a
    uκ κ a b U h l = trans (sym (Q.*-identityˡ U)) (trans (cong (λ t → t * U) (sym h))
      (trans (Q.*-assoc κ (a + b) U) (cong (κ *_) l)))

    gap-sym : ∀ a b → a - b ≡ (- b) + a
    gap-sym = solve-∀

    co : ∀ κ a b x z → κ * (a * x + b * z) ≡ (κ * a) * x + (κ * b) * z
    co = solve-∀

  cross-bridge : ∀ {u v} (pu : 0ℚ < ef u) (nv : ef v < 0ℚ) κ → κ * (ef u - ef v) ≡ 1ℚ →
    κ ⊙ ((- ef v) ⊙ u ⊕ ef u ⊙ v) ≡ Cut.cut φ {u} {v} pu nv
  cross-bridge {u} {v} pu nv κ κd = pt≡
    (trans (co κ (- ef v) (ef u) (proj₁ u) (proj₁ v))
      (cong₂ (λ U V → U * proj₁ u + V * proj₁ v) (sym Uκ) (sym Vκ)))
    (trans (co κ (- ef v) (ef u) (proj₂ u) (proj₂ v))
      (cong₂ (λ U V → U * proj₂ u + V * proj₂ v) (sym Uκ) (sym Vκ)))
    where
    module S = Split (Cut.s φ {u} {v} pu nv)
    κd′ : κ * ((- ef v) + ef u) ≡ 1ℚ
    κd′ = trans (cong (κ *_) (sym (gap-sym (ef u) (ef v)))) κd
    Uκ : S.u ≡ κ * (- ef v)
    Uκ = uκ κ (- ef v) (ef u) S.u κd′ S.left-mass
    Vκ : S.v ≡ κ * ef u
    Vκ = uκ κ (ef u) (- ef v) S.v (trans (cong (κ *_) (Q.+-comm (ef u) (- ef v))) κd′)
      (trans (cong (λ t → t * S.v) (Q.+-comm (ef u) (- ef v))) S.right-mass)

  ---------------------------------------------------------------------
  -- The generators V₊ and Gen⁺ coincide

  module Bridge (V′ : List Point) where
    open Transport (_∈ V′)

    gen⁺→V₊ : ∀ {x} → Gen⁺ φ V′ x → V₊ x
    gen⁺→V₊ (inj₁ (m , p)) = inj₁ (m , subst (0ℚ ≤_) (sym (f≡ef _)) p)
    gen⁺→V₊ (inj₂ (u , v , mu , mv , p , q , refl)) with inv (gapq p q)
      where
      gapq : ∀ {u v} → 0ℚ < ef u → ef v < 0ℚ → 0ℚ < ef u - ef v
      gapq {u} {v} pu nv = Q.+-mono-≤-< (Q.<⇒≤ pu) (Q.neg-antimono-< nv)
    ... | κ , κd , _ = inj₂ (u , v , mu , mv , subst (0ℚ <_) (sym (f≡ef u)) p , subst (_< 0ℚ) (sym (f≡ef v)) q ,
          κ , trans (cong₂ (λ a b → κ * (a - b)) (f≡ef u) (f≡ef v)) κd ,
          trans (sym (cross-bridge p q κ κd)) (cong₂ (λ a b → κ ⊙ ((- b) ⊙ u ⊕ a ⊙ v)) (sym (f≡ef u)) (sym (f≡ef v))))

    V₊→gen⁺ : ∀ {x} → V₊ x → Gen⁺ φ V′ x
    V₊→gen⁺ (inj₁ (m , p)) = inj₁ (m , subst (0ℚ ≤_) (f≡ef _) p)
    V₊→gen⁺ (inj₂ (u , v , mu , mv , p , q , κ , κd , e)) = inj₂ (u , v , mu , mv , p′ , q′ ,
      trans e (trans (cong₂ (λ a b → κ ⊙ ((- b) ⊙ u ⊕ a ⊙ v)) (f≡ef u) (f≡ef v)) (cross-bridge p′ q′ κ κd′)))
      where
      p′ = subst (0ℚ <_) (f≡ef u) p
      q′ = subst (_< 0ℚ) (f≡ef v) q
      κd′ : κ * (ef u - ef v) ≡ 1ℚ
      κd′ = trans (cong₂ (λ a b → κ * (a - b)) (sym (f≡ef u)) (sym (f≡ef v))) κd

  ---------------------------------------------------------------------
  -- The planar clip identity as a corollary

  hull-map : ∀ {V W : Point → Set} → (∀ {g} → V g → W g) → ∀ {x} → Hull V x → Hull W x
  hull-map ψ (gen v) = gen (ψ v)
  hull-map ψ (mix s hp hq) = mix s (hull-map ψ hp) (hull-map ψ hq)

  -- Same statement as Arithmetic.CutGeometryClipping.clip.
  clip-planar : ∀ (V′ : List Point) {x} → Upper φ (Hull (_∈ V′)) x → Hull (Gen⁺ φ V′) x
  clip-planar V′ (hx , 0≤fx) =
    hull-map V₊→gen⁺ (conv→hull (clip-identity (hull→conv hx , subst (0ℚ ≤_) (sym (f≡ef _)) 0≤fx)))
    where open Bridge V′
          open Transport (_∈ V′)
