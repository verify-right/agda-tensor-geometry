{-# OPTIONS --safe --without-K #-}
-- Convex position makes the values ⟨M,·⟩ around the polygon rise once and fall once.
--
-- Sites p₀ … pₙ are in strictly convex position, counterclockwise, when
-- cross (q − p) (r − p) > 0 for every triple p, q, r in list order (`Convex`).
-- This is invariant under cyclic rotation (`rotate`).
--
-- Four points q₁ q₂ q₃ q₄ in convex position satisfy the affine relation
--   [q₂q₃q₄] q₁ + [q₁q₂q₄] q₃ = [q₁q₃q₄] q₂ + [q₁q₂q₃] q₄ ,   [pqr] = cross (q−p) (r−p) ,
-- with positive coefficients and [q₂q₃q₄] + [q₁q₂q₄] = [q₁q₃q₄] + [q₁q₂q₃] (the diagonals
-- q₁q₃ and q₂q₄ meet). Applying a linear functional ⟨M,·⟩ gives
--
--   `no-valley`   ¬ (⟨M,q₁⟩ ≤ ⟨M,q₃⟩ ≤ ⟨M,q₂⟩ ∧ ⟨M,q₃⟩ < ⟨M,q₄⟩).
--
-- Theorem `convex-unimodal`. If the walk a, x, z₁, …, zₖ is in convex position and
-- ⟨M,a⟩ is minimal, then zs ++ [a] = U ++ D with Asc x U, Desc (last x U) D and
-- last (last x U) D ≡ a. No genericity of M is needed: the chains are weak.
-- After a descent step y → z every later value is ≤ ⟨M,z⟩ (`after-descent`), by
-- `no-valley` for a, y, z, l.
module Arithmetic.CroftonConvexUnimodal where

open import Arithmetic.CroftonChains using (last; Asc; Desc)
open import Arithmetic.CroftonSectors using (_⊟_)
open import Arithmetic.ProjectionChain using (Vec; dot; cross)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AP
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _+_; _-_; _*_; -_; nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

----------------------------------------------------------------
-- Convex position

Ccw : Vec → Vec → Vec → Set
Ccw p q r = 0ℚ < cross (q ⊟ p) (r ⊟ p)

Fan : Vec → List Vec → Set
Fan p []       = ⊤
Fan p (q ∷ rs) = All (Ccw p q) rs × Fan p rs

Convex : List Vec → Set
Convex []       = ⊤
Convex (p ∷ ps) = Fan p ps × Convex ps

ccw-cyc : ∀ p q r → Ccw p q r → Ccw q r p
ccw-cyc (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) = subst (0ℚ <_) (s p₁ p₂ q₁ q₂ r₁ r₂)
  where
  s : ∀ p₁ p₂ q₁ q₂ r₁ r₂ → (q₁ - p₁) * (r₂ - p₂) - (q₂ - p₂) * (r₁ - p₁)
                          ≡ (r₁ - q₁) * (p₂ - q₂) - (r₂ - q₂) * (p₁ - q₁)
  s = solve-∀

private
  fan-snoc : ∀ p q qs → Fan q qs → All (Ccw p q) qs → Fan q (qs ++ p ∷ [])
  fan-snoc p q []       _            _                  = [] , tt
  fan-snoc p q (r ∷ rs) (a , f) (c ∷ cs) =
    AP.++⁺ a (ccw-cyc p q r c ∷ []) , fan-snoc p q rs f cs

  snoc-convex : ∀ p ps → Fan p ps → Convex ps → Convex (ps ++ p ∷ [])
  snoc-convex p []       _            _        = tt , tt
  snoc-convex p (q ∷ qs) (c , fp) (fq , cs) =
    fan-snoc p q qs fq c , snoc-convex p qs fp cs

-- Moving the first site to the end keeps convex position.
rotate₁ : ∀ p ps → Convex (p ∷ ps) → Convex (ps ++ p ∷ [])
rotate₁ p ps (f , c) = snoc-convex p ps f c

rotate : ∀ X Z → Convex (X ++ Z) → Convex (Z ++ X)
rotate []       Z c = subst Convex (sym (LP.++-identityʳ Z)) c
rotate (p ∷ X) Z c =
  subst Convex (LP.++-assoc Z (p ∷ []) X)
    (rotate X (Z ++ p ∷ []) (subst Convex (LP.++-assoc X Z (p ∷ [])) (rotate₁ p (X ++ Z) c)))

-- Forgetting the second site.
drop₁ : ∀ a x ys → Convex (a ∷ x ∷ ys) → Convex (a ∷ ys)
drop₁ a x ys ((_ , fa) , (_ , cs)) = fa , cs

----------------------------------------------------------------
-- Four points

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  pos* : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  pos* {a} {b} ha hb = Q.positive⁻¹ (a * b) {{Q.pos*pos⇒pos a {{positive ha}} b {{positive hb}}}}

  0<+≤ : ∀ {a b} → 0ℚ < a → 0ℚ ≤ b → 0ℚ < a + b
  0<+≤ {a} {b} ha hb = Q.<-≤-trans ha (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a))) (Q.+-monoʳ-≤ a hb))

  0<≤+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ < b → 0ℚ < a + b
  0<≤+ {a} {b} ha hb = Q.<-≤-trans hb (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ b))) (Q.+-monoˡ-≤ b ha))

  0≤d : ∀ {a b} → a ≤ b → 0ℚ ≤ b - a
  0≤d {a} {b} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ a))) (Q.+-monoˡ-≤ (- a) h)

  0<d : ∀ {a b} → a < b → 0ℚ < b - a
  0<d {a} {b} h = subst (_< b - a) (Q.+-inverseʳ a) (Q.+-monoˡ-< (- a) h)

  -- the affine relation of four points, applied to the functional ⟨m,·⟩
  quad-zero : ∀ m q₁ q₂ q₃ q₄ →
    cross (q₃ ⊟ q₁) (q₄ ⊟ q₁) * (dot m q₂ - dot m q₃)
    + cross (q₂ ⊟ q₁) (q₃ ⊟ q₁) * (dot m q₄ - dot m q₃)
    + cross (q₃ ⊟ q₂) (q₄ ⊟ q₂) * (dot m q₃ - dot m q₁) ≡ 0ℚ
  quad-zero (m₁ , m₂) (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) (d₁ , d₂) = go m₁ m₂ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
    where
    go : ∀ m₁ m₂ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ →
      ((c₁ - a₁) * (d₂ - a₂) - (c₂ - a₂) * (d₁ - a₁)) * ((m₁ * b₁ + m₂ * b₂) - (m₁ * c₁ + m₂ * c₂))
      + ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁)) * ((m₁ * d₁ + m₂ * d₂) - (m₁ * c₁ + m₂ * c₂))
      + ((c₁ - b₁) * (d₂ - b₂) - (c₂ - b₂) * (d₁ - b₁)) * ((m₁ * c₁ + m₂ * c₂) - (m₁ * a₁ + m₂ * a₂)) ≡ 0ℚ
    go = solve-∀

-- In convex position q₁ q₂ q₃ q₄ the value at q₃ cannot lie between q₁ and q₂ and below q₄:
-- the diagonals q₁q₃ and q₂q₄ meet.
no-valley : ∀ m q₁ q₂ q₃ q₄ → Ccw q₁ q₃ q₄ → Ccw q₁ q₂ q₃ → Ccw q₂ q₃ q₄ →
  dot m q₁ ≤ dot m q₃ → dot m q₃ ≤ dot m q₂ → dot m q₃ < dot m q₄ → ⊥
no-valley m q₁ q₂ q₃ q₄ c134 c123 c234 h13 h32 h34 =
  Q.<-irrefl (sym z) pos
  where
  z = quad-zero m q₁ q₂ q₃ q₄
  t₁ = nn* (Q.<⇒≤ c134) (0≤d h32)
  t₂ = pos* c123 (0<d h34)
  t₃ = nn* (Q.<⇒≤ c234) (0≤d h13)
  pos = 0<+≤ (0<≤+ t₁ t₂) t₃

----------------------------------------------------------------
-- Unimodality

-- After a descent y → z from a minimal site a, all later values are ≤ ⟨M,z⟩.
after-descent : ∀ M a y z zs → Convex (a ∷ y ∷ z ∷ zs) → dot M a ≤ dot M z → dot M z ≤ dot M y →
  All (λ l → dot M l ≤ dot M z) zs
after-descent M a y z zs ((ayz ∷ _ , azs , _) , (yzs , _) , _) az zy = go zs ayz azs yzs
  where
  go : ∀ ls → Ccw a y z → All (Ccw a z) ls → All (Ccw y z) ls → All (λ l → dot M l ≤ dot M z) ls
  go []       _   []         []         = []
  go (l ∷ ls) ayz (azl ∷ as) (yzl ∷ ys) = step (Q.<-cmp (dot M z) (dot M l)) ∷ go ls ayz as ys
    where
    step : _ → dot M l ≤ dot M z
    step (tri< zl _ _) = ⊥-elim (no-valley M a y z l azl ayz yzl az zy zl)
    step (tri≈ _ e _)  = Q.≤-reflexive (sym e)
    step (tri> _ _ lz) = Q.<⇒≤ lz

last-snoc : ∀ x ys a → last x (ys ++ a ∷ []) ≡ a
last-snoc x []       a = refl
last-snoc x (y ∷ ys) a = last-snoc y ys a

-- Once descending, the walk keeps descending down to a.
desc-rest : ∀ M a z zs → Convex (a ∷ z ∷ zs) → All (λ v → dot M a ≤ dot M v) (z ∷ zs) →
  All (λ l → dot M l ≤ dot M z) zs → Desc M z (zs ++ a ∷ [])
desc-rest M a z []        c (az ∷ _)    _        = az , tt
desc-rest M a z (w ∷ zs) c (_ ∷ amin) (h ∷ hs) =
  h , desc-rest M a w zs (drop₁ a z (w ∷ zs) c) amin
        (after-descent M a z w zs c (headAll amin) h)
  where
  headAll : ∀ {P : Vec → Set} {u us} → All P (u ∷ us) → P u
  headAll (p ∷ _) = p

-- Theorem. A closed convex walk from a minimal site rises, then falls back to a.
convex-unimodal : ∀ M a x zs → Convex (a ∷ x ∷ zs) → All (λ v → dot M a ≤ dot M v) (x ∷ zs) →
  Σ (List Vec) λ U → Σ (List Vec) λ D →
    (zs ++ a ∷ [] ≡ U ++ D) × Asc M x U × Desc M (last x U) D × (last (last x U) D ≡ a)
convex-unimodal M a x []       c (ax ∷ _)     = [] , a ∷ [] , refl , tt , (ax , tt) , refl
convex-unimodal M a x (z ∷ zs) c (ax ∷ amin) = go (Q.≤-total (dot M x) (dot M z))
  where
  go : dot M x ≤ dot M z ⊎ dot M z ≤ dot M x → _
  go (inj₁ h) with convex-unimodal M a z zs (drop₁ a x (z ∷ zs) c) amin
  ... | U , D , eq , asc , desc , lst = z ∷ U , D , cong (z ∷_) eq , (h , asc) , desc , lst
  go (inj₂ h) = [] , z ∷ zs ++ a ∷ [] , refl , tt , (h , desc-rest M a z zs (drop₁ a x (z ∷ zs) c) amin
      (after-descent M a x z zs c (headAll amin) h)) , last-snoc x (z ∷ zs) a
    where
    headAll : ∀ {P : Vec → Set} {u us} → All P (u ∷ us) → P u
    headAll (p ∷ _) = p
