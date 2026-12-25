{-# OPTIONS --safe --without-K #-}
-- Angular sectors for the finite Crofton price of rational planar sites.
--
-- Sites are points of ℚ². A direction u ∈ S¹ orders the sites by ⟨u,p⟩. This
-- order changes only when u crosses the line perpendicular to a pair
-- difference e = p − q ≠ 0. The rays ±J e (J = quarter turn), together with the
-- coordinate axes ±(1,0), ±(0,1), cut the circle into finitely many sectors.
--
-- Exports
--   rays      : List Vec → List Vec           sorted, merged, counterclockwise,
--                                             starting at (1,0)
--   sectors   : List Vec → List (Vec × Vec)   consecutive rays (A , B)
--   interior  : Vec × Vec → Vec               A + B, an interior ray (A,B not antiparallel)
--   orderOn   : Vec → List Vec → List Vec     sites sorted by ⟨m,·⟩
--   Compat A B e                              e does not change sign inside the sector
--   fixed-order  : Compat A B e → 0 < ⟨A+B,e⟩ → 0 < s → 0 < t → 0 < ⟨sA+tB,e⟩
--   tie⇒equal    : Compat A B e → cross A B ≠ 0 → ⟨A+B,e⟩ = 0 → e = 0
--
-- Only products and signs of rationals enter: no angle and no square root.
-- Rays are sorted in the upper half plane by the sign of `cross`
-- (transitive on `Upper`, Arithmetic.AngularOrder); the lower half is the
-- antipodal copy.
--
-- Not proved here: every sector of `sectors sites` is `Compat` with each
-- nonzero pair difference (completeness of the enumeration); `rays` is sorted
-- in the sense of `Sorted`.
module Arithmetic.CroftonSectors where

open import Arithmetic.ProjectionChain using (Vec; cross; dot; neg; Upper)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; foldr)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Data.Rational.Base
open import Data.Rational.Base using (1/_; ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; ∣_∣; nonNegative; positive; negative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (⌊_⌋; Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

------------------------------------------------------------------------
-- Vectors

J : Vec → Vec
J (x , y) = - y , x

_⊞_ _⊟_ : Vec → Vec → Vec
(a , b) ⊞ (c , d) = a + c , b + d
(a , b) ⊟ (c , d) = a - c , b - d

0v : Vec
0v = 0ℚ , 0ℚ

-- Boolean tests via decidable order.
private
  _<ᵇ_ _≤ᵇ'_ _≡ᵇ_ : ℚ → ℚ → Bool
  p <ᵇ q = ⌊ p Q.<? q ⌋
  p ≤ᵇ' q = ⌊ p Q.≤? q ⌋
  p ≡ᵇ q = ⌊ p Q.≟ q ⌋

isUpperᵇ : Vec → Bool
isUpperᵇ (x , y) = (0ℚ <ᵇ y) ∨ ((y ≡ᵇ 0ℚ) ∧ (0ℚ <ᵇ x))

isZeroᵇ : Vec → Bool
isZeroᵇ (x , y) = (x ≡ᵇ 0ℚ) ∧ (y ≡ᵇ 0ℚ)

toUpper : Vec → Vec
toUpper v = if isUpperᵇ v then v else neg v

------------------------------------------------------------------------
-- Rays: perpendiculars of the nonzero pair differences and the axes

pairDiffs : List Vec → List Vec
pairDiffs []       = []
pairDiffs (p ∷ ps) = map (λ q → p ⊟ q) ps ++ pairDiffs ps

private
  keepNonzero : List Vec → List Vec
  keepNonzero []       = []
  keepNonzero (v ∷ vs) = if isZeroᵇ v then keepNonzero vs else v ∷ keepNonzero vs

-- (1,0) and (0,1) are `Upper`.
axes : List Vec
axes = (1ℚ , 0ℚ) ∷ (0ℚ , 1ℚ) ∷ []

rawRays : List Vec → List Vec
rawRays sites = axes ++ map (λ e → toUpper (J e)) (keepNonzero (pairDiffs sites))

-- Insertion sort of Upper vectors by counterclockwise angle in [0,π).
private
  before : Vec → Vec → Bool
  before x y = 0ℚ ≤ᵇ' cross x y

  insert : Vec → List Vec → List Vec
  insert x []       = x ∷ []
  insert x (y ∷ ys) = if before x y then x ∷ y ∷ ys else y ∷ insert x ys

  sort : List Vec → List Vec
  sort []       = []
  sort (x ∷ xs) = insert x (sort xs)

  -- merge consecutive parallel rays (equal direction: both are Upper)
  dedup : List Vec → List Vec
  dedup (x ∷ y ∷ zs) = if cross x y ≡ᵇ 0ℚ then dedup (y ∷ zs) else x ∷ dedup (y ∷ zs)
  dedup xs           = xs

upRays : List Vec → List Vec
upRays sites = dedup (sort (rawRays sites))

-- Rays of the full circle, counterclockwise from (1,0).
rays : List Vec → List Vec
rays sites = let u = upRays sites in u ++ map neg u

-- Consecutive pairs, closing the cycle.
cyc : List Vec → List (Vec × Vec)
cyc []           = []
cyc (x ∷ xs)     = go x (x ∷ xs)
  where
  go : Vec → List Vec → List (Vec × Vec)
  go f []           = []
  go f (a ∷ [])     = (a , f) ∷ []
  go f (a ∷ b ∷ bs) = (a , b) ∷ go f (b ∷ bs)

sectors : List Vec → List (Vec × Vec)
sectors sites = cyc (rays sites)

interior : Vec × Vec → Vec
interior (A , B) = A ⊞ B

------------------------------------------------------------------------
-- Site order on a sector

private
  insertBy : (Vec → ℚ) → Vec → List Vec → List Vec
  insertBy k x []       = x ∷ []
  insertBy k x (y ∷ ys) = if k x ≤ᵇ' k y then x ∷ y ∷ ys else y ∷ insertBy k x ys

-- Stable insertion sort of the sites by ⟨m,·⟩.
orderOn : Vec → List Vec → List Vec
orderOn m []       = []
orderOn m (p ∷ ps) = insertBy (dot m) p (orderOn m ps)

------------------------------------------------------------------------
-- Fixed order inside a sector

-- e keeps its sign of ⟨u,e⟩ on the closed sector spanned by A and B.
Compat : Vec → Vec → Vec → Set
Compat A B e = (0ℚ ≤ dot A e × 0ℚ ≤ dot B e) ⊎ (dot A e ≤ 0ℚ × dot B e ≤ 0ℚ)

dot-comb : ∀ s t A B e → dot ((s * proj₁ A + t * proj₁ B) , (s * proj₂ A + t * proj₂ B)) e
                         ≡ s * dot A e + t * dot B e
dot-comb s t (a₁ , a₂) (b₁ , b₂) (e₁ , e₂) = dc s t a₁ a₂ b₁ b₂ e₁ e₂
  where
  dc : ∀ s t a₁ a₂ b₁ b₂ e₁ e₂ →
    (s * a₁ + t * b₁) * e₁ + (s * a₂ + t * b₂) * e₂ ≡ s * (a₁ * e₁ + a₂ * e₂) + t * (b₁ * e₁ + b₂ * e₂)
  dc = solve-∀

dot-⊞ : ∀ A B e → dot (A ⊞ B) e ≡ dot A e + dot B e
dot-⊞ (a₁ , a₂) (b₁ , b₂) (e₁ , e₂) = d a₁ a₂ b₁ b₂ e₁ e₂
  where
  d : ∀ a₁ a₂ b₁ b₂ e₁ e₂ → (a₁ + b₁) * e₁ + (a₂ + b₂) * e₂ ≡ (a₁ * e₁ + a₂ * e₂) + (b₁ * e₁ + b₂ * e₂)
  d = solve-∀

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  pos* : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  pos* {a} {b} ha hb = Q.positive⁻¹ (a * b) {{Q.pos*pos⇒pos a {{positive ha}} b {{positive hb}}}}

  0≤+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  0≤+ ha hb = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ ha hb)

  0<+≤ : ∀ {a b} → 0ℚ < a → 0ℚ ≤ b → 0ℚ < a + b
  0<+≤ {a} {b} ha hb = Q.<-≤-trans ha (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a))) (Q.+-monoʳ-≤ a hb))

  0<≤+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ < b → 0ℚ < a + b
  0<≤+ {a} {b} ha hb = Q.<-≤-trans hb (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ b))) (Q.+-monoˡ-≤ b ha))

  -- a sum of two nonpositives is positive: impossible
  ≤0-sum : ∀ {a b} → a ≤ 0ℚ → b ≤ 0ℚ → a + b ≤ 0ℚ
  ≤0-sum ha hb = Q.≤-trans (Q.+-mono-≤ ha hb) (Q.≤-reflexive (Q.+-identityˡ 0ℚ))

-- Positive combination of two nonnegatives with positive sum (generic in a, b).
comb⁺ : ∀ {a b s t} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ < a + b → 0ℚ < s → 0ℚ < t → 0ℚ < s * a + t * b
comb⁺ {a} {b} ha hb h hs ht with Q.<-cmp a 0ℚ | Q.<-cmp b 0ℚ
... | tri< a<0 _ _ | _ = ⊥-elim (Q.≤⇒≯ ha a<0)
... | _ | tri< b<0 _ _ = ⊥-elim (Q.≤⇒≯ hb b<0)
... | tri> _ _ a>0 | _ = 0<+≤ (pos* hs a>0) (nn* (Q.<⇒≤ ht) hb)
... | tri≈ _ _ _ | tri> _ _ b>0 = 0<≤+ (nn* (Q.<⇒≤ hs) ha) (pos* ht b>0)
... | tri≈ _ a0 _ | tri≈ _ b0 _ = ⊥-elim (Q.<-irrefl refl
      (subst (0ℚ <_) (trans (cong₂ _+_ a0 b0) (Q.+-identityˡ 0ℚ)) h))

-- Inside the open sector the sign of ⟨u,e⟩ is the sign at the interior ray.
fixed-order : ∀ {A B e s t} → Compat A B e → 0ℚ < dot (A ⊞ B) e →
  0ℚ < s → 0ℚ < t →
  0ℚ < dot ((s * proj₁ A + t * proj₁ B) , (s * proj₂ A + t * proj₂ B)) e
fixed-order {A} {B} {e} {s} {t} (inj₂ (ha , hb)) h hs ht =
  ⊥-elim (Q.≤⇒≯ (Q.≤-trans (Q.≤-reflexive (dot-⊞ A B e)) (≤0-sum ha hb)) h)
fixed-order {A} {B} {e} {s} {t} (inj₁ (ha , hb)) h hs ht =
  subst (0ℚ <_) (sym (dot-comb s t A B e))
    (comb⁺ ha hb (subst (0ℚ <_) (dot-⊞ A B e) h) hs ht)

-- Both projections vanish at a tie on the interior ray.
tie⇒zero-dots : ∀ {A B e} → Compat A B e → dot (A ⊞ B) e ≡ 0ℚ → dot A e ≡ 0ℚ × dot B e ≡ 0ℚ
tie⇒zero-dots {A} {B} {e} cp h = go cp (trans (sym (dot-⊞ A B e)) h)
  where
  a≤0 : 0ℚ ≤ dot A e → 0ℚ ≤ dot B e → dot A e + dot B e ≡ 0ℚ → dot A e ≤ 0ℚ
  a≤0 ha hb s = Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (dot A e)))) (Q.+-monoʳ-≤ (dot A e) hb)) (Q.≤-reflexive s)
  b≤0 : 0ℚ ≤ dot A e → 0ℚ ≤ dot B e → dot A e + dot B e ≡ 0ℚ → dot B e ≤ 0ℚ
  b≤0 ha hb s = Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ (dot B e)))) (Q.+-monoˡ-≤ (dot B e) ha)) (Q.≤-reflexive s)
  a≥0 : dot A e ≤ 0ℚ → dot B e ≤ 0ℚ → dot A e + dot B e ≡ 0ℚ → 0ℚ ≤ dot A e
  a≥0 ha hb s = Q.≤-trans (Q.≤-reflexive (sym s)) (Q.≤-trans (Q.+-monoʳ-≤ (dot A e) hb) (Q.≤-reflexive (Q.+-identityʳ (dot A e))))
  b≥0 : dot A e ≤ 0ℚ → dot B e ≤ 0ℚ → dot A e + dot B e ≡ 0ℚ → 0ℚ ≤ dot B e
  b≥0 ha hb s = Q.≤-trans (Q.≤-reflexive (sym s)) (Q.≤-trans (Q.+-monoˡ-≤ (dot B e) ha) (Q.≤-reflexive (Q.+-identityˡ (dot B e))))
  go : Compat A B e → dot A e + dot B e ≡ 0ℚ → dot A e ≡ 0ℚ × dot B e ≡ 0ℚ
  go (inj₁ (ha , hb)) s = Q.≤-antisym (a≤0 ha hb s) ha , Q.≤-antisym (b≤0 ha hb s) hb
  go (inj₂ (ha , hb)) s = Q.≤-antisym ha (a≥0 ha hb s) , Q.≤-antisym hb (b≥0 ha hb s)

-- Cancellation of a nonzero rational factor.
cancel* : ∀ c x → c ≢ 0ℚ → c * x ≡ 0ℚ → x ≡ 0ℚ
cancel* c x c≢0 h = trans (sym (Q.*-identityˡ x)) (trans (cong (_* x) (sym (Q.*-inverseˡ c {{nz}})))
    (trans (Q.*-assoc (1/ c) c x) (trans (cong (1/ c *_) h) (Q.*-zeroʳ (1/ c)))))
  where instance nz = Data.Rational.Base.≢-nonZero c≢0

-- Cramer identities.
cramer₁ : ∀ a₁ a₂ b₁ b₂ e₁ e₂ → (a₁ * b₂ - a₂ * b₁) * e₁ ≡ (a₁ * e₁ + a₂ * e₂) * b₂ - (b₁ * e₁ + b₂ * e₂) * a₂
cramer₁ = solve-∀
cramer₂ : ∀ a₁ a₂ b₁ b₂ e₁ e₂ → (a₁ * b₂ - a₂ * b₁) * e₂ ≡ (b₁ * e₁ + b₂ * e₂) * a₁ - (a₁ * e₁ + a₂ * e₂) * b₁
cramer₂ = solve-∀

-- A vector orthogonal to two independent vectors is zero.
orth⇒zero : ∀ A B e → cross A B ≢ 0ℚ → dot A e ≡ 0ℚ → dot B e ≡ 0ℚ → e ≡ 0v
orth⇒zero (a₁ , a₂) (b₁ , b₂) (e₁ , e₂) c≢0 ha hb =
  cong₂ _,_ (cancel* _ e₁ c≢0 (trans (cramer₁ a₁ a₂ b₁ b₂ e₁ e₂) (z₁ ha hb)))
            (cancel* _ e₂ c≢0 (trans (cramer₂ a₁ a₂ b₁ b₂ e₁ e₂) (z₂ ha hb)))
  where
  z₁ : ∀ {x y} → x ≡ 0ℚ → y ≡ 0ℚ → x * b₂ - y * a₂ ≡ 0ℚ
  z₁ refl refl = trans (cong₂ _-_ (Q.*-zeroˡ b₂) (Q.*-zeroˡ a₂)) (Q.+-inverseʳ 0ℚ)
  z₂ : ∀ {x y} → x ≡ 0ℚ → y ≡ 0ℚ → y * a₁ - x * b₁ ≡ 0ℚ
  z₂ refl refl = trans (cong₂ _-_ (Q.*-zeroˡ a₁) (Q.*-zeroˡ b₁)) (Q.+-inverseʳ 0ℚ)

-- A tie on the interior ray of a sector forces equal sites.
tie⇒equal : ∀ {A B e} → Compat A B e → cross A B ≢ 0ℚ → dot (A ⊞ B) e ≡ 0ℚ → e ≡ 0v
tie⇒equal {A} {B} {e} cp c≢0 h = orth⇒zero A B e c≢0 (proj₁ z) (proj₂ z)
  where z = tie⇒zero-dots {A} {B} {e} cp h
