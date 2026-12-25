{-# OPTIONS --safe --without-K #-}
-- The site order of a sector is the site order of every ray strictly inside it.
--
-- Let (A , B) be a sector with cross A B ≠ 0 such that every pair difference
-- e of the sites keeps its sign of ⟨·,e⟩ on it (`Compat`, proved for the sectors of
-- Arithmetic.CroftonSectors.sectors by Arithmetic.CroftonComplete). Then for
-- m = sA + tB with s, t > 0 the stable sort of the sites by ⟨m,·⟩ equals the
-- sort by ⟨A+B,·⟩: the comparisons ⟨m,p⟩ ≤ ⟨m,q⟩ and ⟨A+B,p⟩ ≤ ⟨A+B,q⟩
-- agree (Cramer: a tie forces p = q), so the insertion sort takes the same branches.
-- Hence a subdivision of a sector into subsectors does not change the sorted
-- list of the sites, and so neither the cut ranks nor the gaps.
module Arithmetic.CroftonRefineOrder where

open import Arithmetic.CroftonSectors
  using (Compat; _⊞_; _⊟_; fixed-order; tie⇒zero-dots; orderOn; insertBy; dot-comb; dot-⊞)
open import Arithmetic.ProjectionChain using (Vec; cross; dot)
open import Data.Bool.Base using (Bool; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _<_)
import Data.Rational.Base
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (⌊_⌋; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

-- the point sA + tB
comb : ℚ → ℚ → Vec → Vec → Vec
comb s t A B = (s * proj₁ A + t * proj₁ B) , (s * proj₂ A + t * proj₂ B)

private
  nonpos* : ∀ {s a} → 0ℚ ≤ s → a ≤ 0ℚ → s * a ≤ 0ℚ
  nonpos* {s} {a} hs ha = Q.≤-trans (Q.*-monoˡ-≤-nonNeg s {{Data.Rational.Base.nonNegative hs}} ha)
    (Q.≤-reflexive (Q.*-zeroʳ s))

  ≤0-sum : ∀ {a b} → a ≤ 0ℚ → b ≤ 0ℚ → a + b ≤ 0ℚ
  ≤0-sum ha hb = Q.≤-trans (Q.+-mono-≤ ha hb) (Q.≤-reflexive (Q.+-identityˡ 0ℚ))

  dot-⊟ : ∀ m p q → dot m p ≡ dot m (p ⊟ q) + dot m q
  dot-⊟ (m₁ , m₂) (p₁ , p₂) (q₁ , q₂) = go m₁ m₂ p₁ p₂ q₁ q₂
    where go : ∀ m₁ m₂ p₁ p₂ q₁ q₂ → m₁ * p₁ + m₂ * p₂ ≡
               (m₁ * (p₁ - q₁) + m₂ * (p₂ - q₂)) + (m₁ * q₁ + m₂ * q₂)
          go = solve-∀

  -- ⟨m,p⟩ ≤ ⟨m,q⟩ exactly when ⟨m,p−q⟩ ≤ 0
  le⇒gap : ∀ m p q → dot m p ≤ dot m q → dot m (p ⊟ q) ≤ 0ℚ
  le⇒gap m p q h = Q.≮⇒≥ (λ 0<g → Q.≤⇒≯ h
    (subst (dot m q <_) (sym (dot-⊟ m p q))
      (subst (_< dot m (p ⊟ q) + dot m q) (Q.+-identityˡ (dot m q)) (Q.+-monoˡ-< (dot m q) 0<g))))

  gap⇒le : ∀ m p q → dot m (p ⊟ q) ≤ 0ℚ → dot m p ≤ dot m q
  gap⇒le m p q h = subst (_≤ dot m q) (sym (dot-⊟ m p q))
    (subst (dot m (p ⊟ q) + dot m q ≤_) (Q.+-identityˡ (dot m q)) (Q.+-monoˡ-≤ (dot m q) h))

-- On the closed sector the sign of ⟨·,e⟩ at sA + tB (s,t > 0) is that at A + B:
-- ⟨A+B,e⟩ ≤ 0 iff ⟨sA+tB,e⟩ ≤ 0.
gap-sign : ∀ {A B e s t} → Compat A B e → 0ℚ < s → 0ℚ < t →
  (dot (A ⊞ B) e ≤ 0ℚ → dot (comb s t A B) e ≤ 0ℚ) × (dot (comb s t A B) e ≤ 0ℚ → dot (A ⊞ B) e ≤ 0ℚ)
gap-sign {A} {B} {e} {s} {t} (inj₂ (ha , hb)) hs ht =
  (λ _ → subst (_≤ 0ℚ) (sym (dot-comb s t A B e)) (≤0-sum (nonpos* (Q.<⇒≤ hs) ha) (nonpos* (Q.<⇒≤ ht) hb)))
  , (λ _ → subst (_≤ 0ℚ) (sym (dot-⊞ A B e)) (≤0-sum ha hb))
gap-sign {A} {B} {e} {s} {t} (inj₁ (ha , hb)) hs ht = fwd , bwd
  where
  fwd : dot (A ⊞ B) e ≤ 0ℚ → dot (comb s t A B) e ≤ 0ℚ
  fwd g≤0 = Q.≤-reflexive (trans (dot-comb s t A B e)
    (trans (cong₂ (λ x y → s * x + t * y) (proj₁ z) (proj₂ z))
      (trans (cong₂ _+_ (Q.*-zeroʳ s) (Q.*-zeroʳ t)) (Q.+-identityˡ 0ℚ))))
    where
    g≥0 : 0ℚ ≤ dot (A ⊞ B) e
    g≥0 = subst (0ℚ ≤_) (sym (dot-⊞ A B e)) (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ ha hb))
    z = tie⇒zero-dots {A} {B} {e} (inj₁ (ha , hb)) (Q.≤-antisym g≤0 g≥0)
  bwd : dot (comb s t A B) e ≤ 0ℚ → dot (A ⊞ B) e ≤ 0ℚ
  bwd h = Q.≮⇒≥ (λ 0<g → Q.≤⇒≯ h (fixed-order {A} {B} {e} {s} {t} (inj₁ (ha , hb)) 0<g hs ht))

-- A boolean test decided by equivalent propositions.
⌊⌋-iff : ∀ {P Q : Set} (a : Dec P) (b : Dec Q) → (P → Q) → (Q → P) → ⌊ a ⌋ ≡ ⌊ b ⌋
⌊⌋-iff (yes _) (yes _) _ _ = refl
⌊⌋-iff (no _)  (no _)  _ _ = refl
⌊⌋-iff (yes p) (no ¬q) f _ = ⊥-elim (¬q (f p))
⌊⌋-iff (no ¬p) (yes q) _ g = ⊥-elim (¬p (g q))

-- The comparison ⟨m,p⟩ ≤ ⟨m,q⟩ of two sites is the same at m = A+B and m = sA+tB.
cmp-same : ∀ {A B s t} p q → Compat A B (p ⊟ q) → 0ℚ < s → 0ℚ < t →
  ⌊ dot (A ⊞ B) p Q.≤? dot (A ⊞ B) q ⌋ ≡ ⌊ dot (comb s t A B) p Q.≤? dot (comb s t A B) q ⌋
cmp-same {A} {B} {s} {t} p q c hs ht = ⌊⌋-iff (dot (A ⊞ B) p Q.≤? dot (A ⊞ B) q) (dot (comb s t A B) p Q.≤? dot (comb s t A B) q)
  (λ h → gap⇒le (comb s t A B) p q (proj₁ gs (le⇒gap (A ⊞ B) p q h)))
  (λ h → gap⇒le (A ⊞ B) p q (proj₂ gs (le⇒gap (comb s t A B) p q h)))
  where gs = gap-sign {A} {B} {p ⊟ q} {s} {t} c hs ht

-- insertion with comparisons that agree on the list
insertBy-cong : ∀ {H : Vec → Set} (k k′ : Vec → ℚ) x ys → All H ys → H x →
  (∀ y → H y → ⌊ k x Q.≤? k y ⌋ ≡ ⌊ k′ x Q.≤? k′ y ⌋) → insertBy k x ys ≡ insertBy k′ x ys
insertBy-cong k k′ x []       _          _  _ = refl
insertBy-cong {H} k k′ x (y ∷ ys) (hy ∷ hys) hx h =
  cong₂ (λ b r → if b then x ∷ y ∷ ys else y ∷ r) (h y hy) (insertBy-cong k k′ x ys hys hx h)

all-insertBy : ∀ {H : Vec → Set} k x ys → H x → All H ys → All H (insertBy k x ys)
all-insertBy k x []       hx _          = hx ∷ []
all-insertBy {H} k x (y ∷ ys) hx (hy ∷ hys) = go (⌊ k x Q.≤? k y ⌋)
  where
  go : (b : Bool) → All H (if b then x ∷ y ∷ ys else y ∷ insertBy k x ys)
  go Bool.true  = hx ∷ hy ∷ hys
  go Bool.false = hy ∷ all-insertBy k x ys hx hys
  open import Data.Bool.Base as Bool using ()

all-orderOn : ∀ {H : Vec → Set} m ps → All H ps → All H (orderOn m ps)
all-orderOn m []       []         = []
all-orderOn m (p ∷ ps) (hp ∷ hps) = all-insertBy (dot m) p (orderOn m ps) hp (all-orderOn m ps hps)

-- Sorting by two functions that compare the sites of H alike gives the same list.
orderOn-cong : ∀ {H : Vec → Set} m m′ ps → All H ps →
  (∀ p q → H p → H q → ⌊ dot m p Q.≤? dot m q ⌋ ≡ ⌊ dot m′ p Q.≤? dot m′ q ⌋) →
  orderOn m ps ≡ orderOn m′ ps
orderOn-cong m m′ []       []         _ = refl
orderOn-cong {H} m m′ (p ∷ ps) (hp ∷ hps) h =
  trans (cong (insertBy (dot m) p) (orderOn-cong m m′ ps hps h))
    (insertBy-cong (dot m) (dot m′) p (orderOn m′ ps) (all-orderOn m′ ps hps) hp (λ y hy → h p y hp hy))

-- Theorem. The site order at an interior ray equals that at A + B.
orderOn-interior : ∀ {A B s t} sites → 0ℚ < s → 0ℚ < t →
  (∀ p q → p ∈ sites → q ∈ sites → Compat A B (p ⊟ q)) →
  orderOn (A ⊞ B) sites ≡ orderOn (comb s t A B) sites
orderOn-interior {A} {B} {s} {t} sites hs ht cp =
  orderOn-cong {_∈ sites} (A ⊞ B) (comb s t A B) sites (tabulate (λ i → i))
    (λ p q hp hq → cmp-same {A} {B} {s} {t} p q (cp p q hp hq) hs ht)
