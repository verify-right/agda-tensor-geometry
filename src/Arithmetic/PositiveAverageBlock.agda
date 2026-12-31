{-# OPTIONS --safe --without-K #-}
-- Inequalities for one rounding block of the positive-part average.
--
-- Let a_i = K p_i, let k_i be rounded counts, let u_i be returned
-- deficits and r_i raw rational approximations of u_i with |r_i − u_i| ≤ η.
-- Clipping gives v_i = clip B r_i in [−B, B], and clip-close keeps the
-- error bound |v_i − u_i| ≤ η when |u_i| ≤ B. Then
--
--   a_i v_i ≤ k_i u_i + k_i η + |a_i − k_i| B          (coord)
--
-- and summing over the block (block-sum) gives
--
--   Σ a_i v_i ≤ Σ k_i u_i + (Σ k_i) η + B Σ |a_i − k_i|.
--
-- Here Σ k_i u_i is dotN k u, Σ k_i is sumℕ k and Σ |a_i − k_i| is errs a k.

module Arithmetic.PositiveAverageBlock where

open import Data.List.Base using (List; []; _∷_; map; zipWith; length)
open import Data.List.Relation.Unary.All using (All) renaming ([] to []ₐ; _∷_ to _∷ₐ_)
open import Data.Nat.Base using (ℕ; zero; pred)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base as ℚ
  using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; ∣_∣; nonNegative)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Arithmetic.NatRational using (natℚ; nat-zero; nat-nonneg)
open import Arithmetic.NatHomo using (nat-add)
open import Arithmetic.MassRound using (sumℕ)

------------------------------------------------------------------------
-- Absolute values

≤-abs : ∀ p → p ≤ ∣ p ∣
≤-abs p with QP.≤-total 0ℚ p
... | inj₁ 0≤p = QP.≤-reflexive (sym (QP.0≤p⇒∣p∣≡p 0≤p))
... | inj₂ p≤0 = QP.≤-trans p≤0 (QP.0≤∣p∣ p)

neg-≤-abs : ∀ p → - p ≤ ∣ p ∣
neg-≤-abs p = QP.≤-trans (≤-abs (- p)) (QP.≤-reflexive (QP.∣-p∣≡∣p∣ p))

neg-neg : ∀ p → - (- p) ≡ p
neg-neg = solve-∀

neg-zero : - 0ℚ ≡ 0ℚ
neg-zero = refl

neg-nonpos : ∀ {η} → 0ℚ ≤ η → - η ≤ 0ℚ
neg-nonpos {η} 0≤η = subst (λ z → - η ≤ z) neg-zero (QP.neg-antimono-≤ 0≤η)

-- ∣r∣ ≤ η gives −η ≤ r and r ≤ η.
abs-bound : ∀ {r η} → ∣ r ∣ ≤ η → (- η ≤ r) × (r ≤ η)
abs-bound {r} {η} h = lo , QP.≤-trans (≤-abs r) h
  where
  lo : - η ≤ r
  lo = subst (λ z → - η ≤ z) (neg-neg r) (QP.neg-antimono-≤ (QP.≤-trans (neg-≤-abs r) h))

-- −η ≤ r and r ≤ η give ∣r∣ ≤ η.
abs-intro : ∀ {r η} → - η ≤ r → r ≤ η → ∣ r ∣ ≤ η
abs-intro {r} {η} lo hi with QP.∣p∣≡p∨∣p∣≡-p r
... | inj₁ eq = subst (_≤ η) (sym eq) hi
... | inj₂ eq = subst (_≤ η) (sym eq) (subst (λ z → - r ≤ z) (neg-neg η) (QP.neg-antimono-≤ lo))

-- If |v| ≤ B then z v ≤ |z| B.
mul-abs-bound : ∀ {z v B} → - B ≤ v → v ≤ B → z * v ≤ ∣ z ∣ * B
mul-abs-bound {z} {v} {B} lo hi = QP.≤-trans (≤-abs (z * v))
  (QP.≤-trans (QP.≤-reflexive (QP.∣p*q∣≡∣p∣*∣q∣ z v))
    (QP.*-monoˡ-≤-nonNeg ∣ z ∣ {{nonNegative (QP.0≤∣p∣ z)}} (abs-intro lo hi)))

------------------------------------------------------------------------
-- One coordinate

coord-id : ∀ a kq u v → a * v ≡ (kq * u + kq * (v + (- u))) + (a + (- kq)) * v
coord-id = solve-∀

-- a v ≤ k u + k η + |a − k| B when |v| ≤ B and |v − u| ≤ η, k ≥ 0.
coord : ∀ {a kq u v η B} → 0ℚ ≤ kq → - B ≤ v → v ≤ B → ∣ v - u ∣ ≤ η →
        a * v ≤ (kq * u + kq * η) + ∣ a - kq ∣ * B
coord {a} {kq} {u} {v} {η} {B} 0≤kq lo hi close =
  QP.≤-trans (QP.≤-reflexive (coord-id a kq u v))
    (QP.+-mono-≤ (QP.+-monoʳ-≤ (kq * u) h1) (mul-abs-bound {a - kq} lo hi))
  where
  h1 : kq * (v + (- u)) ≤ kq * η
  h1 = QP.*-monoˡ-≤-nonNeg kq {{nonNegative 0≤kq}} (proj₂ (abs-bound close))

------------------------------------------------------------------------
-- Clipping. clipD takes the two decisions as arguments, so lemmas match on
-- them directly and never abstract over a computed `clip` term.

clipD : (B r : ℚ) → Dec (- B ≤ r) → Dec (r ≤ B) → ℚ
clipD B r (no _) _      = - B
clipD B r (yes _) (yes _) = r
clipD B r (yes _) (no _)  = B

clip : ℚ → ℚ → ℚ
clip B r = clipD B r ((- B) QP.≤? r) (r QP.≤? B)

-- Clipping lands in [−B, B] when 0 ≤ B.
clip-range : (B r : ℚ) → 0ℚ ≤ B → (d1 : Dec (- B ≤ r)) (d2 : Dec (r ≤ B)) →
             (- B ≤ clipD B r d1 d2) × (clipD B r d1 d2 ≤ B)
clip-range B r h (no _) _        = QP.≤-refl , QP.≤-trans (neg-nonpos h) h
clip-range B r h (yes p) (yes q) = p , q
clip-range B r h (yes _) (no _)  = QP.≤-trans (neg-nonpos h) h , QP.≤-refl

-- Clipping keeps the error bound η when −B ≤ u ≤ B and |r − u| ≤ η.
clip-close : (B η u r : ℚ) → 0ℚ ≤ η → - B ≤ u → u ≤ B →
             - η ≤ r - u → r - u ≤ η →
             (d1 : Dec (- B ≤ r)) (d2 : Dec (r ≤ B)) →
             (- η ≤ clipD B r d1 d2 - u) × (clipD B r d1 d2 - u ≤ η)
clip-close B η u r hη lo-u hi-u lo hi (no ¬p) _ = lo-B , hi-B
  where
  r≤-B : r ≤ - B
  r≤-B with QP.≤-total (- B) r
  ... | inj₁ p = ⊥-elim (¬p p)
  ... | inj₂ q = q
  lo-B : - η ≤ - B - u
  lo-B = QP.≤-trans lo (QP.+-monoˡ-≤ (- u) r≤-B)
  hi-B : - B - u ≤ η
  hi-B = QP.≤-trans (QP.≤-trans (QP.+-monoˡ-≤ (- u) lo-u)
                                (QP.≤-reflexive (QP.+-inverseʳ u))) hη
clip-close B η u r hη lo-u hi-u lo hi (yes p) (yes q) = lo , hi
clip-close B η u r hη lo-u hi-u lo hi (yes p) (no ¬q) = lo-B , hi-B
  where
  B≤r : B ≤ r
  B≤r with QP.≤-total r B
  ... | inj₁ q = ⊥-elim (¬q q)
  ... | inj₂ q = q
  lo-B : - η ≤ B - u
  lo-B = QP.≤-trans (neg-nonpos hη)
           (subst (λ z → z ≤ B + (- u)) (QP.+-inverseʳ u) (QP.+-monoˡ-≤ (- u) hi-u))
  hi-B : B - u ≤ η
  hi-B = QP.≤-trans (QP.+-monoˡ-≤ (- u) B≤r) hi

------------------------------------------------------------------------
-- Sums over one block

-- Σ a_i v_i
dotℚ : List ℚ → List ℚ → ℚ
dotℚ [] _ = 0ℚ
dotℚ (_ ∷ _) [] = 0ℚ
dotℚ (a ∷ as) (v ∷ vs) = a * v + dotℚ as vs

-- Σ k_i u_i
dotN : List ℕ → List ℚ → ℚ
dotN [] _ = 0ℚ
dotN (_ ∷ _) [] = 0ℚ
dotN (k ∷ ks) (u ∷ us) = natℚ k * u + dotN ks us

-- Σ |a_i − k_i|
errs : List ℚ → List ℕ → ℚ
errs [] _ = 0ℚ
errs (_ ∷ _) [] = 0ℚ
errs (a ∷ as) (k ∷ ks) = ∣ a - natℚ k ∣ + errs as ks

ring-sum : ∀ kq u D η S e B E →
           ((kq * u + D) + (kq + S) * η) + B * (e + E)
             ≡ ((kq * u + kq * η) + e * B) + ((D + S * η) + B * E)
ring-sum = solve-∀

nil-zero : ∀ η B → (0ℚ + natℚ zero * η) + B * 0ℚ ≡ 0ℚ
nil-zero η B = trans (cong (λ z → (0ℚ + z * η) + B * 0ℚ) nat-zero)
  (trans (cong₂ _+_ (trans (cong (0ℚ +_) (QP.*-zeroˡ η)) (QP.+-identityʳ 0ℚ)) (QP.*-zeroʳ B))
         (QP.+-identityʳ 0ℚ))

-- Four lists of one block have equal length. Each index carries the bound
-- |u_i| ≤ B and the approximation bound |r_i − u_i| ≤ η.
data Aligned (η B : ℚ) : List ℚ → List ℕ → List ℚ → List ℚ → Set where
  nil  : Aligned η B [] [] [] []
  cons : ∀ {a k u r as ks us raws} → ∣ u ∣ ≤ B → ∣ r - u ∣ ≤ η →
         Aligned η B as ks us raws →
         Aligned η B (a ∷ as) (k ∷ ks) (u ∷ us) (r ∷ raws)

-- Σ a_i v_i ≤ Σ k_i u_i + (Σ k_i) η + B Σ |a_i − k_i| for the clipped
-- approximations v_i = clip B r_i.
block-sum : ∀ {η B as ks us raws} → 0ℚ ≤ η → 0ℚ ≤ B → Aligned η B as ks us raws →
            dotℚ as (map (clip B) raws)
              ≤ (dotN ks us + natℚ (sumℕ ks) * η) + B * errs as ks
block-sum {η} {B} hη hB nil = QP.≤-reflexive (sym (nil-zero η B))
block-sum {η} {B} hη hB (cons {a} {k} {u} {r} {as} {ks} {us} {raws} ub cl rest) =
  QP.≤-trans (QP.+-mono-≤ c1 ih) (QP.≤-reflexive (sym eqR))
  where
  lo-u = proj₁ (abs-bound ub)
  hi-u = proj₂ (abs-bound ub)
  bnd = abs-bound cl
  d1 = (- B) QP.≤? r
  d2 = r QP.≤? B
  cc = clip-close B η u r hη lo-u hi-u (proj₁ bnd) (proj₂ bnd) d1 d2
  vb = clip-range B r hB d1 d2
  cv : ∣ clipD B r d1 d2 - u ∣ ≤ η
  cv = abs-intro (proj₁ cc) (proj₂ cc)
  c1 : a * clipD B r d1 d2 ≤ (natℚ k * u + natℚ k * η) + ∣ a - natℚ k ∣ * B
  c1 = coord {a} {natℚ k} {u} {clipD B r d1 d2} {η} {B} (nat-nonneg k) (proj₁ vb) (proj₂ vb) cv
  ih = block-sum hη hB rest
  eqS : natℚ (sumℕ (k ∷ ks)) ≡ natℚ k + natℚ (sumℕ ks)
  eqS = nat-add k (sumℕ ks)
  eqR : ((natℚ k * u + dotN ks us) + natℚ (sumℕ (k ∷ ks)) * η) + B * (∣ a - natℚ k ∣ + errs as ks)
          ≡ ((natℚ k * u + natℚ k * η) + ∣ a - natℚ k ∣ * B) + ((dotN ks us + natℚ (sumℕ ks) * η) + B * errs as ks)
  eqR = trans (cong (λ z → ((natℚ k * u + dotN ks us) + z * η) + B * (∣ a - natℚ k ∣ + errs as ks)) eqS)
              (ring-sum (natℚ k) u (dotN ks us) η (natℚ (sumℕ ks)) (∣ a - natℚ k ∣) B (errs as ks))

-- Build Aligned from four lists of equal length and the bounds per index.
aligned-of : ∀ {η B} as ks us raws → length ks ≡ length as → length us ≡ length ks →
             length raws ≡ length us → All (λ z → ∣ z ∣ ≤ B) us →
             All (λ z → ∣ z ∣ ≤ η) (zipWith _-_ raws us) → Aligned η B as ks us raws
aligned-of [] [] [] [] _ _ _ _ _ = nil
aligned-of (a ∷ as) (k ∷ ks) (u ∷ us) (r ∷ raws) lk lu lr (ub ∷ₐ ubs) (cl ∷ₐ cls) =
  cons ub cl (aligned-of as ks us raws (cong pred lk) (cong pred lu) (cong pred lr) ubs cls)
aligned-of [] (_ ∷ _) _ _ () _ _ _ _
aligned-of (_ ∷ _) [] _ _ () _ _ _ _
aligned-of (_ ∷ _) (_ ∷ _) [] _ _ () _ _ _
aligned-of (_ ∷ _) (_ ∷ _) (_ ∷ _) [] _ _ () _ _
aligned-of [] [] (_ ∷ _) _ _ () _ _ _
aligned-of [] [] [] (_ ∷ _) _ _ () _ _
