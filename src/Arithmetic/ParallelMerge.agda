{-# OPTIONS --safe --without-K #-}
-- Merging parallel edges of an angle-sorted list.
--
-- `mergeAdj` replaces adjacent edges e, f with cross e f = 0 by e + f.
-- For a list of Upper vectors sorted by the weak angular order, parallel
-- vectors are adjacent and point the same way (Arithmetic.UpperGeometry), so
-- the result has pairwise distinct directions.
--
--   mergeAdj-upper    every entry stays Upper;
--   mergeAdj-strict   AllPairs Strict (mergeAdj es), i.e. cross x y > 0 for x before y;
--   mergeAdj-abs      Σ |⟨u,·⟩| is unchanged, for every u (|a + b| = |a| + |b| when ab ≥ 0).
--
-- The length of a merged edge is treated in Arithmetic.ParallelMergePer.
module Arithmetic.ParallelMerge where

open import Arithmetic.ChainSpread using (absSum)
open import Arithmetic.PolygonMerge using (vplus)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; Upper; Sorted)
open import Arithmetic.UpperGeometry
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; ∣_∣; positive; negative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

mergeInto : Vec → List Vec → List Vec
mergeInto e []       = e ∷ []
mergeInto e (f ∷ fs) with cross e f Q.≟ 0ℚ
... | yes _ = vplus e f ∷ fs
... | no  _ = e ∷ f ∷ fs

mergeAdj : List Vec → List Vec
mergeAdj []       = []
mergeAdj (e ∷ es) = mergeInto e (mergeAdj es)

------------------------------------------------------------------------
-- Predicates closed under addition

mergeInto-all : ∀ {P : Vec → Set} → (∀ {x y} → P x → P y → P (vplus x y)) →
  ∀ {e fs} → P e → All P fs → All P (mergeInto e fs)
mergeInto-all cl {e} {[]} pe [] = pe ∷ []
mergeInto-all cl {e} {f ∷ fs} pe (pf ∷ pfs) with cross e f Q.≟ 0ℚ
... | yes _ = cl pe pf ∷ pfs
... | no  _ = pe ∷ pf ∷ pfs

mergeAdj-all : ∀ {P : Vec → Set} → (∀ {x y} → P x → P y → P (vplus x y)) →
  ∀ {es} → All P es → All P (mergeAdj es)
mergeAdj-all cl []         = []
mergeAdj-all cl (pe ∷ pes) = mergeInto-all cl pe (mergeAdj-all cl pes)

mergeAdj-upper : ∀ {es} → All Upper es → All Upper (mergeAdj es)
mergeAdj-upper = mergeAdj-all {P = Upper} upper-add

sorted-add : ∀ {e x y} → Sorted e x → Sorted e y → Sorted e (vplus x y)
sorted-add {e} {x} {y} sx sy = subst (0ℚ ≤_) (sym (cross-vplusʳ e x y)) (add-nn {cross e x} {cross e y} sx sy)
  where
  add-nn : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  add-nn {a} {b} h k = subst (_≤ a + b) (Q.+-identityˡ 0ℚ) (Q.+-mono-≤ h k)

mergeAdj-sorted : ∀ {e es} → All (Sorted e) es → All (Sorted e) (mergeAdj es)
mergeAdj-sorted {e} = mergeAdj-all {P = Sorted e} (λ {x y} → sorted-add {e} {x} {y})

------------------------------------------------------------------------
-- Strictness

private
  strictify : ∀ {c} → 0ℚ ≤ c → ¬ (c ≡ 0ℚ) → 0ℚ < c
  strictify {c} h n with Q.<-cmp 0ℚ c
  ... | tri< lt _ _ = lt
  ... | tri≈ _ eq _ = ⊥-elim (n (sym eq))
  ... | tri> _ _ gt = ⊥-elim (Q.≤⇒≯ h gt)

  comb : ∀ {e f xs} → All (Sorted e) xs → All (Strict f) xs → All (Strict (vplus e f)) xs
  comb [] [] = []
  comb {e} {f} {x ∷ xs} (s ∷ ss) (t ∷ ts) =
    subst (0ℚ <_) (sym (cross-vplusˡ e f x)) (pos-sum″ {cross e x} {cross f x} s t) ∷ comb {e} {f} {xs} ss ts

  trans-all : ∀ {e f xs} → Upper e → Upper f → All Upper xs → Strict e f → All (Strict f) xs → All (Strict e) xs
  trans-all ue uf [] A [] = []
  trans-all ue uf (ux ∷ uxs) A (B ∷ Bs) = strict-trans ue uf ux A B ∷ trans-all ue uf uxs A Bs

mergeInto-strict : ∀ {e fs} → Upper e → All Upper fs → All (Sorted e) fs → AllPairs Strict fs →
  AllPairs Strict (mergeInto e fs)
mergeInto-strict ue [] [] [] = [] ∷ []
mergeInto-strict {e} {f ∷ fs} ue (uf ∷ ufs) (s ∷ ss) (hs ∷ tl) with cross e f Q.≟ 0ℚ
... | yes _ = comb {e} {f} {fs} ss hs ∷ tl
... | no n  = (strictify s n ∷ trans-all ue uf ufs (strictify s n) hs) ∷ (hs ∷ tl)

mergeAdj-strict : ∀ {es} → All Upper es → AllPairs Sorted es → AllPairs Strict (mergeAdj es)
mergeAdj-strict [] [] = []
mergeAdj-strict {e ∷ es} (ue ∷ ues) (hs ∷ tl) =
  mergeInto-strict {e} {mergeAdj es} ue (mergeAdj-upper ues) (mergeAdj-sorted {e} {es} hs) (mergeAdj-strict ues tl)

------------------------------------------------------------------------
-- Absolute projections are additive on parallel edges

private
  same-sign : ∀ {a b} → 0ℚ ≤ a * b → (0ℚ ≤ a × 0ℚ ≤ b) ⊎ (a ≤ 0ℚ × b ≤ 0ℚ)
  same-sign {a} {b} h with Q.<-cmp a 0ℚ | Q.≤-total 0ℚ b
  ... | tri≈ _ eq _ | inj₁ 0≤b = inj₁ (Q.≤-reflexive (sym eq) , 0≤b)
  ... | tri≈ _ eq _ | inj₂ b≤0 = inj₂ (Q.≤-reflexive eq , b≤0)
  ... | tri> _ _ 0<a | inj₁ 0≤b = inj₁ (Q.<⇒≤ 0<a , 0≤b)
  ... | tri> _ _ 0<a | inj₂ b≤0 with Q.<-cmp b 0ℚ
  ...   | tri< b<0 _ _ = contradiction (Q.negative⁻¹ (a * b) {{Q.pos*neg⇒neg a {{positive 0<a}} b {{negative b<0}}}}) (Q.≤⇒≯ h)
  ...   | tri≈ _ eq _ = inj₁ (Q.<⇒≤ 0<a , Q.≤-reflexive (sym eq))
  ...   | tri> _ _ 0<b = inj₁ (Q.<⇒≤ 0<a , Q.<⇒≤ 0<b)
  same-sign {a} {b} h | tri< a<0 _ _ | inj₂ b≤0 = inj₂ (Q.<⇒≤ a<0 , b≤0)
  same-sign {a} {b} h | tri< a<0 _ _ | inj₁ 0≤b with Q.<-cmp 0ℚ b
  ... | tri< 0<b _ _ = contradiction (Q.negative⁻¹ (a * b) {{Q.neg*pos⇒neg a {{negative a<0}} b {{positive 0<b}}}}) (Q.≤⇒≯ h)
  ... | tri≈ _ eq _ = inj₂ (Q.<⇒≤ a<0 , Q.≤-reflexive (sym eq))
  ... | tri> _ _ b<0 = inj₂ (Q.<⇒≤ a<0 , Q.<⇒≤ b<0)

  abs-nonpos : ∀ {p} → p ≤ 0ℚ → ∣ p ∣ ≡ - p
  abs-nonpos {p} h = trans (sym (Q.∣-p∣≡∣p∣ p)) (Q.0≤p⇒∣p∣≡p (Q.neg-antimono-≤ h))

  abs-add : ∀ {a b} → 0ℚ ≤ a * b → ∣ a + b ∣ ≡ ∣ a ∣ + ∣ b ∣
  abs-add {a} {b} h with same-sign h
  ... | inj₁ (0≤a , 0≤b) = trans (Q.0≤p⇒∣p∣≡p (nn+ 0≤a 0≤b))
      (cong₂ _+_ (sym (Q.0≤p⇒∣p∣≡p 0≤a)) (sym (Q.0≤p⇒∣p∣≡p 0≤b)))
    where nn+ : 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
          nn+ x y = subst (_≤ a + b) (Q.+-identityˡ 0ℚ) (Q.+-mono-≤ x y)
  ... | inj₂ (a≤0 , b≤0) = trans (abs-nonpos (np+ a≤0 b≤0))
      (trans (lem a b) (cong₂ _+_ (sym (abs-nonpos a≤0)) (sym (abs-nonpos b≤0))))
    where np+ : a ≤ 0ℚ → b ≤ 0ℚ → a + b ≤ 0ℚ
          np+ x y = subst (a + b ≤_) (Q.+-identityˡ 0ℚ) (Q.+-mono-≤ x y)
          lem : ∀ a b → - (a + b) ≡ - a + - b
          lem = solve-∀

  nonneg-from-prod : ∀ {n x} → 0ℚ < n → 0ℚ ≤ x * n → 0ℚ ≤ x
  nonneg-from-prod {n} {x} 0<n h with Q.<-cmp x 0ℚ
  ... | tri< x<0 _ _ = contradiction (Q.negative⁻¹ (x * n) {{Q.neg*pos⇒neg x {{negative x<0}} n {{positive 0<n}}}}) (Q.≤⇒≯ h)
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym eq)
  ... | tri> _ _ gt = Q.<⇒≤ gt

-- Two parallel Upper vectors have projections of the same sign.
proj-nonneg : ∀ u {e f} → Upper e → Upper f → cross e f ≡ 0ℚ → 0ℚ ≤ dot u e * dot u f
proj-nonneg u {e} {f} ue uf c = nonneg-from-prod (norm-pos ue) (subst (0ℚ ≤_) (sym eq) rhs≥0)
  where
  key : ∀ u₁ u₂ e₁ e₂ f₁ f₂ →
    ((u₁ * e₁ + u₂ * e₂) * (u₁ * f₁ + u₂ * f₂)) * (e₁ * e₁ + e₂ * e₂)
    ≡ (e₁ * f₁ + e₂ * f₂) * ((u₁ * e₁ + u₂ * e₂) * (u₁ * e₁ + u₂ * e₂))
      + ((u₁ * e₁ + u₂ * e₂) * (e₁ * u₂ - e₂ * u₁)) * (e₁ * f₂ - e₂ * f₁)
  key = solve-∀
  eq : (dot u e * dot u f) * dot e e ≡ dot e f * (dot u e * dot u e) + 0ℚ
  eq = trans (key (proj₁ u) (proj₂ u) (proj₁ e) (proj₂ e) (proj₁ f) (proj₂ f))
        (cong (dot e f * (dot u e * dot u e) +_) (trans (cong ((dot u e * cross e u) *_) c) (Q.*-zeroʳ (dot u e * cross e u))))
  rhs≥0 : 0ℚ ≤ dot e f * (dot u e * dot u e) + 0ℚ
  rhs≥0 = subst (_≤ dot e f * (dot u e * dot u e) + 0ℚ) (Q.+-identityˡ 0ℚ)
    (Q.+-mono-≤ (nn* (Q.<⇒≤ (par-dot-pos ue uf c)) (0≤sq (dot u e))) (Q.≤-refl {0ℚ}))

mergeInto-abs : ∀ u {e fs} → Upper e → All Upper fs →
  absSum (map (dot u) (mergeInto e fs)) ≡ absSum (map (dot u) (e ∷ fs))
mergeInto-abs u {e} {[]} ue [] = refl
mergeInto-abs u {e} {f ∷ fs} ue (uf ∷ ufs) with cross e f Q.≟ 0ℚ
... | no _  = refl
... | yes c = trans (cong (_+ absSum (map (dot u) fs)) (trans (cong ∣_∣ (dot-vplus u e f)) (abs-add {dot u e} {dot u f} (proj-nonneg u ue uf c))))
    (Q.+-assoc ∣ dot u e ∣ ∣ dot u f ∣ (absSum (map (dot u) fs)))

mergeAdj-abs : ∀ u {es} → All Upper es → absSum (map (dot u) (mergeAdj es)) ≡ absSum (map (dot u) es)
mergeAdj-abs u [] = refl
mergeAdj-abs u {e ∷ es} (ue ∷ ues) =
  trans (mergeInto-abs u ue (mergeAdj-upper ues)) (cong (∣ dot u e ∣ +_) (mergeAdj-abs u ues))
