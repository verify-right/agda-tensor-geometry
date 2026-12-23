{-# OPTIONS --safe --without-K #-}
-- Merging parallel edges preserves the perimeter.
--
-- Let e, f be Upper with cross e f = 0. Then f = s·e with s = ⟨e,f⟩/⟨e,e⟩ ≥ 0
-- and e + f = (1+s)·e. For a homogeneous length (Arithmetic.LengthHomogeneity)
-- ‖e + f‖ = (1+s)⊙‖e‖ = ‖e‖ + s⊙‖e‖ = ‖e‖ + ‖f‖.
--
-- Theorem `mergeAdj-Per`.  Per es p, all Upper ⇒ Per (mergeAdj es) p.
module Arithmetic.ParallelMergePer where

open import Arithmetic.ConvexSplit using (Point; scale)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.ParallelMerge
open import Arithmetic.PolygonMerge using (vplus)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; Upper)
open import Arithmetic.UpperGeometry
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; _×_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)

cancel-pos : ∀ {n x y} → 0ℚ < n → n * x ≡ n * y → x ≡ y
cancel-pos {n} {x} {y} 0<n h = sub-zero (mul-zero 0<n (trans (lem n x y) (trans (cong (_- n * y) h) (Q.+-inverseʳ (n * y)))))
  where
  lem : ∀ n x y → n * (x - y) ≡ n * x - n * y
  lem = solve-∀

-- f = s·e for parallel Upper e, f.
par-scale : ∀ {e f} → Upper e → Upper f → cross e f ≡ 0ℚ →
  Σ ℚ λ s → (0ℚ ≤ s) × (scale s e ≡ f)
par-scale {e₁ , e₂} {f₁ , f₂} ue uf c =
  s , Q.<⇒≤ 0<s , cong₂ _,_ (cancel-pos 0<n (trans c1 (sym d1))) (cancel-pos 0<n (trans c2 (sym d2)))
  where
  n = e₁ * e₁ + e₂ * e₂
  d = e₁ * f₁ + e₂ * f₂
  0<n : 0ℚ < n
  0<n = norm-pos ue
  qs : Σ ℚ λ s → s * n ≡ d
  qs = quot 0<n d
  s = proj₁ qs
  h : s * n ≡ d
  h = proj₂ qs
  0<s : 0ℚ < s
  0<s = pos-from-prod (Q.<⇒≤ 0<n) (subst (0ℚ <_) (sym (trans (Q.*-comm n s) h)) (par-dot-pos ue uf c))
  r1 : ∀ n s e₁ → n * (s * e₁) ≡ e₁ * (s * n)
  r1 = solve-∀
  c1 : n * (s * e₁) ≡ e₁ * d
  c1 = trans (r1 n s e₁) (cong (e₁ *_) h)
  c2 : n * (s * e₂) ≡ e₂ * d
  c2 = trans (r1 n s e₂) (cong (e₂ *_) h)
  r2 : ∀ e₁ e₂ f₁ f₂ → (e₁ * e₁ + e₂ * e₂) * f₁ ≡ e₁ * (e₁ * f₁ + e₂ * f₂) + (- e₂) * (e₁ * f₂ - e₂ * f₁)
  r2 = solve-∀
  r3 : ∀ e₁ e₂ f₁ f₂ → (e₁ * e₁ + e₂ * e₂) * f₂ ≡ e₂ * (e₁ * f₁ + e₂ * f₂) + e₁ * (e₁ * f₂ - e₂ * f₁)
  r3 = solve-∀
  d1 : n * f₁ ≡ e₁ * d
  d1 = trans (r2 e₁ e₂ f₁ f₂) (trans (cong (e₁ * d +_) (trans (cong ((- e₂) *_) c) (Q.*-zeroʳ (- e₂)))) (Q.+-identityʳ _))
  d2 : n * f₂ ≡ e₂ * d
  d2 = trans (r3 e₁ e₂ f₁ f₂) (trans (cong (e₂ * d +_) (trans (cong (e₁ *_) c) (Q.*-zeroʳ e₁))) (Q.+-identityʳ _))


private
  scale-1+ : ∀ e s → scale (1ℚ + s) e ≡ vplus e (scale s e)
  scale-1+ (x , y) s = cong₂ _,_ (lem x s) (lem y s)
    where
    lem : ∀ x s → (1ℚ + s) * x ≡ x + s * x
    lem = solve-∀

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G) (H : Homogeneous G L S) where
  open OrderedAbelianGroup G renaming (_+_ to _⊹_; _≤_ to _≤G_)
  open LengthLaws L
  open Scaling S
  open Homogeneous H

  merge-len : ∀ {e f a b} → Upper e → Upper f → cross e f ≡ 0ℚ → IsLen e a → IsLen f b →
    IsLen (vplus e f) (a ⊹ b)
  merge-len {e} {f} {a} {b} ue uf c le lf = main
    where
    ps = par-scale ue uf c
    s = proj₁ ps
    0≤s : 0ℚ ≤ s
    0≤s = proj₁ (proj₂ ps)
    eq : scale s e ≡ f
    eq = proj₂ (proj₂ ps)
    nn+ : 0ℚ ≤ 1ℚ + s
    nn+ = subst (_≤ 1ℚ + s) (Q.+-identityˡ 0ℚ) (Q.+-mono-≤ (Q.<⇒≤ (Q.positive⁻¹ 1ℚ)) 0≤s)
    L1 : IsLen (scale (1ℚ + s) e) ((1ℚ + s) ⊙ a)
    L1 = scale-len {1ℚ + s} {e} {a} nn+ le
    L2 : IsLen (scale s e) (s ⊙ a)
    L2 = scale-len {s} {e} {a} 0≤s le
    b≡ : b ≡ s ⊙ a
    b≡ = len-unique lf (subst (λ v → IsLen v (s ⊙ a)) eq L2)
    total : (1ℚ + s) ⊙ a ≡ a ⊹ b
    total = trans (⊙-+ 1ℚ s a) (cong₂ _⊹_ (⊙-one a) (sym b≡))
    v≡ : scale (1ℚ + s) e ≡ vplus e f
    v≡ = trans (scale-1+ e s) (cong (vplus e) eq)
    main : IsLen (vplus e f) (a ⊹ b)
    main = subst (λ v → IsLen v (a ⊹ b)) v≡ (subst (IsLen (scale (1ℚ + s) e)) total L1)

  mergeInto-Per : ∀ {e fs p} → Upper e → All Upper fs → Per G L (e ∷ fs) p → Per G L (mergeInto e fs) p
  mergeInto-Per {e} {[]} ue [] r = r
  mergeInto-Per {e} {f ∷ fs} ue (uf ∷ ufs) r with cross e f Q.≟ 0ℚ
  ... | no _ = r
  ... | yes c = yes-case c ue uf r
    where
    yes-case : ∀ {p} → cross e f ≡ 0ℚ → Upper e → Upper f → Per G L (e ∷ f ∷ fs) p → Per G L (vplus e f ∷ fs) p
    yes-case c ue uf (Per.cons {a = a} le (Per.cons {a = b} {p = q} lf r′)) =
      subst (Per G L (vplus e f ∷ fs)) (+-assoc a b q) (Per.cons (merge-len ue uf c le lf) r′)

  mergeAdj-Per : ∀ {es p} → All Upper es → Per G L es p → Per G L (mergeAdj es) p
  mergeAdj-Per [] Per.nil = Per.nil
  mergeAdj-Per {e ∷ es} (ue ∷ ues) (Per.cons l r) = mergeInto-Per ue (mergeAdj-upper ues) (Per.cons l (mergeAdj-Per ues r))
