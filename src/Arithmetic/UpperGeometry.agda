{-# OPTIONS --safe --without-K #-}
-- Elementary geometry of vectors in the half-open upper half-plane
-- (`Upper`, Arithmetic.ProjectionChain): linearity of dot and cross, closure
-- of Upper under addition, and the sign of dot and cross for parallel and
-- sorted vectors.
--
-- Theorem `par-dot-pos`.   Upper e, Upper f, cross e f = 0 ⇒ 0 < dot e f.
-- Theorem `norm-pos`.      Upper e ⇒ 0 < dot e e.
-- Theorem `strict-trans`.  Upper e, f, x, 0 < cross e f, 0 < cross f x ⇒ 0 < cross e x.
-- Theorem `par-trans`.     e ≠ 0, cross e f = 0 = cross e h ⇒ cross f h = 0
--                          (from cross e f · h + cross f h · e + cross h e · f = 0).
-- Theorem `par-eq`.        cross e g = 0, dot e g = dot e e, e ≠ 0 ⇒ g = e
--                          (Lagrange: dot² + cross² = |e|²|g − e|²... applied to g − e).
module Arithmetic.UpperGeometry where

open import Arithmetic.ProjectionChain using (Vec; dot; cross; neg; Upper; Sorted)
open import Arithmetic.PolygonMerge using (vplus; cross-flip)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_,_; _×_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_; nonNegative; positive; negative; nonPositive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

Strict : Vec → Vec → Set
Strict x y = 0ℚ < cross x y

------------------------------------------------------------------------
-- Sign helpers

nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

pp* : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
pp* {a} {b} ha hb = Q.positive⁻¹ (a * b) {{Q.pos*pos⇒pos a {{positive ha}} b {{positive hb}}}}

0≤upper₂ : ∀ {x} → Upper x → 0ℚ ≤ proj₂ x
0≤upper₂ (inj₁ h)          = Q.<⇒≤ h
0≤upper₂ (inj₂ (refl , _)) = Q.≤-refl

-- Dividing a positive product by a positive factor.
pos-div : ∀ {a b} → 0ℚ < a → 0ℚ < a * b → 0ℚ < b
pos-div {a} {b} 0<a h with Q.<-cmp b 0ℚ
... | tri< b<0 _ _ = ⊥-elim (Q.<-asym h
      (Q.negative⁻¹ (a * b) {{Q.pos*neg⇒neg a {{positive 0<a}} b {{negative b<0}}}}))
... | tri≈ _ eq _ = ⊥-elim (Q.<-irrefl (sym (trans (cong (a *_) eq) (Q.*-zeroʳ a))) h)
... | tri> _ _ gt = gt

-- Quotient by a positive rational.
quot : ∀ {n} → 0ℚ < n → ∀ x → Σ ℚ λ s → s * n ≡ x
quot {n} 0<n x = x * (1/ n) , trans (cong (_* n) (Q.*-comm x (1/ n))) (trans (Q.*-assoc (1/ n) x n)
  (trans (cong (1/ n *_) (Q.*-comm x n)) (trans (sym (Q.*-assoc (1/ n) n x))
    (trans (cong (_* x) (Q.*-inverseˡ n)) (Q.*-identityˡ x)))))
  where instance _ = Q.pos⇒nonZero n {{positive 0<n}}

0≤sq : ∀ a → 0ℚ ≤ a * a
0≤sq a with Q.≤-total 0ℚ a
... | inj₁ h = nn* h h
... | inj₂ h = Q.≤-trans (nn* h′ h′) (Q.≤-reflexive (lem a))
  where
  h′ : 0ℚ ≤ - a
  h′ = Q.neg-antimono-≤ h
  lem : ∀ a → (- a) * (- a) ≡ a * a
  lem = solve-∀

------------------------------------------------------------------------
-- Linearity

dot-vplus : ∀ u e f → dot u (vplus e f) ≡ dot u e + dot u f
dot-vplus (u₁ , u₂) (e₁ , e₂) (f₁ , f₂) = lem u₁ u₂ e₁ e₂ f₁ f₂
  where
  lem : ∀ u₁ u₂ e₁ e₂ f₁ f₂ → u₁ * (e₁ + f₁) + u₂ * (e₂ + f₂) ≡ (u₁ * e₁ + u₂ * e₂) + (u₁ * f₁ + u₂ * f₂)
  lem = solve-∀

cross-vplusʳ : ∀ e f g → cross e (vplus f g) ≡ cross e f + cross e g
cross-vplusʳ (e₁ , e₂) (f₁ , f₂) (g₁ , g₂) = lem e₁ e₂ f₁ f₂ g₁ g₂
  where
  lem : ∀ e₁ e₂ f₁ f₂ g₁ g₂ → e₁ * (f₂ + g₂) - e₂ * (f₁ + g₁) ≡ (e₁ * f₂ - e₂ * f₁) + (e₁ * g₂ - e₂ * g₁)
  lem = solve-∀

cross-vplusˡ : ∀ e f g → cross (vplus e f) g ≡ cross e g + cross f g
cross-vplusˡ (e₁ , e₂) (f₁ , f₂) (g₁ , g₂) = lem e₁ e₂ f₁ f₂ g₁ g₂
  where
  lem : ∀ e₁ e₂ f₁ f₂ g₁ g₂ → (e₁ + f₁) * g₂ - (e₂ + f₂) * g₁ ≡ (e₁ * g₂ - e₂ * g₁) + (f₁ * g₂ - f₂ * g₁)
  lem = solve-∀

cross-self : ∀ e → cross e e ≡ 0ℚ
cross-self (a , b) = lem a b
  where
  lem : ∀ a b → a * b - b * a ≡ 0ℚ
  lem = solve-∀

------------------------------------------------------------------------
-- Upper

upper-add : ∀ {x y} → Upper x → Upper y → Upper (vplus x y)
upper-add {x₁ , x₂} {y₁ , y₂} (inj₁ a) (inj₁ b) = inj₁ (subst (_< x₂ + y₂) (Q.+-identityˡ 0ℚ) (Q.+-mono-< a b))
upper-add {x₁ , x₂} {y₁ , y₂} (inj₁ a) (inj₂ (refl , _)) = inj₁ (subst (0ℚ <_) (sym (Q.+-identityʳ x₂)) a)
upper-add {x₁ , x₂} {y₁ , y₂} (inj₂ (refl , _)) (inj₁ b) = inj₁ (subst (0ℚ <_) (sym (Q.+-identityˡ y₂)) b)
upper-add {x₁ , x₂} {y₁ , y₂} (inj₂ (refl , a)) (inj₂ (refl , b)) =
  inj₂ (Q.+-identityˡ 0ℚ , subst (_< x₁ + y₁) (Q.+-identityˡ 0ℚ) (Q.+-mono-< a b))

-- The squared norm of an Upper vector is positive.
norm-pos : ∀ {e} → Upper e → 0ℚ < dot e e
norm-pos {a , b} (inj₁ 0<b) =
  subst (_< a * a + b * b) (Q.+-identityˡ 0ℚ) (Q.+-mono-≤-< (0≤sq a) (pp* 0<b 0<b))
norm-pos {a , .0ℚ} (inj₂ (refl , 0<a)) =
  subst (_< a * a + 0ℚ * 0ℚ) (Q.+-identityˡ 0ℚ) (Q.+-mono-<-≤ (pp* 0<a 0<a) (0≤sq 0ℚ))

-- A nonnegative factor of a positive product.
pos-from-prod : ∀ {a b} → 0ℚ ≤ a → 0ℚ < a * b → 0ℚ < b
pos-from-prod {a} {b} 0≤a h with Q.<-cmp b 0ℚ
... | tri< b<0 _ _ = contradiction h (Q.≤⇒≯ (Q.nonPositive⁻¹ (a * b)
      {{Q.nonNeg*nonPos⇒nonPos a {{nonNegative 0≤a}} b {{nonPositive (Q.<⇒≤ b<0)}}}}))
... | tri≈ _ eq _ = contradiction (subst (0ℚ <_) (trans (cong (a *_) eq) (Q.*-zeroʳ a)) h) (Q.<-irrefl refl)
... | tri> _ _ gt = gt

mul-zero : ∀ {n x} → 0ℚ < n → n * x ≡ 0ℚ → x ≡ 0ℚ
mul-zero {n} {x} 0<n h with Q.<-cmp x 0ℚ
... | tri< x<0 _ _ = contradiction (subst (_< 0ℚ) h refl′) (Q.<-irrefl refl)
  where
  refl′ : n * x < 0ℚ
  refl′ = Q.negative⁻¹ (n * x) {{Q.pos*neg⇒neg n {{positive 0<n}} x {{negative x<0}}}}
... | tri≈ _ eq _ = eq
... | tri> _ _ 0<x = contradiction (subst (0ℚ <_) h (pp* 0<n 0<x)) (Q.<-irrefl refl)

sub-zero : ∀ {x y} → x - y ≡ 0ℚ → x ≡ y
sub-zero {x} {y} h = trans (lem x y) (trans (cong (_+ y) h) (Q.+-identityˡ y))
  where
  lem : ∀ x y → x ≡ (x - y) + y
  lem = solve-∀

-- Parallel Upper vectors point the same way.
par-dot-pos : ∀ {e f} → Upper e → Upper f → cross e f ≡ 0ℚ → 0ℚ < dot e f
par-dot-pos {e₁ , e₂} {f₁ , f₂} (inj₁ 0<e₂) (inj₁ 0<f₂) c =
  pos-div 0<e₂ (subst (0ℚ <_) (sym (trans (Q.*-comm e₂ _) eq)) (pp* 0<f₂ (norm-pos {e₁ , e₂} (inj₁ 0<e₂))))
  where
  lem : ∀ e₁ e₂ f₁ f₂ → (e₁ * f₁ + e₂ * f₂) * e₂ ≡ f₂ * (e₁ * e₁ + e₂ * e₂) + (- e₁) * (e₁ * f₂ - e₂ * f₁)
  lem = solve-∀
  eq : (e₁ * f₁ + e₂ * f₂) * e₂ ≡ f₂ * (e₁ * e₁ + e₂ * e₂)
  eq = trans (lem e₁ e₂ f₁ f₂) (trans (cong (f₂ * (e₁ * e₁ + e₂ * e₂) +_) (trans (cong ((- e₁) *_) c) (Q.*-zeroʳ (- e₁)))) (Q.+-identityʳ _))
par-dot-pos {e₁ , e₂} {f₁ , .0ℚ} (inj₁ 0<e₂) (inj₂ (refl , 0<f₁)) c =
  ⊥-elim (Q.<-irrefl refl (subst (_< 0ℚ) c′ (Q.neg-antimono-< (pp* 0<e₂ 0<f₁))))
  where
  lem : ∀ e₁ t → e₁ * 0ℚ - t ≡ - t
  lem = solve-∀
  c′ : - (e₂ * f₁) ≡ 0ℚ
  c′ = trans (sym (lem e₁ (e₂ * f₁))) c
par-dot-pos {e₁ , .0ℚ} {f₁ , f₂} (inj₂ (refl , 0<e₁)) (inj₁ 0<f₂) c =
  ⊥-elim (Q.<-irrefl (sym c′) (pp* 0<e₁ 0<f₂))
  where
  lem : ∀ e₁ f₁ f₂ → e₁ * f₂ - 0ℚ * f₁ ≡ e₁ * f₂
  lem = solve-∀
  c′ : e₁ * f₂ ≡ 0ℚ
  c′ = trans (sym (lem e₁ f₁ f₂)) c
par-dot-pos {e₁ , .0ℚ} {f₁ , .0ℚ} (inj₂ (refl , 0<e₁)) (inj₂ (refl , 0<f₁)) c =
  subst (_< e₁ * f₁ + 0ℚ * 0ℚ) (Q.+-identityˡ 0ℚ) (Q.+-mono-<-≤ (pp* 0<e₁ 0<f₁) (0≤sq 0ℚ))

-- Transitivity of the strict angular order on Upper.
pos-sum′ : ∀ {a b} → 0ℚ < a → 0ℚ ≤ b → 0ℚ < a + b
pos-sum′ {a} {b} h k = subst (_< a + b) (Q.+-identityˡ 0ℚ) (Q.+-mono-<-≤ h k)
pos-sum″ : ∀ {a b} → 0ℚ ≤ a → 0ℚ < b → 0ℚ < a + b
pos-sum″ {a} {b} h k = subst (_< a + b) (Q.+-identityˡ 0ℚ) (Q.+-mono-≤-< h k)

private
  strict-rhs : ∀ e₁ e₂ f₁ f₂ x₁ x₂ → Upper (e₁ , e₂) → Upper (f₁ , f₂) → Upper (x₁ , x₂) →
    0ℚ < e₁ * f₂ - e₂ * f₁ → 0ℚ < f₁ * x₂ - f₂ * x₁ →
    0ℚ < (e₁ * f₂ - e₂ * f₁) * x₂ + (f₁ * x₂ - f₂ * x₁) * e₂
  strict-rhs e₁ e₂ f₁ f₂ x₁ x₂ ue uf ux A B with ue
  ... | inj₁ 0<e₂ = pos-sum″ (nn* (Q.<⇒≤ A) (0≤upper₂ ux)) (pp* B 0<e₂)
  ... | inj₂ (refl , 0<e₁) with ux
  ...   | inj₁ 0<x₂ = pos-sum′ (pp* A 0<x₂) (nn* (Q.<⇒≤ B) Q.≤-refl)
  ...   | inj₂ (refl , 0<x₁) = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans B (Q.≤-trans (Q.≤-reflexive (lem f₁ f₂ x₁)) (Q.neg-antimono-≤ (nn* (0≤upper₂ uf) (Q.<⇒≤ 0<x₁))))))
    where
    lem : ∀ f₁ f₂ x₁ → f₁ * 0ℚ - f₂ * x₁ ≡ - (f₂ * x₁)
    lem = solve-∀

strict-trans : ∀ {e f x} → Upper e → Upper f → Upper x → Strict e f → Strict f x → Strict e x
strict-trans {e₁ , e₂} {f₁ , f₂} {x₁ , x₂} ue uf ux A B =
  pos-from-prod (0≤upper₂ uf) (subst (0ℚ <_) (sym (plucker e₁ e₂ f₁ f₂ x₁ x₂)) (strict-rhs e₁ e₂ f₁ f₂ x₁ x₂ ue uf ux A B))
  where
  plucker : ∀ x₁ x₂ y₁ y₂ z₁ z₂ →
    y₂ * (x₁ * z₂ - x₂ * z₁) ≡ (x₁ * y₂ - x₂ * y₁) * z₂ + (y₁ * z₂ - y₂ * z₁) * x₂
  plucker = solve-∀

-- Parallel vectors are transitive through a nonzero vector.
par-trans : ∀ {e f h} → Upper e → cross e f ≡ 0ℚ → cross e h ≡ 0ℚ → cross f h ≡ 0ℚ
par-trans {e₁ , e₂} {f₁ , f₂} {h₁ , h₂} ue c₁ c₂ = mul-zero (norm-pos ue)
  (trans (gen 0ℚ 0ℚ (sym c₂) (sym c₁)) (zero-lem f₁ f₂ h₁ h₂ e₁ e₂))
  where
  gen : ∀ a b → a ≡ e₁ * h₂ - e₂ * h₁ → b ≡ e₁ * f₂ - e₂ * f₁ →
    (e₁ * e₁ + e₂ * e₂) * (f₁ * h₂ - f₂ * h₁) ≡
    e₁ * (a * f₁ + (- b) * h₁) + e₂ * (a * f₂ + (- b) * h₂)
  gen .(e₁ * h₂ - e₂ * h₁) .(e₁ * f₂ - e₂ * f₁) refl refl = lem e₁ e₂ f₁ f₂ h₁ h₂
    where
    lem : ∀ e₁ e₂ f₁ f₂ h₁ h₂ →
      (e₁ * e₁ + e₂ * e₂) * (f₁ * h₂ - f₂ * h₁) ≡
      e₁ * ((e₁ * h₂ - e₂ * h₁) * f₁ + (- (e₁ * f₂ - e₂ * f₁)) * h₁)
      + e₂ * ((e₁ * h₂ - e₂ * h₁) * f₂ + (- (e₁ * f₂ - e₂ * f₁)) * h₂)
    lem = solve-∀
  zero-lem : ∀ f₁ f₂ h₁ h₂ e₁ e₂ → e₁ * (0ℚ * f₁ + (- 0ℚ) * h₁) + e₂ * (0ℚ * f₂ + (- 0ℚ) * h₂) ≡ 0ℚ
  zero-lem = solve-∀

-- Equal projections along and across e force equal vectors.
par-eq : ∀ {e g} → Upper e → cross e g ≡ 0ℚ → dot e g ≡ dot e e → g ≡ e
par-eq {e₁ , e₂} {g₁ , g₂} ue c d =
  cong₂ _,_ (sub-zero (mul-zero (norm-pos ue) (trans (gen1 n 0ℚ (sym d) (sym c)) (z1 n e₁ e₂))))
            (sub-zero (mul-zero (norm-pos ue) (trans (gen2 n 0ℚ (sym d) (sym c)) (z2 n e₁ e₂))))
  where
  n = e₁ * e₁ + e₂ * e₂
  gen1 : ∀ D C → D ≡ e₁ * g₁ + e₂ * g₂ → C ≡ e₁ * g₂ - e₂ * g₁ → n * (g₁ - e₁) ≡ e₁ * (D - n) - e₂ * C
  gen1 .(e₁ * g₁ + e₂ * g₂) .(e₁ * g₂ - e₂ * g₁) refl refl = r1 e₁ e₂ g₁ g₂
    where
    r1 : ∀ e₁ e₂ g₁ g₂ → (e₁ * e₁ + e₂ * e₂) * (g₁ - e₁) ≡ e₁ * ((e₁ * g₁ + e₂ * g₂) - (e₁ * e₁ + e₂ * e₂)) - e₂ * (e₁ * g₂ - e₂ * g₁)
    r1 = solve-∀
  gen2 : ∀ D C → D ≡ e₁ * g₁ + e₂ * g₂ → C ≡ e₁ * g₂ - e₂ * g₁ → n * (g₂ - e₂) ≡ e₂ * (D - n) + e₁ * C
  gen2 .(e₁ * g₁ + e₂ * g₂) .(e₁ * g₂ - e₂ * g₁) refl refl = r2 e₁ e₂ g₁ g₂
    where
    r2 : ∀ e₁ e₂ g₁ g₂ → (e₁ * e₁ + e₂ * e₂) * (g₂ - e₂) ≡ e₂ * ((e₁ * g₁ + e₂ * g₂) - (e₁ * e₁ + e₂ * e₂)) + e₁ * (e₁ * g₂ - e₂ * g₁)
    r2 = solve-∀
  z1 : ∀ n e₁ e₂ → e₁ * (n - n) - e₂ * 0ℚ ≡ 0ℚ
  z1 = solve-∀
  z2 : ∀ n e₁ e₂ → e₂ * (n - n) + e₁ * 0ℚ ≡ 0ℚ
  z2 = solve-∀
