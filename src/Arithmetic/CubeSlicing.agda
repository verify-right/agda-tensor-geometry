{-# OPTIONS --safe --without-K #-}
-- Rational affine forms ℓ(x) = Σ wᵢxᵢ − c on the Boolean cube, and the
-- slicing predicate: ℓ changes strict sign across the edge x — x⊕i.
module Arithmetic.CubeSlicing where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _<_; positive; negative; Positive; Negative)
import Data.Rational.Properties as R
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Arithmetic.CubeBasics
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)

-- Σ wᵢxᵢ, reading true as 1.
lin : ∀ {n} → Vec ℚ n → Cube n → ℚ
lin []       []       = 0ℚ
lin (w ∷ ws) (b ∷ x) = (if b then w else 0ℚ) + lin ws x

-- ℓ(x) = Σ wᵢxᵢ − c.
ℓ : ∀ {n} → Vec ℚ n → ℚ → Cube n → ℚ
ℓ w c x = lin w x - c

-- Signed edge increment: ℓ(x⊕i) − ℓ(x) = ∓ wᵢ.
Δ : ∀ {n} → Vec ℚ n → Fin n → Cube n → ℚ
Δ (w ∷ ws) zero    (b ∷ x) = if b then - w else w
Δ (w ∷ ws) (suc i) (b ∷ x) = Δ ws i x

private
  l₁ : ∀ L w → 0ℚ + L ≡ (w + L) + - w
  l₁ = solve-∀
  l₂ : ∀ L w → w + L ≡ (0ℚ + L) + w
  l₂ = solve-∀
  l₃ : ∀ a L d → a + (L + d) ≡ (a + L) + d
  l₃ = solve-∀
  l₄ : ∀ L d c → (L + d) - c ≡ (L - c) + d
  l₄ = solve-∀

lin-flip : ∀ {n} (w : Vec ℚ n) (i : Fin n) (x : Cube n) → lin w (flip i x) ≡ lin w x + Δ w i x
lin-flip (w ∷ ws) zero    (true  ∷ x) = l₁ (lin ws x) w
lin-flip (w ∷ ws) zero    (false ∷ x) = l₂ (lin ws x) w
lin-flip (w ∷ ws) (suc i) (b ∷ x) =
  trans (cong ((if b then w else 0ℚ) +_) (lin-flip ws i x))
        (l₃ (if b then w else 0ℚ) (lin ws x) (Δ ws i x))

Δ-± : ∀ {n} (w : Vec ℚ n) (i : Fin n) (x : Cube n) →
      (Δ w i x ≡ lookup w i) ⊎ (Δ w i x ≡ - lookup w i)
Δ-± (w ∷ ws) zero    (true  ∷ x) = inj₂ refl
Δ-± (w ∷ ws) zero    (false ∷ x) = inj₁ refl
Δ-± (w ∷ ws) (suc i) (b ∷ x)     = Δ-± ws i x

ℓ-flip : ∀ {n} (w : Vec ℚ n) c (i : Fin n) (x : Cube n) → ℓ w c (flip i x) ≡ ℓ w c x + Δ w i x
ℓ-flip w c i x = trans (cong (_- c) (lin-flip w i x))
  (l₄ (lin w x) (Δ w i x) c)

-- A zero weight is never crossed.
Δ-zero : ∀ {n} (w : Vec ℚ n) (i : Fin n) (x : Cube n) → lookup w i ≡ 0ℚ → Δ w i x ≡ 0ℚ
Δ-zero w i x z with Δ-± w i x
... | inj₁ e = trans e z
... | inj₂ e = trans e (trans (cong -_ z) refl)

-- sliced: strict sign change along direction i.
Sliced : ∀ {n} → Vec ℚ n → ℚ → Cube n → Fin n → Set
Sliced w c x i = ℓ w c x * ℓ w c (flip i x) < 0ℚ

sliced-sym : ∀ {n} (w : Vec ℚ n) c (x : Cube n) i → Sliced w c x i → Sliced w c (flip i x) i
sliced-sym w c x i s rewrite flip-flip i x | R.*-comm (ℓ w c x) (ℓ w c (flip i x)) = s

sliced? : ∀ {n} (w : Vec ℚ n) c (x : Cube n) i → Dec (Sliced w c x i)
sliced? w c x i = (ℓ w c x * ℓ w c (flip i x)) R.<? 0ℚ

-- Sign of a rational.
sgn : ℚ → Sign
sgn q with R.<-cmp q 0ℚ
... | tri< _ _ _ = ⊖
... | tri≈ _ _ _ = 0s
... | tri> _ _ _ = ⊕

sgn-neg : ∀ {q} → q < 0ℚ → sgn q ≡ ⊖
sgn-neg {q} q<0 with R.<-cmp q 0ℚ
... | tri< _ _ _ = refl
... | tri≈ _ e _ = ⊥-elim (R.<-irrefl e q<0)
... | tri> _ _ p = ⊥-elim (R.<-asym q<0 p)

sgn-pos : ∀ {q} → 0ℚ < q → sgn q ≡ ⊕
sgn-pos {q} 0<q with R.<-cmp q 0ℚ
... | tri< p _ _ = ⊥-elim (R.<-asym 0<q p)
... | tri≈ _ e _ = ⊥-elim (R.<-irrefl (sym e) 0<q)
... | tri> _ _ _ = refl

private
  pos-mul : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
  pos-mul {a} {b} pa pb = R.positive⁻¹ (a * b) {{R.pos*pos⇒pos a {{positive pa}} b {{positive pb}}}}
  neg-mul : ∀ {a b} → a < 0ℚ → b < 0ℚ → 0ℚ < a * b
  neg-mul {a} {b} na nb = R.positive⁻¹ (a * b) {{R.neg*neg⇒pos a {{negative na}} b {{negative nb}}}}

-- A sliced edge has strictly opposite signs at its endpoints.
sliced-signs : ∀ {a b} → a * b < 0ℚ → (0ℚ < a × b < 0ℚ) ⊎ (a < 0ℚ × 0ℚ < b)
sliced-signs {a} {b} ab<0 with R.<-cmp a 0ℚ | R.<-cmp b 0ℚ
... | tri< na _ _ | tri< nb _ _ = ⊥-elim (R.<-asym ab<0 (neg-mul na nb))
... | tri< na _ _ | tri> _ _ pb = inj₂ (na , pb)
... | tri> _ _ pa | tri< nb _ _ = inj₁ (pa , nb)
... | tri> _ _ pa | tri> _ _ pb = ⊥-elim (R.<-asym ab<0 (pos-mul pa pb))
... | tri≈ _ e _ | _ = ⊥-elim (R.<-irrefl (trans (cong (_* b) e) (R.*-zeroˡ b)) ab<0)
... | _ | tri≈ _ e _ = ⊥-elim (R.<-irrefl (trans (cong (a *_) e) (R.*-zeroʳ a)) ab<0)

sliced-sgn : ∀ {n} (w : Vec ℚ n) c (x : Cube n) i → Sliced w c x i →
  (sgn (ℓ w c x) ≡ ⊕ × sgn (ℓ w c (flip i x)) ≡ ⊖) ⊎ (sgn (ℓ w c x) ≡ ⊖ × sgn (ℓ w c (flip i x)) ≡ ⊕)
sliced-sgn w c x i s with sliced-signs s
... | inj₁ (pa , nb) = inj₁ (sgn-pos pa , sgn-neg nb)
... | inj₂ (na , pb) = inj₂ (sgn-neg na , sgn-pos pb)

-- Direction i with weight 0 is never sliced.
not-sliced-zero : ∀ {n} (w : Vec ℚ n) c (x : Cube n) i → lookup w i ≡ 0ℚ → ¬ Sliced w c x i
not-sliced-zero w c x i z s with sliced-signs {ℓ w c x} {ℓ w c x} (subst (λ t → ℓ w c x * t < 0ℚ) eq s)
  where
  eq : ℓ w c (flip i x) ≡ ℓ w c x
  eq = trans (ℓ-flip w c i x) (trans (cong (ℓ w c x +_) (Δ-zero w i x z)) (R.+-identityʳ (ℓ w c x)))
... | inj₁ (pa , nb) = R.<-asym pa nb
... | inj₂ (na , pb) = R.<-asym na pb
