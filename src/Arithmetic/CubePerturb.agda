{-# OPTIONS --safe --without-K #-}
-- Rational perturbation: for finitely many rational values there is
-- ε > 0 smaller than every nonzero value in absolute value, so adding ε
-- keeps nonzero signs and keeps strictly sliced edges sliced.
module Arithmetic.CubePerturb where

open import Data.Nat.Base using (ℕ; zero; suc; _^_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; ½; _+_; _*_; -_; _<_; _≤_; positive; negative; Positive; Negative)
import Data.Rational.Properties as R
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Unit.Base using (tt)
open import Arithmetic.CubeBasics
open import Arithmetic.CubeSlicing
open import Presentation.SubsetIndex using (enc; dec; dec-enc)

neg0 : - 0ℚ ≡ 0ℚ
neg0 = refl

neg-inv : ∀ q → - (- q) ≡ q
neg-inv = solve-∀

-- |q| > ε, written without absolute values.
Far : ℚ → ℚ → Set
Far ε q = (ε < q) ⊎ (q < - ε)

-- Every nonzero value of v is Far.
Good : ∀ {X : Set} → ℚ → (X → ℚ) → Set
Good ε v = ∀ x → v x ≢ 0ℚ → Far ε (v x)

Far-mono : ∀ {ε ε′ q} → ε′ ≤ ε → Far ε q → Far ε′ q
Far-mono ε′≤ε (inj₁ ε<q) = inj₁ (R.≤-<-trans ε′≤ε ε<q)
Far-mono ε′≤ε (inj₂ q<-ε) = inj₂ (R.<-≤-trans q<-ε (R.neg-antimono-≤ ε′≤ε))

Good-mono : ∀ {X : Set} {ε ε′} {v : X → ℚ} → ε′ ≤ ε → Good ε v → Good ε′ v
Good-mono le g x nz = Far-mono le (g x nz)

-- Smaller positive number than both.
min₂ : ∀ {a b} → 0ℚ < a → 0ℚ < b → ∃ λ c → 0ℚ < c × c ≤ a × c ≤ b
min₂ {a} {b} pa pb with R.≤-total a b
... | inj₁ a≤b = a , pa , R.≤-refl , a≤b
... | inj₂ b≤a = b , pb , b≤a , R.≤-refl

pos-mul : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
pos-mul {a} {b} pa pb = R.positive⁻¹ (a * b) {{R.pos*pos⇒pos a {{positive pa}} b {{positive pb}}}}

½<1 : ½ < 1ℚ
½<1 = toWitness {a? = ½ R.<? 1ℚ} tt

0<½ : 0ℚ < ½
0<½ = toWitness {a? = 0ℚ R.<? ½} tt

-- 0 < p < r
half-below : ∀ {r} → 0ℚ < r → ∃ λ p → 0ℚ < p × p < r
half-below {r} 0<r = r * ½ , pos-mul 0<r 0<½ ,
  subst (r * ½ <_) (R.*-identityʳ r) (R.*-monoʳ-<-pos r {{positive 0<r}} ½<1)

-- A positive number below |q| for q ≠ 0.
below : ∀ q → q ≢ 0ℚ → ∃ λ p → 0ℚ < p × Far p q
below q nz with R.<-cmp q 0ℚ
... | tri< q<0 _ _ with half-below (subst (_< - q) neg0 (R.neg-antimono-< q<0))
...   | p , 0<p , p<-q = p , 0<p , inj₂ (subst (_< - p) (neg-inv q) (R.neg-antimono-< p<-q))
below q nz | tri≈ _ e _ = ⊥-elim (nz e)
below q nz | tri> _ _ 0<q with half-below 0<q
... | p , 0<p , p<q = p , 0<p , inj₁ p<q

-- Finite families: some ε is below every nonzero |v i|.
good-fin : ∀ k (v : Fin k → ℚ) → ∃ λ ε → 0ℚ < ε × Good ε v
good-fin zero v = 1ℚ , toWitness {a? = 0ℚ R.<? 1ℚ} tt , λ ()
good-fin (suc k) v with good-fin k (λ i → v (suc i))
... | ε , 0<ε , g with v zero R.≟ 0ℚ
...   | yes z = ε , 0<ε , go
  where go : Good ε v
        go zero nz = ⊥-elim (nz z)
        go (suc i) nz = g i nz
...   | no nz with below (v zero) nz
...     | p , 0<p , far with min₂ 0<ε 0<p
...       | m , 0<m , m≤ε , m≤p = m , 0<m , go
  where go : Good m v
        go zero _ = Far-mono m≤p far
        go (suc i) nz′ = Far-mono m≤ε (g i nz′)

-- Several finite families.
good-fam : ∀ m k (v : Fin m → Fin k → ℚ) → ∃ λ ε → 0ℚ < ε × ∀ g → Good ε (v g)
good-fam zero k v = 1ℚ , toWitness {a? = 0ℚ R.<? 1ℚ} tt , λ ()
good-fam (suc m) k v with good-fam m k (λ g → v (suc g)) | good-fin k (v zero)
... | ε , 0<ε , gs | p , 0<p , gp with min₂ 0<ε 0<p
...   | c , 0<c , c≤ε , c≤p = c , 0<c , go
  where go : ∀ g → Good c (v g)
        go zero = Good-mono c≤p gp
        go (suc g) = Good-mono c≤ε (gs g)

-- Adding ε keeps strict signs; zeros become positive.
far-pos : ∀ {ε q} → 0ℚ < ε → ε < q → 0ℚ < q + ε
far-pos {ε} {q} 0<ε ε<q = R.<-trans 0<ε (subst (_< q + ε) (R.+-identityˡ ε) (R.+-monoˡ-< ε (R.<-trans 0<ε ε<q)))

far-neg : ∀ {ε q} → 0ℚ < ε → q < - ε → q + ε < 0ℚ
far-neg {ε} {q} 0<ε q<-ε = subst (q + ε <_) (R.+-inverseˡ ε) (R.+-monoˡ-< ε q<-ε)

far⁺ : ∀ {ε a} → 0ℚ < ε → 0ℚ < a → Far ε a → ε < a
far⁺ 0<ε 0<a (inj₁ h) = h
far⁺ {ε} 0<ε 0<a (inj₂ a<-ε) = ⊥-elim (R.<-asym 0<a (R.<-trans a<-ε (subst (- ε <_) neg0 (R.neg-antimono-< 0<ε))))

far⁻ : ∀ {ε a} → 0ℚ < ε → a < 0ℚ → Far ε a → a < - ε
far⁻ 0<ε a<0 (inj₂ h) = h
far⁻ 0<ε a<0 (inj₁ ε<a) = ⊥-elim (R.<-asym (R.<-trans 0<ε ε<a) a<0)

-- Sliced edges stay sliced.
sliced-perturb : ∀ {a b ε} → 0ℚ < ε → Far ε a → Far ε b → a * b < 0ℚ → (a + ε) * (b + ε) < 0ℚ
sliced-perturb {a} {b} {ε} 0<ε fa fb ab<0 with sliced-signs ab<0
... | inj₁ (0<a , b<0) = R.negative⁻¹ ((a + ε) * (b + ε)) {{R.pos*neg⇒neg (a + ε) {{positive (far-pos 0<ε (far⁺ 0<ε 0<a fa))}} (b + ε) {{negative (far-neg 0<ε (far⁻ 0<ε b<0 fb))}}}}
... | inj₂ (a<0 , 0<b) = R.negative⁻¹ ((a + ε) * (b + ε)) {{R.neg*pos⇒neg (a + ε) {{negative (far-neg 0<ε (far⁻ 0<ε a<0 fa))}} (b + ε) {{positive (far-pos 0<ε (far⁺ 0<ε 0<b fb))}}}}

-- Perturbing finitely many affine forms on the cube.
perturb-forms : ∀ n m (G : Fin m → Vec ℚ n × ℚ) →
  ∃ λ ε → 0ℚ < ε × ∀ g (x : Cube n) → ℓ (proj₁ (G g)) (proj₂ (G g)) x ≢ 0ℚ →
          Far ε (ℓ (proj₁ (G g)) (proj₂ (G g)) x)
perturb-forms n m G with good-fam m (2 ^ n) (λ g i → F g (dec i))
  where F : Fin m → Cube n → ℚ
        F g = ℓ (proj₁ (G g)) (proj₂ (G g))
... | ε , 0<ε , gd = ε , 0<ε , λ g x nz →
  subst (Far ε) (cong (ℓ (proj₁ (G g)) (proj₂ (G g))) (dec-enc x))
    (gd g (enc x) (subst (λ y → ℓ (proj₁ (G g)) (proj₂ (G g)) y ≢ 0ℚ) (sym (dec-enc x)) nz))
