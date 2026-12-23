{-# OPTIONS --safe --without-K #-}
-- The multiplication matrix of t^σ on K[t]/(t^L) is a partial permutation matrix with L ∸ σ ones.
--
-- Tp L (t^σ) (a, b) = 1 if a = b + σ and 0 otherwise, for a, b < L. Its ones lie at (c + σ, c) for c < L ∸ σ, one in each
-- row and column, so its determinantal rank is L ∸ σ (`Matrix.PartialPermutation.pp-vanishing`).
--   * `coeff-πpow`: the coefficient of tⁿ in t^σ is 1 if n = σ and 0 otherwise;
--   * `Tp-shift-pp`: PP (Tp L (t^σ)) (L ∸ σ).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.JetShift {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Polynomial.Base isField as PB
open PB using (Poly; polyRing; Ring; coeff; coeffs; at)
import Polynomial.ListRing Ring as LR
open import Polynomial.SeriesMatrix Ring using (tm; tm-in; tm-out)
open import Algebra.JetToeplitz isField using (coeff-same)
open import Algebra.JetBlock isField _≟_ inverse 1≢0 using (Tp)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 using (T)
open import Algebra.UniformizerValuationPolynomial isField _≟_ inverse 1≢0 using (X-shift)
open import Algebra.UniformizerValuation polyRing using (πpow)
open import Matrix.PartialPermutation Ring using (PP)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ; fromℕ<; inject≤)
import Data.Fin.Properties as FP
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Binary.PropositionalEquality as P using (refl)

-- t^σ = 1·t^σ has a single coefficient 1, in degree σ.
coeff-πpow-same : ∀ σ → coeff (πpow T σ) σ ≡ 𝟙
coeff-πpow-same zero = refl
coeff-πpow-same (suc σ) = P.trans (at (X-shift (πpow T σ)) (suc σ)) (coeff-πpow-same σ)

coeff-πpow-other : ∀ σ n → n ≢ σ → coeff (πpow T σ) n ≡ 𝟘
coeff-πpow-other zero zero ne = ⊥-elim (ne refl)
coeff-πpow-other zero (suc n) ne = refl
coeff-πpow-other (suc σ) zero ne = at (X-shift (πpow T σ)) zero
coeff-πpow-other (suc σ) (suc n) ne = P.trans (at (X-shift (πpow T σ)) (suc n)) (coeff-πpow-other σ n (λ e → ne (P.cong suc e)))

private
  σ≤L : ∀ {L σ} → Fin (L ∸ σ) → σ ≤ L
  σ≤L {L} {σ} c = NP.<⇒≤ (NP.m∸n≢0⇒n<m {L} {σ} (λ e → NP.n≮0 (P.subst (toℕ c <_) e (FP.toℕ<n c))))

  below : ∀ {L σ} (c : Fin (L ∸ σ)) → toℕ c + σ < L
  below {L} {σ} c = NP.m≤o∸n⇒m+n≤o (suc (toℕ c)) {σ} {L} (σ≤L c) (FP.toℕ<n c)

  above : ∀ {L σ y} → y + σ < L → y < L ∸ σ
  above {L} {σ} {y} lt = NP.m+n≤o⇒m≤o∸n (suc y) {σ} {L} lt

module _ (L σ : ℕ) where
  private
    ι : Fin (L ∸ σ) → Fin L
    ι c = fromℕ< (below {L} {σ} c)
    κ : Fin (L ∸ σ) → Fin L
    κ c = inject≤ c (NP.m∸n≤m L σ)
    toℕ-ι : ∀ c → toℕ (ι c) ≡ toℕ c + σ
    toℕ-ι c = FP.toℕ-fromℕ< (below {L} {σ} c)
    toℕ-κ : ∀ c → toℕ (κ c) ≡ toℕ c
    toℕ-κ c = FP.toℕ-inject≤ c (NP.m∸n≤m L σ)

  Tp-shift-pp : PP (Tp L (πpow T σ)) (L ∸ σ)
  Tp-shift-pp = record
    { ι = ι ; κ = κ
    ; ι-inj = λ {a} {b} e → FP.toℕ-injective (NP.+-cancelʳ-≡ σ (toℕ a) (toℕ b) (P.trans (P.sym (toℕ-ι a)) (P.trans (P.cong toℕ e) (toℕ-ι b))))
    ; κ-inj = λ {a} {b} e → FP.toℕ-injective (P.trans (P.sym (toℕ-κ a)) (P.trans (P.cong toℕ e) (toℕ-κ b)))
    ; hit = hit
    ; miss = miss
    }
    where
    hit : ∀ c → Tp L (πpow T σ) (ι c) (κ c) ≡ 𝟙
    hit c rewrite toℕ-ι c | toℕ-κ c =
      P.trans (tm-in (πpow T σ) (toℕ c + σ) (toℕ c) (NP.m≤m+n (toℕ c) σ))
        (P.trans (P.sym (coeff-same (πpow T σ) (toℕ c + σ ∸ toℕ c))) (P.trans (P.cong (coeff (πpow T σ)) (NP.m+n∸m≡n (toℕ c) σ)) (coeff-πpow-same σ)))
    miss : ∀ x y → (∀ c → ι c ≡ x → κ c ≡ y → ⊥) → Tp L (πpow T σ) x y ≡ 𝟘
    miss x y h = go (toℕ y NP.≤? toℕ x)
      where
      go : Dec (toℕ y ≤ toℕ x) → Tp L (πpow T σ) x y ≡ 𝟘
      go (no ny) = tm-out (πpow T σ) (toℕ x) (toℕ y) ny
      go (yes yx) = go′ yx (toℕ x ∸ toℕ y NP.≟ σ)
        where
        go′ : toℕ y ≤ toℕ x → Dec (toℕ x ∸ toℕ y ≡ σ) → Tp L (πpow T σ) x y ≡ 𝟘
        go′ yx (no ne) = P.trans (tm-in (πpow T σ) (toℕ x) (toℕ y) yx) (P.trans (P.sym (coeff-same (πpow T σ) (toℕ x ∸ toℕ y))) (coeff-πpow-other σ _ ne))
        go′ yx (yes eq) = ⊥-elim (h c (FP.toℕ-injective (P.trans (toℕ-ι c) cy+σ)) (FP.toℕ-injective (P.trans (toℕ-κ c) cy)))
          where
          xy : toℕ y + σ ≡ toℕ x
          xy = P.trans (P.cong (toℕ y +_) (P.sym eq)) (NP.m+[n∸m]≡n yx)
          c : Fin (L ∸ σ)
          c = fromℕ< (above (P.subst (_< L) (P.sym xy) (FP.toℕ<n x)))
          cy : toℕ c ≡ toℕ y
          cy = FP.toℕ-fromℕ< _
          cy+σ : toℕ c + σ ≡ toℕ x
          cy+σ = P.trans (P.cong (_+ σ) cy) xy
