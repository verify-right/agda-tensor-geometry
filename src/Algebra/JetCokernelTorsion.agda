{-# OPTIONS --safe --without-K #-}
-- Free rank and torsion length of the cokernel of the jet matrix T_L(B).
--
-- Let s be a Smith form of B (m rows) over K[t], with R = rk s nonzero pivots of t-orders σ_i. Any coordinate system of
-- coker T_L(B) over the field K has length ℓ with
--   * `jet-cokernel-split`:   ℓ = (m − R)·L + Σ_i min (σ_i, L)       (free part plus truncated torsion);
--   * `jet-cokernel-torsion`: ℓ = (m − R)·L + δ s R  if L ≥ every σ_i,
-- where δ s R is the t-primary torsion length of coker B (`Algebra.SpecializationProfile.TorsionLength.δ-presentation`:
-- it depends only on the presented module). So for L ≥ every σ_i the torsion of coker B is read off from the jet cokernel
-- as ℓ − (m − R)·L, with R = rank of B over K(t).
-- Proof: `Algebra.JetCokernel.jet-cokernel-length`, `Algebra.JetImage.jet-complement`, `jet-eventual`, and cancellation.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3 (rank–nullity); S. Lang, Algebra, rev. 3rd ed.,
--   Ch. III §7 (modules over principal rings).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.JetCokernelTorsion {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 using (rk; σ; δ; rk≤rows)
open import Algebra.JetImage isField _≟_ inverse 1≢0 using (jetDim; cokerLen; jet-complement; jet-eventual)
open import Algebra.JetCokernel isField _≟_ inverse 1≢0 using (jet-cokernel-length)
import Algebra.SmithShape polyRing as S
open S using (Smith)
import Algebra.JetToeplitz isField as J
import Algebra.Polynomial.Base isField as PB
import Algebra.KCoordinateDimension PB.Ring (λ a → a ≟ 𝟘) inverse 1≢0 as KD
import Algebra.KCokernelCoordinates PB.Ring (λ a → a ≟ 𝟘) inverse 1≢0 as KC
open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _≤_; _<_)
import Data.Nat.Properties as ℕP
import Relation.Binary.PropositionalEquality as P

-- Pure arithmetic: ℓ + J = m·L and J + C = R·L with R ≤ m give ℓ = (m − R)·L + C.
split-arith : ∀ ℓ J C R m L → R ≤ m → ℓ + J ≡ m * L → J + C ≡ R * L → ℓ ≡ (m ∸ R) * L + C
split-arith ℓ J C R m L R≤m h₁ h₂ = ℕP.+-cancelʳ-≡ J ℓ ((m ∸ R) * L + C) (P.trans h₁ (P.trans step step′))
  where
  step : m * L ≡ (m ∸ R) * L + (J + C)
  step = P.trans (P.cong (_* L) (P.sym (ℕP.m∸n+n≡m R≤m)))
           (P.trans (ℕP.*-distribʳ-+ L (m ∸ R) R) (P.cong ((m ∸ R) * L +_) (P.sym h₂)))
  step′ : (m ∸ R) * L + (J + C) ≡ ((m ∸ R) * L + C) + J
  step′ = P.trans (P.sym (ℕP.+-assoc ((m ∸ R) * L) J C))
            (P.trans (P.cong (_+ C) (ℕP.+-comm ((m ∸ R) * L) J))
              (P.trans (ℕP.+-assoc J ((m ∸ R) * L) C) (ℕP.+-comm J ((m ∸ R) * L + C))))

jet-cokernel-split : ∀ L {m n} {B : _} (s : Smith {m} {n} B) {ℓ} →
  KD.Sys (KC.Coker (J.T L B)) ℓ → ℓ ≡ (m ∸ rk s) * L + cokerLen s L
jet-cokernel-split L {m = m} s S₁ =
  split-arith _ (jetDim s L) (cokerLen s L) (rk s) m L (rk≤rows s) (jet-cokernel-length L s S₁) (jet-complement s L)

jet-cokernel-torsion : ∀ L {m n} {B : _} (s : Smith {m} {n} B) {ℓ} →
  (∀ i → i < rk s → σ s i ≤ L) → KD.Sys (KC.Coker (J.T L B)) ℓ → ℓ ≡ (m ∸ rk s) * L + δ s (rk s)
jet-cokernel-torsion L {m = m} s h S₁ =
  split-arith _ (jetDim s L) (δ s (rk s)) (rk s) m L (rk≤rows s) (jet-cokernel-length L s S₁) (jet-eventual s L h)
