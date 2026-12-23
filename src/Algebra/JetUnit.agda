{-# OPTIONS --safe --without-K #-}
-- Units modulo t^L do not change the jet matrix up to equivalence over K.
--
-- Let K be a field and d = t^s·u a polynomial with u(0) ≠ 0.
--   * `unit-mod`:   u(0) ≠ 0 ⇒ there is v with u·v ≈ 1 (mod t^L)  (`Polynomial.TruncatedChain.unit`);
--   * `T-scalar-invertible`: then the L × L matrix T_L(u) is invertible over K, with inverse T_L(v);
--   * `T-scalar-equivalent`: T_L(t^s·u) is equivalent over K to T_L(t^s), for the 1 × 1 matrices [t^s·u] and [t^s].
-- Together with the decomposition d = t^σ·u from the t-adic valuation (`pivot-decomposition`), the jet matrix of a pivot
-- d is equivalent to that of the monomial t^σ, whose rank is L ∸ σ.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. VII §1 (a power series with nonzero constant term is a unit mod t^L).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.JetUnit {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Polynomial.Base isField as PB
open PB using (Poly; polyRing; Ring; hd)
import Polynomial.ListRing Ring as LR
import Polynomial.TruncatedChain Ring (λ a → a ≟ 𝟘) inverse as TC
open import Polynomial.ListTruncated Ring using (_≈[_]_; lift; trans′; sym′)
import Algebra.JetToeplitz isField as J
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 using (T)
open import Algebra.UniformizerValuationPolynomial isField _≟_ inverse 1≢0 using (hd⇒dvd)
open import Algebra.UniformizerValuation polyRing using (valuation; πpow; factorize; Factorization; unit; equation; coprime)
open J using (_≋[_]_; ≡⇒≈; *-same; coeff-same)
import Matrix.Base (CommutativeRing.semiring polyRing) as MP
import Matrix.Base (CommutativeRing.semiring Ring) as MK
import Matrix.Equivalence Ring as EK
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.List.Base using ([])
open import Data.Product.Base using (_,_; _×_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as P using (refl)

private
  variable L : ℕ

-- The 1 × 1 matrix [p].
scalar : Poly → MP.Matrix 1 1
scalar p _ _ = p

unit-mod : ∀ L u → hd u ≢ 𝟘 → ∃ λ v → (u LR.*ₚ v) ≈[ L ] LR.const 𝟙
unit-mod L u nz = TC.unit L u (λ e → nz (P.trans (coeff-same u 0) e))

private
  module KP = CommutativeRing polyRing

-- [p·q] = [p]·[q] on the nose up to a trailing zero.
scalar-mul : ∀ L p q → scalar (p PB.*ₚ q) ≋[ L ] (scalar p MP.· scalar q)
scalar-mul L p q Fin.zero Fin.zero =
  lift (LR.≈-trans (LR.≈-sym (LR.+-identityʳₚ (p PB.*ₚ q))) (≡⇒≈ (P.sym (J.+-same (p PB.*ₚ q) []))))

T-scalar-mul : ∀ L p q → J.T L (scalar (p PB.*ₚ q)) MK.≋ (J.T L (scalar p) MK.· J.T L (scalar q))
T-scalar-mul L p q a b =
  P.trans (J.T-cong L {A = scalar (p PB.*ₚ q)} {B = scalar p MP.· scalar q} (scalar-mul L p q) a b)
          (J.T-mul L (scalar p) (scalar q) a b)

-- [p] ≈ [1] modulo t^L gives T_L [p] = I.
T-scalar-one : ∀ L p → p ≈[ L ] LR.const 𝟙 → J.T L (scalar p) MK.≋ MK.I {1 ℕ.* L}
T-scalar-one L p e = λ a b →
  P.trans (J.T-cong {1} {1} L {A = scalar p} {B = MP.I {1}} sc a b) (J.T-I L {1} a b)
  where
  sc : scalar p ≋[ L ] MP.I {1}
  sc Fin.zero Fin.zero = e

-- If p·q = 1 modulo t^L then T_L [p] · T_L [q] = I.
T-scalar-inverse : ∀ L p q → (p LR.*ₚ q) ≈[ L ] LR.const 𝟙 → (J.T L (scalar p) MK.· J.T L (scalar q)) MK.≋ MK.I {1 ℕ.* L}
T-scalar-inverse L p q e = MK.≋-trans (MK.≋-sym (T-scalar-mul L p q))
  (T-scalar-one L (p PB.*ₚ q) (trans′ (lift (≡⇒≈ (*-same p q))) e))

T-scalar-invertible : ∀ L u v → (u LR.*ₚ v) ≈[ L ] LR.const 𝟙 → EK.Invertible (J.T L (scalar u))
T-scalar-invertible L u v e = record
  { inverse = J.T L (scalar v)
  ; left = T-scalar-inverse L v u (trans′ (lift (LR.*-comm v u)) e)
  ; right = T-scalar-inverse L u v e
  }

-- T_L [P·u] ~ T_L [P] when u is a unit modulo t^L.
T-scalar-equivalent : ∀ L P u v → (u LR.*ₚ v) ≈[ L ] LR.const 𝟙 →
  EK.Equivalent (J.T L (scalar (P PB.*ₚ u))) (J.T L (scalar P))
T-scalar-equivalent L P u v e = record
  { left-factor = MK.I
  ; right-factor = J.T L (scalar v)
  ; left-invertible = EK.invertible-I
  ; right-invertible = T-scalar-invertible L v u (trans′ (lift (LR.*-comm v u)) e)
  ; certificate = MK.≋-trans (MK.·-cong (MK.·-identityˡ (J.T L (scalar (P PB.*ₚ u)))) (MK.≋-refl {A = J.T L (scalar v)}))
      (MK.≋-trans (MK.·-cong (T-scalar-mul L P u) (MK.≋-refl {A = J.T L (scalar v)}))
      (MK.≋-trans (MK.·-assoc (J.T L (scalar P)) (J.T L (scalar u)) (J.T L (scalar v)))
      (MK.≋-trans (MK.·-cong (MK.≋-refl {A = J.T L (scalar P)}) (T-scalar-inverse L u v e))
        (MK.·-identityʳ (J.T L (scalar P))))))
  }

-- d = t^σ·u with u(0) ≠ 0 and σ = the t-adic valuation of d ≠ 0.
pivot-decomposition : ∀ d (nz : ¬ (d PB.≈ₚ [])) → ∃ λ u → d PB.≈ₚ (πpow T (valuation T d nz) PB.*ₚ u) × hd u ≢ 𝟘
pivot-decomposition d nz = unit F , equation F , λ h → coprime F (hd⇒dvd h)
  where F = factorize T d nz

-- The jet matrix of a pivot d is equivalent to that of t^σ.
T-pivot-equivalent : ∀ L d (nz : ¬ (d PB.≈ₚ [])) →
  EK.Equivalent (J.T L (scalar d)) (J.T L (scalar (πpow T (valuation T d nz))))
T-pivot-equivalent L d nz with pivot-decomposition d nz
... | u , eq , h0 with unit-mod L u h0
... | v , uv = EK.eq-trans (equivalent-cong eq) (T-scalar-equivalent L (πpow T (valuation T d nz)) u v uv)
  where
  equivalent-cong : ∀ {p q} → p PB.≈ₚ q → EK.Equivalent (J.T L (scalar p)) (J.T L (scalar q))
  equivalent-cong {p} {q} e = EK.equivalent-≋ EK.refl-equivalent (J.T-cong L {A = scalar p} {B = scalar q} (λ { Fin.zero Fin.zero → lift (J.≈⇒≈ e) }))
