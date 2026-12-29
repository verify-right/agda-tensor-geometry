{-# OPTIONS --safe --without-K #-}
-- Robust form of the Farkas alternative: a system that is approximately
-- satisfiable for every slack is exactly satisfiable.
--
-- For a row (a , b), meaning a·x ≤ b, and ε : ℚ put
--     SatRelax ε x (a , b)   :=   a·x ≤ b + ε.
--
--   weight          the sum of the multipliers of a derivation `Der S r`
--   der-relax       a derivation with weight W gives a·x ≤ b + W ε from
--                   the relaxed rows of S
--   farkas-robust   either some x satisfies S, or there is ε > 0 such that no x
--                   satisfies S relaxed by ε
--   exact-of-approx if for every ε > 0 some x satisfies S relaxed by ε, then
--                   some x satisfies S
--
-- Proof.  `Arithmetic.FarkasComplete.farkas` gives a solution or a derivation of
-- 0 ≤ b with b < 0.  A derivation with multiplier sum W turns a solution of
-- the ε-relaxed system into 0 ≤ b + W ε, which fails for ε = (-b)/(W+1).
-- The finite-rule feasibility argument of the G1 pin extension uses the
-- result with ε the common slack chosen after the multiplier sum is known.
module Arithmetic.FarkasRobust where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Vec.Base using (Vec)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_; _+_; _*_; _≤_; _<_)
import Data.Rational.Base as Q
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary.Negation using (¬_)

open import Arithmetic.FarkasComplete

SatRelax : ∀ {n} → ℚ → Vec ℚ n → Row n → Set
SatRelax ε x r = dot (Row.a r) x ≤ Row.b r + ε

-- Sum of multipliers.
weight : ∀ {n} {S : List (Row n)} {r} → Der S r → ℚ
weight (ax _) = 1ℚ
weight zero = 0ℚ
weight (add d e) = weight d + weight e
weight (scl {q} _ d) = q * weight d

weight-nonneg : ∀ {n} {S : List (Row n)} {r} (d : Der S r) → 0ℚ ≤ weight d
weight-nonneg (ax _) = Q.<⇒≤ (Q.positive⁻¹ 1ℚ)
weight-nonneg zero = Q.≤-refl
weight-nonneg (add d e) =
  Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ (weight-nonneg d) (weight-nonneg e))
weight-nonneg (scl {q} q≥0 d) =
  Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroʳ q)))
    (Q.*-monoˡ-≤-nonNeg q {{Q.nonNegative q≥0}} (weight-nonneg d))

zeroEq : ∀ ε → 0ℚ ≡ 0ℚ + 0ℚ * ε
zeroEq = solve-∀

addEq : ∀ b b' w w' ε → (b + w * ε) + (b' + w' * ε) ≡ (b + b') + (w + w') * ε
addEq = solve-∀

sclEq : ∀ q b w ε → q * (b + w * ε) ≡ q * b + (q * w) * ε
sclEq = solve-∀

axEq : ∀ b ε → b + ε ≡ b + 1ℚ * ε
axEq = solve-∀

-- A solution of the relaxed system bounds every derived row by its weight.
der-relax : ∀ {n} {S : List (Row n)} {x : Vec ℚ n} {ε : ℚ}
  → (∀ {r} → r ∈ S → SatRelax ε x r) → ∀ {r} (d : Der S r)
  → dot (Row.a r) x ≤ Row.b r + weight d * ε
der-relax {ε = ε} sat (ax {row a b} m) = subst (_ ≤_) (axEq b ε) (sat m)
der-relax {x = x} {ε} sat zero = Q.≤-reflexive (trans (dot-0 x) (zeroEq ε))
der-relax {x = x} {ε} sat (add {row a b} {row a' b'} d e) =
  subst (_≤ _) (sym (dot-+ a a' x))
    (subst (_ ≤_) (addEq b b' (weight d) (weight e) ε) (Q.+-mono-≤ (der-relax sat d) (der-relax sat e)))
der-relax {x = x} {ε} sat (scl {q} {row a b} q≥0 d) =
  subst (_≤ _) (sym (dot-scale q a x))
    (subst (_ ≤_) (sclEq q b (weight d) ε)
      (Q.*-monoˡ-≤-nonNeg q {{Q.nonNegative q≥0}} (der-relax sat d)))

-- ε with W ε < c
small : ∀ (W c : ℚ) → 0ℚ ≤ W → 0ℚ < c → ∃ λ ε → 0ℚ < ε × W * ε < c
small W c W≥0 c>0 = ε , ε>0 , lt
  where
    k = W + 1ℚ
    k>0 : 0ℚ < k
    k>0 = Q.<-≤-trans (Q.positive⁻¹ 1ℚ) (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 1ℚ))) (Q.+-monoˡ-≤ 1ℚ W≥0))
    r = recip k k>0
    ε = r * c
    ε>0 : 0ℚ < ε
    ε>0 = subst (_< ε) (Q.*-zeroʳ r) (Q.*-monoʳ-<-pos r {{Q.positive (recip>0 k k>0)}} c>0)
    sumEq : W * ε + ε ≡ c
    sumEq = trans (cong (λ z → W * (r * c) + z) {r * c} refl)
      (trans (comm-aux W r c) (trans (cong (_* c) (recip-inv k k>0)) (Q.*-identityˡ c)))
      where
        comm-aux : ∀ W r c → W * (r * c) + r * c ≡ (r * (W + 1ℚ)) * c
        comm-aux = solve-∀
    lt : W * ε < c
    lt = subst (W * ε <_) sumEq (subst (_< W * ε + ε) (Q.+-identityʳ (W * ε)) (Q.+-monoʳ-< (W * ε) ε>0))

-- Either S is satisfiable, or no ε-relaxation of S is.
Robust : ∀ {n} → List (Row n) → Set
Robust {n} S = (∃ λ x → All (Sat x) S) ⊎ (∃ λ ε → 0ℚ < ε × ∀ x → ¬ (∀ {r} → r ∈ S → SatRelax ε x r))

robust-step : ∀ {n} (S : List (Row n))
  → (∃ λ x → All (Sat x) S) ⊎ (∃ λ b → b < 0ℚ × Der S (row 0ᵛ b)) → Robust S
robust-step S (inj₁ sol) = inj₁ sol
robust-step S (inj₂ (b , b<0 , d)) = inj₂ (go (small (weight d) (- b) (weight-nonneg d) (Q.neg-antimono-< b<0)))
  where
    go : (∃ λ ε → 0ℚ < ε × weight d * ε < - b) → ∃ λ ε → 0ℚ < ε × ∀ x → ¬ (∀ {r} → r ∈ S → SatRelax ε x r)
    go (ε , ε>0 , lt) = ε , ε>0 , λ x sat → contra x (der-relax sat d) lt
      where
        contra : ∀ x → dot 0ᵛ x ≤ b + weight d * ε → weight d * ε < - b → ⊥
        contra x h lt' = Q.≤⇒≯ (subst (_≤ _) (dot-0 x) h)
          (subst (b + weight d * ε <_) (Q.+-inverseʳ b) (Q.+-monoʳ-< b lt'))

farkas-robust : ∀ n (S : List (Row n)) → Robust S
farkas-robust n S = robust-step S (farkas n S)

exact-of-approx : ∀ n (S : List (Row n))
  → (∀ ε → 0ℚ < ε → ∃ λ x → ∀ {r} → r ∈ S → SatRelax ε x r)
  → ∃ λ x → All (Sat x) S
exact-of-approx n S h = fin (farkas-robust n S)
  where
    fin : Robust S → ∃ λ x → All (Sat x) S
    fin (inj₁ sol) = sol
    fin (inj₂ (ε , ε>0 , no)) = ⊥-elim (no (proj₁ (h ε ε>0)) (proj₂ (h ε ε>0)))
