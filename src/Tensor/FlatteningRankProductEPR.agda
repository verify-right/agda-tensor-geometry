{-# OPTIONS --safe --without-K #-}
-- The step θ ≤ F₃(E) for the product of flattening ranks, and the three single-leg cut growth bounds
-- over a finite field with no spectrum hypothesis.
--
-- For the EPR tensors of size 2 on legs (0,1) and (0,2) the flattening ranks are (2, 2, ≥ 1) and (2, ≥ 1, 2), so
-- F₃ ≥ 4 for both (`F₃-EPR₀₁`, `F₃-EPR₀₂`).  The third rank is bounded below by restriction
-- to the size-1 tensor (`r₂-mono`, `r₀-one`); the other two are the rank of the identity matrix I₂
-- (`rank-cong`, `rank-identity`).  With θ = 4, `Tensor.SymmetricSpectrum.k3-growth-cut₁′` and `k3-growth-cut₂′`
-- instantiated at `flatteningRankProduct` need only the field and the scalar-count hypothesis
-- (`F₃-growth-cut₀`, `F₃-growth-cut₁`, `F₃-growth-cut₂`): 2^(2a) ≤ Σ rk (π t) implies 4^a ≤ F₃ t.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.FlatteningRankProductEPR {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as N using (ℕ; _≤_; _*_; _^_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using ([]; _∷_)
open import Data.Vec.Base as V using ()
open import Data.Product.Base using (Σ; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using () renaming (sum to Σℕ)

open import Tensor.FlatteningRankProduct isField inverse nontrivial
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten)

-- The semiring is written out in each import: with a local name for it, the applications of the cut
-- theorems below take over eight minutes.
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor)
open import Tensor.EPRGrowth using (EPRFamily)
open import Tensor.EPRConcrete (CommutativeRing.commutativeSemiring Field) using (EPR; eprFamily)
open import Tensor.EPRConcrete13 (CommutativeRing.commutativeSemiring Field) using (eprFamily13)
open import Arithmetic.PairwiseWitness (CommutativeRing.commutativeSemiring Field) using (E₁₃)
open import Tensor.LegPermutation (CommutativeRing.commutativeSemiring Field) using (swap₀₁; rot)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) (λ y → _⊗_ x y ≡ 𝟙)
  inv′ {x} h = inverse x h

open import Tensor.PairwiseGrowthCuts Field _≟_ inv′ using (k3-growth-exact)
open import Tensor.SymmetricSpectrum Field _≟_ inv′ using (k3-growth-cut₁′; k3-growth-cut₂′)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (Scalars; rk)
open import Arithmetic.PairwiseCount using (supp)
open import Tensor.RestrictionSpectrum using (OrderedMonoid)


-- A 2 × 2 × 1 tensor whose slice is the identity has first flattening rank 2.
r₀-id₂ : (t : Tensor (2 ∷ 2 ∷ 1 ∷ [])) → t (zero , zero , zero , tt) ≡ 𝟙 → t (zero , suc zero , zero , tt) ≡ 𝟘 →
         t (suc zero , zero , zero , tt) ≡ 𝟘 → t (suc zero , suc zero , zero , tt) ≡ 𝟙 → r₀ t ≡ 2
r₀-id₂ t h00 h01 h10 h11 = trans (rank-cong {X = flatten {2 ∷ []} {2 ∷ 1 ∷ []} t} {Y = Id 2} pw) (rank-identity 2)
  where
  pw : ∀ i j → flatten {2 ∷ []} {2 ∷ 1 ∷ []} t i j ≡ Id 2 i j
  pw zero zero = h00
  pw zero (suc zero) = h01
  pw (suc zero) zero = h10
  pw (suc zero) (suc zero) = h11

------------------------------------------------------------------------
-- Legs (0,1)

-- r₂ ≥ 1: E 2 restricts to E 1, which has the single entry 1.
r₂-EPR₀₁ : 1 ≤ r₂ (EPR 1 2)
r₂-EPR₀₁ = NP.≤-trans (NP.≤-reflexive (sym (r₀-one (rot (EPR 1 1)) refl)))
  (r₂-mono {s = EPR 1 2} {t = EPR 1 1} (EPRFamily.E-mono (eprFamily 1) (s≤s z≤n)))

r₀-EPR₀₁ : r₀ (EPR 1 2) ≡ 2
r₀-EPR₀₁ = r₀-id₂ (EPR 1 2) refl refl refl refl

r₁-EPR₀₁ : r₁ (EPR 1 2) ≡ 2
r₁-EPR₀₁ = r₀-id₂ (swap₀₁ (EPR 1 2)) refl refl refl refl

F₃-EPR₀₁ : 4 ≤ F₃ (EPR 1 2)
F₃-EPR₀₁ = NP.*-mono-≤ (NP.≤-reflexive (sym r₀-EPR₀₁))
  (NP.*-mono-≤ (NP.≤-reflexive (sym r₁-EPR₀₁)) r₂-EPR₀₁)

------------------------------------------------------------------------
-- Legs (0,2)

r₁-EPR₀₂ : 1 ≤ r₁ (E₁₃ 2)
r₁-EPR₀₂ = NP.≤-trans (NP.≤-reflexive (sym (r₀-one (swap₀₁ (E₁₃ 1)) refl)))
  (r₁-mono {s = E₁₃ 2} {t = E₁₃ 1} (EPRFamily.E-mono eprFamily13 (s≤s z≤n)))

r₀-EPR₀₂ : r₀ (E₁₃ 2) ≡ 2
r₀-EPR₀₂ = trans (rank-cong {X = flatten {2 ∷ []} {1 ∷ 2 ∷ []} (E₁₃ 2)} {Y = Id 2} pw) (rank-identity 2)
  where
  pw : ∀ i j → flatten {2 ∷ []} {1 ∷ 2 ∷ []} (E₁₃ 2) i j ≡ Id 2 i j
  pw zero zero = refl
  pw zero (suc zero) = refl
  pw (suc zero) zero = refl
  pw (suc zero) (suc zero) = refl

r₂-EPR₀₂ : r₂ (E₁₃ 2) ≡ 2
r₂-EPR₀₂ = r₀-id₂ (rot (E₁₃ 2)) refl refl refl refl

F₃-EPR₀₂ : 4 ≤ F₃ (E₁₃ 2)
F₃-EPR₀₂ = NP.*-mono-≤ (NP.≤-reflexive (sym r₀-EPR₀₂))
  (NP.*-mono-≤ r₁-EPR₀₂ (NP.≤-reflexive (sym r₂-EPR₀₂)))

------------------------------------------------------------------------
-- Growth bounds for the three cuts, F = F₃, θ = 4

-- ^ᵥ of the monoid ℕ is the natural power, up to this lemma.
open OrderedMonoid ℕ-monoid using (_^ᵥ_)

^ᵥ-≡ : ∀ θ a → θ ^ᵥ a ≡ θ ^ a
^ᵥ-≡ θ N.zero = refl
^ᵥ-≡ θ (N.suc a) = cong (θ *_) (^ᵥ-≡ θ a)

private
  power : ∀ a {m} → 4 ^ᵥ a ≤ m → 4 ^ a ≤ m
  power a = subst (_≤ _) (^ᵥ-≡ 4 a)

-- Cut {0} | {1,2}.
F₃-growth-cut₀ : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₂ (Σℕ (supp (rk t))) → ∀ a →
                 2 ^ (a * 2) ≤ Σℕ (rk t) → 4 ^ a ≤ F₃ t
F₃-growth-cut₀ t sc a floor = power a (k3-growth-exact flatteningRankProduct t sc a F₃-EPR₀₁ F₃-EPR₀₂ floor)

-- Cut {1} | {0,2}.
F₃-growth-cut₁ : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₁ (Σℕ (supp (rk (swap₀₁ t)))) → ∀ a →
                 2 ^ (a * 2) ≤ Σℕ (rk (swap₀₁ t)) → 4 ^ a ≤ F₃ t
F₃-growth-cut₁ t sc a floor = power a
  (k3-growth-cut₁′ flatteningRankProduct flatteningRankProduct-symmetric t sc a F₃-EPR₀₁ F₃-EPR₀₂ floor)

-- Cut {2} | {0,1}.
F₃-growth-cut₂ : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₁ (Σℕ (supp (rk (rot t)))) → ∀ a →
                 2 ^ (a * 2) ≤ Σℕ (rk (rot t)) → 4 ^ a ≤ F₃ t
F₃-growth-cut₂ t sc a floor = power a
  (k3-growth-cut₂′ flatteningRankProduct flatteningRankProduct-symmetric t sc a F₃-EPR₀₁ F₃-EPR₀₂ floor)
