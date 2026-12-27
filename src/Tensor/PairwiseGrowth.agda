{-# OPTIONS --safe --without-K #-}
-- Growth bound for three-leg tensors (the k = 3 case of Corollary 3.3 / Theorem 3.2, Chen–Yuan, arXiv:2611.28474v2,
-- as reported), assembled from the library.
--
-- Let t be a tensor of shape d₁·d₂·d₃ over a field and rᵢ = `rk t i` the greedy pivot counts of
-- `Arithmetic.PairwiseFill` (rᵢ is the rank increment of the slices; that identity is not proved here).
-- Then, with R = Σ rᵢ, q₁₂ = maxᵢ rᵢ and q₁₃ = #{i | rᵢ ≠ 0}:
--   * t ≳ E₁₂(q₁₂)  (`wide-rank`, maximum of the rᵢ),   t ≳ E₁₃(q₁₃)  (`tall-rank`, needs d₃+1 distinct scalars),
--   * R ≤ q₁₃·q₁₂  (`pairwise-bound`),
--   * for every spectrum F, 2^(2a) ≤ R and θ ≤ F(E₁₂ 2), θ ≤ F(E₁₃ 2) give θ^a ≤ F(t)  (`Growth.cut-growth`).
-- The two EPR families are `Tensor.EPRConcrete.eprFamily` (legs 0,1) and `Tensor.EPRConcrete13.eprFamily13`
-- (legs 0,2). Covered cut pair: leg 0 against legs {1,2}; other cuts follow by permuting the legs of t.
open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)
open import Data.Product.Base using (Σ)
module Tensor.PairwiseGrowth (R : CommutativeRing lzero lzero)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _⊔_; _^_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base as V using (toList)
open import Data.Product.Base using (_,_; ∃; _×_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.PairwiseCount using (supp; PairwiseExtraction; pairwise-bound)
open import Arithmetic.PairwiseWitness K.commutativeSemiring using (E₁₂; E₁₃)
open import Tensor.Finite K.commutativeSemiring using (Tensor; _∷_; [])
open import Tensor.Restriction K.commutativeSemiring using (Restricts; restricts)
open import Tensor.RestrictionAlgebraConcrete K.commutativeSemiring using (tensorAlgebra; Obj)
open import Tensor.RestrictionSpectrum using (OrderedMonoid; Spectrum)
open import Tensor.EPRGrowth using (EPRFamily; epr-growth)
open import Tensor.CutGrowth using (module Growth)
open import Tensor.EPRConcrete K.commutativeSemiring using (eprFamily)
open import Tensor.EPRConcrete13 K.commutativeSemiring using (eprFamily13)
open import Arithmetic.PairwiseFill R _≟_ inv using (Scalars; rk; wide-rank; tall-rank)

private
  -- A maximum of the pivot counts at which t restricts to E₁₂.
  max-wide : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Restricts t (E₁₂ 0) → ∀ d (f : Fin d → ℕ) →
             (∀ i → Restricts t (E₁₂ (f i))) → ∃ λ m → (∀ i → f i ≤ m) × Restricts t (E₁₂ m)
  max-wide t z₀ zero f w = 0 , (λ ()) , z₀
  max-wide t z₀ (suc d) f w with max-wide t z₀ d (λ i → f (suc i)) (λ i → w (suc i))
  ... | m , le , rm with ℕP.⊔-sel (f zero) m
  ...   | inj₁ e = f zero ⊔ m , (λ { zero → ℕP.m≤m⊔n _ _ ; (suc i) → ℕP.≤-trans (le i) (ℕP.n≤m⊔n _ _) })
                  , subst (λ x → Restricts t (E₁₂ x)) (sym e) (w zero)
  ...   | inj₂ e = f zero ⊔ m , (λ { zero → ℕP.m≤m⊔n _ _ ; (suc i) → ℕP.≤-trans (le i) (ℕP.n≤m⊔n _ _) })
                  , subst (λ x → Restricts t (E₁₂ x)) (sym e) rm

  zero-wide : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Restricts t (E₁₂ 0)
  zero-wide t = restricts ((λ ()) ∷ (λ ()) ∷ (λ _ _ → K.0#) ∷ []) (λ { (() , _) })

module _ {M : OrderedMonoid} (S : Spectrum (tensorAlgebra 2) M) where
  open OrderedMonoid M
  open Spectrum S

  -- Cut growth for three legs from two EPR restrictions with R ≤ q₁₃·q₁₂.
  assemble : ∀ (T : Obj 3) {q₁₂ q₁₃ R θ a} →
             Restricts (proj₂ T) (proj₂ (EPRFamily.E (eprFamily 1) q₁₂)) →
             Restricts (proj₂ T) (proj₂ (EPRFamily.E eprFamily13 q₁₃)) →
             R ≤ q₁₃ * q₁₂ →
             θ ≤ᵥ F (EPRFamily.E (eprFamily 1) 2) → θ ≤ᵥ F (EPRFamily.E eprFamily13 2) →
             2 ^ (a * 2) ≤ R → θ ^ᵥ a ≤ᵥ F T
  assemble T {q₁₂} {q₁₃} {R} {θ} {a} r₁₂ r₁₃ bound h₁₂ h₁₃ floor =
    Growth.cut-growth S {m = 1} T E q {R = R} {θ = θ} {a = a} below prod grow floor
    where
      E : Fin 2 → ℕ → Obj 3
      E zero = EPRFamily.E (eprFamily 1)
      E (suc zero) = EPRFamily.E eprFamily13
      q : Fin 2 → ℕ
      q zero = q₁₂
      q (suc zero) = q₁₃
      below : ∀ j → Restricts (proj₂ T) (proj₂ (E j (q j)))
      below zero = r₁₂
      below (suc zero) = r₁₃
      prod : R ≤ ∏ q
      prod = ℕP.≤-trans bound (ℕP.≤-reflexive (trans (ℕP.*-comm q₁₃ q₁₂) (cong (q₁₂ *_) (sym (ℕP.*-identityʳ q₁₃)))))
      grow : ∀ j b n → 2 ^ b ≤ n → θ ^ᵥ b ≤ᵥ F (E j n)
      grow zero b n p = epr-growth S (eprFamily 1) h₁₂ {b} {n} p
      grow (suc zero) b n p = epr-growth S eprFamily13 h₁₃ {b} {n} p

  -- Corollary 3.3 for k = 3 (cut {0} | {1,2}): the pivot counts of `Arithmetic.PairwiseFill` supply both restrictions.
  k3-growth : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₂ d₃ → ∀ {θ} a →
              θ ≤ᵥ F (EPRFamily.E (eprFamily 1) 2) → θ ≤ᵥ F (EPRFamily.E eprFamily13 2) →
              2 ^ (a * 2) ≤ Σℕ (rk t) → θ ^ᵥ a ≤ᵥ F ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t)
  k3-growth {d₁} {d₂} {d₃} t sc {θ} a h₁₂ h₁₃ floor = use (max-wide t (zero-wide t) d₃ (rk t) (wide-rank t))
    where
      use : (∃ λ m → (∀ i → rk t i ≤ m) × Restricts t (E₁₂ m)) → _
      use (m , le , r₁₂) = assemble ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t) {R = Σℕ (rk t)} {θ = θ} {a = a} r₁₂ (tall-rank t sc)
        (pairwise-bound record { wide = le ; tall = ℕP.≤-refl }) h₁₂ h₁₃ floor
