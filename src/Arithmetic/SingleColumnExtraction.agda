{-# OPTIONS --safe --without-K #-}
-- Tall extraction for three legs with a single vector in leg 2 (Chen–Yuan, arXiv:2611.28474v2, Theorem 3.2 as reported,
-- case k = 3, I = {1}; the counting side is Arithmetic.PairwiseCount).
--
-- Setting. T has shape d₁ · d₂ · d₃ over a field K with slices Mₛ(x,y) = T(x,y,s). Let σ₀,…,σ_{c−1} be the slices with
-- a new image direction, and φ_k : K^{d₁} → K functionals ("relative rank functionals") with
--     (tri)  Σₓ φ_k(x)·T(x,y,σ_l) = 0 for l < k     (φ_k kills the images of the earlier active slices),
--     (nz)   Σₓ φ_k(x)·T(x,y,σ_k) ≠ 0 for some y.
-- Result (`tall-extraction`). If K has c+1 distinct scalars (|K| > c), then T ≳ E₁₃(c): there is ONE vector u in leg 2
-- with ℓ_k(u) = Σ_y u(y)·Σₓ φ_k(x) T(x,y,σ_k) ≠ 0 for every k (Arithmetic.ColumnFlush.avoid). The matrix
-- Δ_{kl} = Σₓ φ_k(x)·(contraction of leg 2 with u)(x,σ_l) is then triangular with nonzero diagonal, has a left inverse L
-- (Arithmetic.TriangularLeftInverse), and the leg maps (L·Φ, u, S) with S_{l,s} = δ_{σ_l,s} restrict T to E₁₃(c)
-- (Arithmetic.PairwiseWitness.tall). No flush matrix U ∈ GL_b is needed for k = 3.
-- The functionals φ_k are an input here: producing them from rank data is the relative factorization
-- (Arithmetic.RelativeFactorization) and is not done in this module.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; ∃)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.SingleColumnExtraction {ℓ} (R : CommutativeRing 0ℓ ℓ)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; _<_)
open import Data.List.Base using ([]; _∷_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (proj₁; proj₂)
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CMSum
open import Matrix.Base semiring
  using (Matrix; _≋_; _·_; I; _ᵀ; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; sum-zero; delta-left; ·-assoc; ·-cong; ≋-trans; ≋-sym)
open import Tensor.Finite commutativeSemiring using (Tensor)
open import Tensor.Restriction commutativeSemiring using (Restricts)
import Arithmetic.ColumnFlush R _≟_ inv as CF
import Arithmetic.TriangularLeftInverse R inv as TLI
open import Arithmetic.PairwiseWitness commutativeSemiring using (E₁₃; tall; contract₂)

private
  ray : ∀ {d} → (Fin d → Carrier) → Carrier → (Fin d → Carrier) → (Fin d → Carrier)
  ray v s w y = v y + s * w y

  zero-sum : ∀ {n} (f g : Fin n → Carrier) → (∀ m → g m ≈ 0#) → sum {n} (λ m → f m * g m) ≈ 0#
  zero-sum {n} f g z = trans (sum-cong-≋ {n} (λ m → trans (*-cong refl (z m)) (zeroʳ (f m)))) (sum-zero n)

  -- Σ_y (v y + s·w y)·g y = Σ v·g + s·Σ w·g.
  affine-sum : ∀ {n} (v w g : Fin n → Carrier) s →
               sum {n} (λ y → ray v s w y * g y) ≈ sum {n} (λ y → v y * g y) + s * sum {n} (λ y → w y * g y)
  affine-sum {n} v w g s = begin
    sum {n} (λ y → (v y + s * w y) * g y)
      ≈⟨ sum-cong-≋ {n} (λ y → trans (distribʳ (g y) (v y) (s * w y)) (+-cong refl (*-assoc s (w y) (g y)))) ⟩
    sum {n} (λ y → v y * g y + s * (w y * g y))
      ≈⟨ CMSum.∑-distrib-+ {n} (λ y → v y * g y) (λ y → s * (w y * g y)) ⟩
    sum {n} (λ y → v y * g y) + sum {n} (λ y → s * (w y * g y))
      ≈⟨ +-cong refl (sym (*-distribˡ-sum {n} s (λ y → w y * g y))) ⟩
    sum {n} (λ y → v y * g y) + s * sum {n} (λ y → w y * g y) ∎

module _ {d₁ d₂ d₃ n} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (σ : Fin n → Fin d₃) (φ : Fin n → Fin d₁ → Carrier)
  (tri : ∀ {k l} → l < k → ∀ y → sum {d₁} (λ x → φ k x * T (x , y , σ l , tt)) ≈ 0#)
  (nz : ∀ k → ∃ λ y → ¬ (sum {d₁} (λ x → φ k x * T (x , y , σ k , tt)) ≈ 0#))
  (scalars : Σ (Fin (ℕ.suc n) → Carrier) (CF.Distinct {V = Fin d₂ → Carrier} {S = Carrier} id ray)) where

  private
    G : Fin n → Fin n → Fin d₂ → Carrier
    G k l y = sum {d₁} (λ x → φ k x * T (x , y , σ l , tt))

    lin : Fin n → (Fin d₂ → Carrier) → Carrier
    lin k u = sum {d₂} (λ y → u y * G k k y)

    S : Matrix n d₃
    S l s = I (σ l) s

    Φ : Matrix n d₁
    Φ = φ

    -- Entry (Φ·N·Sᵀ) k l = Σ_y u y · G k l y.
    entry : ∀ (u : Fin d₂ → Carrier) k l →
            ((Φ · contract₂ T u) · S ᵀ) k l ≈ sum {d₂} (λ y → u y * G k l y)
    entry u k l = begin
      sum {d₃} (λ s → (Φ · contract₂ T u) k s * I (σ l) s)
        ≈⟨ sum-cong-≋ {d₃} (λ s → *-comm _ _) ⟩
      sum {d₃} (λ s → I (σ l) s * (Φ · contract₂ T u) k s)
        ≈⟨ delta-left (σ l) (λ s → (Φ · contract₂ T u) k s) ⟩
      sum {d₁} (λ x → φ k x * sum {d₂} (λ y → u y * T (x , y , σ l , tt)))
        ≈⟨ sum-cong-≋ {d₁} (λ x → *-distribˡ-sum {d₂} (φ k x) (λ y → u y * T (x , y , σ l , tt))) ⟩
      sum {d₁} (λ x → sum {d₂} (λ y → φ k x * (u y * T (x , y , σ l , tt))))
        ≈⟨ ∑-comm {d₁} {d₂} (λ x y → φ k x * (u y * T (x , y , σ l , tt))) ⟩
      sum {d₂} (λ y → sum {d₁} (λ x → φ k x * (u y * T (x , y , σ l , tt))))
        ≈⟨ sum-cong-≋ {d₂} (λ y → sum-cong-≋ {d₁} (λ x → trans (sym (*-assoc (φ k x) (u y) _))
             (trans (*-cong (*-comm (φ k x) (u y)) refl) (*-assoc (u y) (φ k x) _)))) ⟩
      sum {d₂} (λ y → sum {d₁} (λ x → u y * (φ k x * T (x , y , σ l , tt))))
        ≈⟨ sum-cong-≋ {d₂} (λ y → sym (*-distribˡ-sum {d₁} (u y) (λ x → φ k x * T (x , y , σ l , tt)))) ⟩
      sum {d₂} (λ y → u y * G k l y) ∎

    affine : ∀ k → CF.Affine id ray (lin k)
    affine k v s w = affine-sum v w (G k k) s

    nonzero : ∀ k → CF.Nonzero id ray (λ _ → ⊤) (lin k)
    nonzero k with nz k
    ... | y , ny = (λ y′ → I y y′) , tt , λ e → ny (trans (sym (delta-left y (G k k))) e)

  -- One vector u in leg 2 and an identity block of size n between legs 1 and 3.
  tall-extraction : Restricts T (E₁₃ n)
  tall-extraction with CF.avoid {V = Fin d₂ → Carrier} {S = Carrier} id ray n (λ _ → 0#) lin affine nonzero
                         (proj₁ scalars) (proj₂ scalars)
  ... | u , good = tall T u (L · Φ) S prf
    where
      Δ : Matrix n n
      Δ = (Φ · contract₂ T u) · S ᵀ

      tri-Δ : TLI.Triangular Δ
      tri-Δ = record
        { below = λ {k} {l} lt → trans (entry u k l) (zero-sum {d₂} u (G k l) (tri lt))
        ; diag = λ k e → good k (trans (sym (entry u k k)) e)
        }

      L : Matrix n n
      L = proj₁ (TLI.left-inverse Δ tri-Δ)

      prf : (((L · Φ) · contract₂ T u) · S ᵀ) ≋ I
      prf = ≋-trans (·-cong (·-assoc L Φ (contract₂ T u)) (λ _ _ → refl))
            (≋-trans (·-assoc L (Φ · contract₂ T u) (S ᵀ)) (proj₂ (TLI.left-inverse Δ tri-Δ)))
