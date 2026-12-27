{-# OPTIONS --safe --without-K #-}
-- Explicit restriction witnesses for the two EPR extractions of a three-leg tensor
-- (Chen–Yuan, arXiv:2611.28474v2, Theorem 3.2 as reported, case k = 3, I = {1}; see Arithmetic.PairwiseCount).
--
-- Let T have shape d₁ · d₂ · d₃ and let E₁₂(r), E₁₃(r) be the EPR tensors of shape r·r·1 and r·1·r with entries δ_{ab}.
--   * `wide`: if A·Mᵢ·Bᵀ = I_r for the slice Mᵢ(x,y) = T(x,y,i), then T restricts to E₁₂(r) by the leg maps (A, B, eᵢ).
--   * `tall`: if A·N·Cᵀ = I_r for the contraction N(x,k) = Σ_y u(y)·T(x,y,k) of leg 2 with a vector u, then T restricts to
--     E₁₃(r) by the leg maps (A, u, C).
-- Both are matrix identities between explicit maps; no field hypothesis occurs.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.PairwiseWitness {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R using (Tensor; Maps; _∷_; []; act)
open import Tensor.Restriction R using (Restricts; restricts)
open import Matrix.Base semiring
  using (Matrix; _≋_; _·_; I; _ᵀ; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; delta-left)

-- EPR tensors on legs 1–2 and 1–3 of a three-leg shape.
E₁₂ : ∀ r → Tensor (r ∷ r ∷ 1 ∷ [])
E₁₂ r (a , b , _ , tt) = I a b

E₁₃ : ∀ r → Tensor (r ∷ 1 ∷ r ∷ [])
E₁₃ r (a , _ , c , tt) = I a c

private
  swap3 : ∀ a b n → a * (b * n) ≈ (a * n) * b
  swap3 a b n = begin
    a * (b * n) ≈⟨ *-cong refl (*-comm b n) ⟩
    a * (n * b) ≈⟨ sym (*-assoc a n b) ⟩
    (a * n) * b ∎

  -- Σₓ A a x · Σ_y B b y · N x y = ((A·N)·Bᵀ) a b.
  two-leg : ∀ {r s d₁ d₂} (A : Matrix r d₁) (B : Matrix s d₂) (N : Matrix d₁ d₂) a b →
            sum {d₁} (λ x → A a x * sum {d₂} (λ y → B b y * N x y)) ≈ ((A · N) · B ᵀ) a b
  two-leg {d₁ = d₁} {d₂} A B N a b = begin
    sum {d₁} (λ x → A a x * sum {d₂} (λ y → B b y * N x y))
      ≈⟨ sum-cong-≋ {d₁} (λ x → *-distribˡ-sum {d₂} (A a x) (λ y → B b y * N x y)) ⟩
    sum {d₁} (λ x → sum {d₂} (λ y → A a x * (B b y * N x y)))
      ≈⟨ ∑-comm {d₁} {d₂} (λ x y → A a x * (B b y * N x y)) ⟩
    sum {d₂} (λ y → sum {d₁} (λ x → A a x * (B b y * N x y)))
      ≈⟨ sum-cong-≋ {d₂} (λ y → sum-cong-≋ {d₁} (λ x → swap3 (A a x) (B b y) (N x y))) ⟩
    sum {d₂} (λ y → sum {d₁} (λ x → (A a x * N x y) * B b y))
      ≈⟨ sum-cong-≋ {d₂} (λ y → sym (*-distribʳ-sum {d₁} (B b y) (λ x → A a x * N x y))) ⟩
    ((A · N) · B ᵀ) a b ∎

-- Leg maps (A, B, eᵢ): the slice Mᵢ with A·Mᵢ·Bᵀ = I_r gives T ≳ E₁₂(r).
wide : ∀ {r d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (i : Fin d₃)
       (A : Matrix r d₁) (B : Matrix r d₂) →
       ((A · (λ x y → T (x , y , i , tt))) · B ᵀ) ≋ I →
       Restricts T (E₁₂ r)
wide {r} {d₁} {d₂} {d₃} T i A B h = restricts (A ∷ B ∷ (λ _ k → I i k) ∷ []) w
  where
    w : ∀ ix → act (A ∷ B ∷ (λ _ k → I i k) ∷ []) T ix ≈ E₁₂ r ix
    w (a , b , _ , tt) = begin
      sum {d₁} (λ x → A a x * sum {d₂} (λ y → B b y * sum {d₃} (λ k → I i k * T (x , y , k , tt))))
        ≈⟨ sum-cong-≋ {d₁} (λ x → *-cong refl (sum-cong-≋ {d₂} (λ y → *-cong refl (delta-left i (λ k → T (x , y , k , tt)))))) ⟩
      sum {d₁} (λ x → A a x * sum {d₂} (λ y → B b y * T (x , y , i , tt)))
        ≈⟨ two-leg A B (λ x y → T (x , y , i , tt)) a b ⟩
      ((A · (λ x y → T (x , y , i , tt))) · B ᵀ) a b ≈⟨ h a b ⟩
      I a b ∎

-- Contraction of leg 2 with u: N x k = Σ_y u y · T(x,y,k).
contract₂ : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → (Fin d₂ → Carrier) → Matrix d₁ d₃
contract₂ {d₂ = d₂} T u x k = sum {d₂} (λ y → u y * T (x , y , k , tt))

private
  pull : ∀ u c t → u * (c * t) ≈ c * (u * t)
  pull u c t = trans (sym (*-assoc u c t)) (trans (*-cong (*-comm u c) refl) (*-assoc c u t))

-- Leg maps (A, u, C): the contraction N with A·N·Cᵀ = I_r gives T ≳ E₁₃(r).
tall : ∀ {r d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (u : Fin d₂ → Carrier)
       (A : Matrix r d₁) (C : Matrix r d₃) →
       ((A · contract₂ T u) · C ᵀ) ≋ I →
       Restricts T (E₁₃ r)
tall {r} {d₁} {d₂} {d₃} T u A C h = restricts (A ∷ (λ _ y → u y) ∷ C ∷ []) w
  where
    swap : ∀ x c → sum {d₂} (λ y → u y * sum {d₃} (λ k → C c k * T (x , y , k , tt)))
                 ≈ sum {d₃} (λ k → C c k * contract₂ T u x k)
    swap x c = begin
      sum {d₂} (λ y → u y * sum {d₃} (λ k → C c k * T (x , y , k , tt)))
        ≈⟨ sum-cong-≋ {d₂} (λ y → *-distribˡ-sum {d₃} (u y) (λ k → C c k * T (x , y , k , tt))) ⟩
      sum {d₂} (λ y → sum {d₃} (λ k → u y * (C c k * T (x , y , k , tt))))
        ≈⟨ ∑-comm {d₂} {d₃} (λ y k → u y * (C c k * T (x , y , k , tt))) ⟩
      sum {d₃} (λ k → sum {d₂} (λ y → u y * (C c k * T (x , y , k , tt))))
        ≈⟨ sum-cong-≋ {d₃} (λ k → sum-cong-≋ {d₂} (λ y → pull (u y) (C c k) (T (x , y , k , tt)))) ⟩
      sum {d₃} (λ k → sum {d₂} (λ y → C c k * (u y * T (x , y , k , tt))))
        ≈⟨ sum-cong-≋ {d₃} (λ k → sym (*-distribˡ-sum {d₂} (C c k) (λ y → u y * T (x , y , k , tt)))) ⟩
      sum {d₃} (λ k → C c k * contract₂ T u x k) ∎

    w : ∀ ix → act (A ∷ (λ _ y → u y) ∷ C ∷ []) T ix ≈ E₁₃ r ix
    w (a , _ , c , tt) = begin
      sum {d₁} (λ x → A a x * sum {d₂} (λ y → u y * sum {d₃} (λ k → C c k * T (x , y , k , tt))))
        ≈⟨ sum-cong-≋ {d₁} (λ x → *-cong refl (swap x c)) ⟩
      sum {d₁} (λ x → A a x * sum {d₃} (λ k → C c k * contract₂ T u x k))
        ≈⟨ two-leg A C (contract₂ T u) a c ⟩
      ((A · contract₂ T u) · C ᵀ) a c ≈⟨ h a c ⟩
      I a c ∎
