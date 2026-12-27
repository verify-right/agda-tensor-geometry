{-# OPTIONS --safe --without-K #-}
-- Restriction witnesses for 2×2×2 tensors over a field, from 2×2 inverses and unit entries.
--
-- Setting. T : 2 · 2 · 2 over a commutative ring with decidable equality in which nonzero elements are invertible.
--   * `wide-slice`, `wide-sum`: if the slice Mᵢ, or the sum M₀ + M₁, has nonzero determinant, then T ≳ E₁₂(2).
--     The leg maps are (N⁻¹, I, eᵢ) resp. (N⁻¹, I, (1,1)), with N⁻¹ the adjugate scaled by the inverse of det N.
--   * `tall-contraction`: if the contraction of leg 2 with a unit vector eᵦ has nonzero determinant, T ≳ E₁₃(2).
--   * `unit-wide`, `unit-tall`: a nonzero entry T(a,b,k) gives T ≳ E₁₂(1) and T ≳ E₁₃(1).
-- `wide-contract` generalizes `Arithmetic.PairwiseWitness.wide` from the slice eᵢ to any covector on leg 3.
-- No field size is assumed.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
module Arithmetic.Cube222Witness {c ℓ} (R : CommutativeRing c ℓ)
  (inv : ∀ {x} → ¬ (CommutativeRing._≈_ R x (CommutativeRing.0# R)) →
         Σ (CommutativeRing.Carrier R) λ y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.1# R)) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite commutativeSemiring using (Tensor; Maps; _∷_; []; act)
open import Tensor.Restriction commutativeSemiring using (Restricts; restricts)
open import Matrix.Base semiring
  using (Matrix; _≋_; _·_; I; _ᵀ; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; delta-left; delta-right)
open import Arithmetic.PairwiseWitness commutativeSemiring using (E₁₂; E₁₃; wide; tall; contract₂)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)

private
  0F 1F : Fin 2
  0F = zero
  1F = suc zero

-- Σ over Fin 2.
sum₂ : (f : Fin 2 → Carrier) → sum {2} f ≈ f 0F + f 1F
sum₂ f = +-cong refl (+-identityʳ _)

-- Determinant of a 2×2 matrix.
det₂ : Matrix 2 2 → Carrier
det₂ N = N 0F 0F * N 1F 1F - N 0F 1F * N 1F 0F

-- Adjugate scaled by s.
adj₂ : Matrix 2 2 → Carrier → Matrix 2 2
adj₂ N s zero zero = N 1F 1F * s
adj₂ N s zero (suc _) = - (N 0F 1F * s)
adj₂ N s (suc _) zero = - (N 1F 0F * s)
adj₂ N s (suc _) (suc _) = N 0F 0F * s

private
  adj-00 : ∀ a b c d s → (d * s) * a + (- (b * s)) * c ≈ s * (a * d - b * c)
  adj-00 = solve 5 (λ a b c d s → (d :* s) :* a :+ (:- (b :* s)) :* c := s :* (a :* d :+ :- (b :* c))) refl
  adj-01 : ∀ b d s → (d * s) * b + (- (b * s)) * d ≈ 0#
  adj-01 = solve 3 (λ b d s → (d :* s) :* b :+ (:- (b :* s)) :* d := con (+ 0)) refl
  adj-10 : ∀ a c s → (- (c * s)) * a + (a * s) * c ≈ 0#
  adj-10 = solve 3 (λ a c s → (:- (c :* s)) :* a :+ (a :* s) :* c := con (+ 0)) refl
  adj-11 : ∀ a b c d s → (- (c * s)) * b + (a * s) * d ≈ s * (a * d - b * c)
  adj-11 = solve 5 (λ a b c d s → (:- (c :* s)) :* b :+ (a :* s) :* d := s :* (a :* d :+ :- (b :* c))) refl

adj₂-left : ∀ N s → det₂ N * s ≈ 1# → (adj₂ N s · N) ≋ I
adj₂-left N s h zero zero = trans (sum₂ (λ l → adj₂ N s zero l * N l zero)) (trans (adj-00 (N 0F 0F) (N 0F 1F) (N 1F 0F) (N 1F 1F) s) (trans (*-comm s _) h))
adj₂-left N s h zero (suc zero) = trans (sum₂ (λ l → adj₂ N s zero l * N l (suc zero))) (adj-01 (N 0F 1F) (N 1F 1F) s)
adj₂-left N s h (suc zero) zero = trans (sum₂ (λ l → adj₂ N s (suc zero) l * N l zero)) (adj-10 (N 0F 0F) (N 1F 0F) s)
adj₂-left N s h (suc zero) (suc zero) = trans (sum₂ (λ l → adj₂ N s (suc zero) l * N l (suc zero))) (trans (adj-11 (N 0F 0F) (N 0F 1F) (N 1F 0F) (N 1F 1F) s) (trans (*-comm s _) h))

-- A·N = I and Iᵀ on the right.
·Iᵀ : ∀ {m n} (X : Matrix m n) → (X · I ᵀ) ≋ X
·Iᵀ {n = n} X i j = trans (sum-cong-≋ {n} (λ l → *-comm _ _)) (delta-left j (X i))

-- A left inverse of a 2×2 matrix with nonzero determinant, as a witness for A·N·Iᵀ = I.
inv₂ : (N : Matrix 2 2) → ¬ (det₂ N ≈ 0#) → Σ (Matrix 2 2) λ A → ((A · N) · I ᵀ) ≋ I
inv₂ N nz = adj₂ N s , λ i j → trans (·Iᵀ (adj₂ N s · N) i j) (adj₂-left N s (proj₂ (inv nz)) i j)
  where s = proj₁ (inv nz)

private
  swap3 : ∀ a b n → a * (b * n) ≈ (a * n) * b
  swap3 a b n = begin
    a * (b * n) ≈⟨ *-cong refl (*-comm b n) ⟩
    a * (n * b) ≈⟨ sym (*-assoc a n b) ⟩
    (a * n) * b ∎

  -- Σₓ A a x · Σ_y B b y · N x y = ((A·N)·Bᵀ) a b (the same identity is private in Arithmetic.PairwiseWitness).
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

-- Contraction of leg 3 with a covector v: N x y = Σ_k v k · T(x,y,k).
contract₃ : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → (Fin d₃ → Carrier) → Matrix d₁ d₂
contract₃ {d₃ = d₃} T v x y = sum {d₃} (λ k → v k * T (x , y , k , tt))

-- Leg maps (A, B, v): A·N·Bᵀ = I_r for N = contract₃ T v gives T ≳ E₁₂(r).
wide-contract : ∀ {r d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (v : Fin d₃ → Carrier)
                (A : Matrix r d₁) (B : Matrix r d₂) →
                ((A · contract₃ T v) · B ᵀ) ≋ I → Restricts T (E₁₂ r)
wide-contract T v A B h = restricts (A ∷ B ∷ (λ _ k → v k) ∷ []) w
  where
    w : ∀ ix → act (A ∷ B ∷ (λ _ k → v k) ∷ []) T ix ≈ E₁₂ _ ix
    w (a , b , _ , tt) = trans (two-leg A B (contract₃ T v) a b) (h a b)

wide-slice : (T : Tensor (2 ∷ 2 ∷ 2 ∷ [])) (i : Fin 2) →
             ¬ (det₂ (λ x y → T (x , y , i , tt)) ≈ 0#) → Restricts T (E₁₂ 2)
wide-slice T i nz = wide T i (proj₁ w) I (proj₂ w)
  where w = inv₂ (λ x y → T (x , y , i , tt)) nz

wide-sum : (T : Tensor (2 ∷ 2 ∷ 2 ∷ [])) → ¬ (det₂ (contract₃ T (λ _ → 1#)) ≈ 0#) → Restricts T (E₁₂ 2)
wide-sum T nz = wide-contract T (λ _ → 1#) (proj₁ w) I (proj₂ w)
  where w = inv₂ (contract₃ T (λ _ → 1#)) nz

tall-contraction : (T : Tensor (2 ∷ 2 ∷ 2 ∷ [])) (b : Fin 2) →
                   ¬ (det₂ (contract₂ T (I b)) ≈ 0#) → Restricts T (E₁₃ 2)
tall-contraction T b nz = tall T (I b) (proj₁ w) I (proj₂ w)
  where w = inv₂ (contract₂ T (I b)) nz

unit-wide : (T : Tensor (2 ∷ 2 ∷ 2 ∷ [])) (a b k : Fin 2) (s : Carrier) →
            T (a , b , k , tt) * s ≈ 1# → Restricts T (E₁₂ 1)
unit-wide T a b k s h = wide T k (λ _ x → I a x * s) (λ _ y → I b y) w
  where
    M : Matrix 2 2
    M x y = T (x , y , k , tt)
    w : (((λ (_ : Fin 1) x → I a x * s) · M) · (λ (_ : Fin 1) y → I b y) ᵀ) ≋ I
    w zero zero = begin
      sum {2} (λ l → sum {2} (λ x → (I a x * s) * M x l) * I b l)
        ≈⟨ sum-cong-≋ {2} (λ l → *-cong (trans (sum-cong-≋ {2} (λ x → *-assoc (I a x) s (M x l))) (delta-left a (λ x → s * M x l))) (refl {I b l})) ⟩
      sum {2} (λ l → (s * M a l) * I b l)
        ≈⟨ sum-cong-≋ {2} (λ l → *-comm (s * M a l) (I b l)) ⟩
      sum {2} (λ l → I b l * (s * M a l))
        ≈⟨ delta-left b (λ l → s * M a l) ⟩
      s * M a b ≈⟨ *-comm s (M a b) ⟩
      T (a , b , k , tt) * s ≈⟨ h ⟩
      1# ∎

unit-tall : (T : Tensor (2 ∷ 2 ∷ 2 ∷ [])) (a b k : Fin 2) (s : Carrier) →
            T (a , b , k , tt) * s ≈ 1# → Restricts T (E₁₃ 1)
unit-tall T a b k s h = tall T (I b) (λ _ x → I a x * s) (λ _ l → I k l) w
  where
    N : Matrix 2 2
    N = contract₂ T (I b)
    w : (((λ (_ : Fin 1) x → I a x * s) · N) · (λ (_ : Fin 1) l → I k l) ᵀ) ≋ I
    w zero zero = begin
      sum {2} (λ l → sum {2} (λ x → (I a x * s) * N x l) * I k l)
        ≈⟨ sum-cong-≋ {2} (λ l → *-cong (trans (sum-cong-≋ {2} (λ x → *-assoc (I a x) s (N x l)))
             (trans (delta-left a (λ x → s * N x l)) (*-cong refl (delta-left b (λ y → T (a , y , l , tt)))))) (refl {I k l})) ⟩
      sum {2} (λ l → (s * T (a , b , l , tt)) * I k l)
        ≈⟨ sum-cong-≋ {2} (λ l → *-comm (s * T (a , b , l , tt)) (I k l)) ⟩
      sum {2} (λ l → I k l * (s * T (a , b , l , tt)))
        ≈⟨ delta-left k (λ l → s * T (a , b , l , tt)) ⟩
      s * T (a , b , k , tt) ≈⟨ *-comm s (T (a , b , k , tt)) ⟩
      T (a , b , k , tt) * s ≈⟨ h ⟩
      1# ∎
