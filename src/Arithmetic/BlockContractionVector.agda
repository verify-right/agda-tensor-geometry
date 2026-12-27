{-# OPTIONS --safe --without-K #-}
-- One vector in leg 2 that keeps every new image direction of a three-leg tensor, with the rank it leaves.
--
-- Setting. 𝔽_q finite field, T : a · b · n, slices Mᵢ(x,y) = T(x,y,i), rᵢ = `rk T i` the rank increments of
-- Arithmetic.GreedyRankCut, c₊ = #{i | rᵢ ≠ 0} = Σℕ (supp (rk T)).  For a vector u in leg 2, the contraction
-- `contract₂ T u` is the matrix of columns Mᵢu.
--   * `contract-vector`  If 𝔽_q has R + 1 distinct scalars and c₊ ≤ R, there is u with c₊ ≤ rank [M₀u … Mₙ₋₁u].
-- Proof. `Arithmetic.PairwiseFill.tall-ctx` gives T ≳ E₁₃(c₊) from c₊ + 1 distinct scalars: for each active i,
-- `RankSeparation.separate` gives ψᵢ vanishing on the columns of M₀,…,Mᵢ₋₁ with ψᵢ(Mᵢy) ≠ 0 for some y, so
-- φᵢ = ψᵢ∘Mᵢ is a nonzero functional on leg 2; `ColumnFlush.avoid` gives one u with φᵢ(u) ≠ 0 for all active i,
-- i.e. Mᵢu ∉ colspan[M₀ … Mᵢ₋₁].  The c₊ × c₊ matrix (ψₖ(M_{σₗ}u)) is triangular with nonzero diagonal, which is
-- the chain independence of Chen–Yuan, arXiv:2611.28474v2, Lemma 3.1 (as reported); it has a left inverse
-- (Arithmetic.TriangularLeftInverse).  The leg-2 map of the restriction is a row u, and
-- A·(contract₂ T u)·Cᵀ = I_{c₊} gives rank (contract₂ T u) ≥ c₊ (`restricts-E₁₃`, `rank-identity-through`).
-- No matrix in GL_b is needed.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.BlockContractionVector {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_)
open import Data.Fin.Base using (Fin; _<_)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (id)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
import Data.Nat.Properties as ℕP
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → _⊗_ x y ≡ 𝟙
  inv′ {x} nz = inverse x nz

open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.KroneckerRank isField inverse nontrivial using (rank-productˡ)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor)
open CommutativeRing Field using (Carrier; _≈_; 0#; _*_; _+_)
import Arithmetic.ColumnFlush Field _≟_ inv′ as CF
open import Arithmetic.PairwiseFromRank Field _≟_ inv′ using (col; cols; Earlier; kills-earlier)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (rk; Scalars; shrink; enumerate; active-sep; tall-ctx; module Enumeration)
open import Arithmetic.PairwiseCount using (supp)
open import Arithmetic.PairwiseWitness (CommutativeRing.commutativeSemiring Field) using (contract₂; E₁₃)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring Field) using (Restricts; restricts; maps; witness)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (_∷_; []; act)
open import Matrix.Base (CommutativeRing.semiring Field) using (_·_; I; _ᵀ; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; _≋_)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid Field)
open CommutativeRing Field using (*-comm; *-assoc; *-cong)

------------------------------------------------------------------------
-- Rank of a matrix with a left and right factor that give the identity

private
  Id≋I : ∀ k i j → Id k i j ≡ I {k} i j
  Id≋I (ℕ.suc k) Fin.zero Fin.zero = refl
  Id≋I (ℕ.suc k) Fin.zero (Fin.suc j) = refl
  Id≋I (ℕ.suc k) (Fin.suc i) Fin.zero = refl
  Id≋I (ℕ.suc k) (Fin.suc i) (Fin.suc j) = Id≋I k i j

  ·≈∙ : ∀ {m k n} (X : Matrix m k) (Y : Matrix k n) i j → (X · Y) i j ≡ (X ∙ Y) i j
  ·≈∙ X Y i j = refl

-- A·N·Cᵀ = I_r forces rank N ≥ r.
rank-identity-through : ∀ {r a n} (A : Matrix r a) (N : Matrix a n) (C : Matrix r n) →
  ((A · N) · C ᵀ) ≋ I → r ℕ.≤ Solve.rank N
rank-identity-through {r} A N C h =
  ℕP.≤-trans (ℕP.≤-reflexive (sym (rank-identity r)))
    (ℕP.≤-trans (ℕP.≤-reflexive (rank-cong {X = Id r} {Y = (A ∙ N) ∙ (C ᵀ)} eq))
      (ℕP.≤-trans (Product.rank-productʳ (A ∙ N) (C ᵀ)) (rank-productˡ A N)))
  where
  eq : ∀ i j → Id r i j ≡ ((A ∙ N) ∙ (C ᵀ)) i j
  eq i j = trans (Id≋I r i j) (trans (sym (h i j))
    (sum-cong-≋ {_} (λ l → cong (λ z → z * C j l) (·≈∙ A N i l))))

------------------------------------------------------------------------
-- The leg-2 row of a restriction to E₁₃ is a contracting vector

private
  pull : ∀ u c t → u * (c * t) ≡ c * (u * t)
  pull u c t = trans (sym (*-assoc u c t)) (trans (*-cong (*-comm u c) refl) (*-assoc c u t))

  swap3 : ∀ a b n → a * (b * n) ≡ (a * n) * b
  swap3 a b n = trans (*-cong refl (*-comm b n)) (sym (*-assoc a n b))

  -- Σₓ A a x · Σ_y B b y · N x y = ((A·N)·Bᵀ) a b.
  two-leg : ∀ {r s d₁ d₂} (A : Matrix r d₁) (B : Matrix s d₂) (N : Matrix d₁ d₂) a b →
            sum {d₁} (λ x → A a x * sum {d₂} (λ y → B b y * N x y)) ≡ ((A · N) · B ᵀ) a b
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

-- A restriction T ≳ E₁₃(r) is a vector u in leg 2 and matrices A, C with A·(contract₂ T u)·Cᵀ = I.
restricts-E₁₃ : ∀ {r d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Restricts T (E₁₃ r) →
  Σ (Fin d₂ → Carrier) λ u → Σ (Matrix r d₁) λ A → Σ (Matrix r d₃) λ C → ((A · contract₂ T u) · C ᵀ) ≋ I
restricts-E₁₃ {r} {d₁} {d₂} {d₃} T (restricts (A ∷ B ∷ C ∷ []) w) = u , A , C , h
  where
  u : Fin d₂ → Carrier
  u y = B Fin.zero y

  swap : ∀ x c → sum {d₂} (λ y → u y * sum {d₃} (λ k → C c k * T (x , y , k , tt)))
               ≡ sum {d₃} (λ k → C c k * contract₂ T u x k)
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

  h : ((A · contract₂ T u) · C ᵀ) ≋ I
  h a c = begin
    ((A · contract₂ T u) · C ᵀ) a c
      ≈⟨ sym (two-leg A C (contract₂ T u) a c) ⟩
    sum {d₁} (λ x → A a x * sum {d₃} (λ k → C c k * contract₂ T u x k))
      ≈⟨ sum-cong-≋ {d₁} (λ x → *-cong refl (sym (swap x c))) ⟩
    sum {d₁} (λ x → A a x * sum {d₂} (λ y → u y * sum {d₃} (λ k → C c k * T (x , y , k , tt))))
      ≈⟨ w (a , Fin.zero , c , tt) ⟩
    I a c ∎

------------------------------------------------------------------------
-- Main result

-- T ≳ E₁₃(c₊) from R + 1 distinct scalars with c₊ ≤ R (`Arithmetic.PairwiseFill.tall-rank` with a smaller supply).
tall-rank-bounded : ∀ {d₁ d₂ d₃ R} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₂ R → Σℕ (supp (rk T)) ℕ.≤ R →
  Restricts T (E₁₃ (Σℕ (supp (rk T))))
tall-rank-bounded {d₂ = d₂} {d₃ = d₃} {R = R} T sc c≤R = subst (λ m → Restricts T (E₁₃ m)) count
  (tall-ctx T σ inc (λ k → active-sep T (σ k) (active k)) (shrink {d₂} (subst (ℕ._≤ R) (sym count) c≤R) sc))
  where open Enumeration (enumerate d₃ (rk T))

-- With R + 1 distinct scalars and c₊ ≤ R there is u in leg 2 with c₊ ≤ rank [M₀u … Mₙ₋₁u].
contract-vector : ∀ {d₁ d₂ d₃ R} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₂ R → Σℕ (supp (rk T)) ℕ.≤ R →
  Σ (Fin d₂ → Carrier) λ u → Σℕ (supp (rk T)) ℕ.≤ Solve.rank (contract₂ T u)
contract-vector T sc c≤R = go (restricts-E₁₃ T (tall-rank-bounded T sc c≤R))
  where
  go : (Σ (Fin _ → Carrier) λ u → Σ (Matrix (Σℕ (supp (rk T))) _) λ A → Σ (Matrix (Σℕ (supp (rk T))) _) λ C →
        ((A · contract₂ T u) · C ᵀ) ≋ I) → _
  go (u , A , C , h) = u , rank-identity-through A (contract₂ T u) C h
