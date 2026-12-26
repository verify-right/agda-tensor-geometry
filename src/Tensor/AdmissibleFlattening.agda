{-# OPTIONS --safe --without-K #-}
-- Flattening rank is an admissible functional.
--
-- Model.  A tensor with a fixed cut of its legs into two groups, of total dimensions a
-- and b, flattens to an a × b matrix over a finite field.  The flattening of the n-th
-- tensor power is, up to a permutation of rows and columns (which does not change the
-- rank), the n-fold Kronecker power of the flattening; so the n-th graded piece is
-- `Pow n = Matrix (a ^ n) (b ^ n)`, with ⊗ the Kronecker product re-indexed along
-- a^(n+m) = a^n * a^m, and F = matrix rank.
--
-- The five laws are instances of existing rank theorems:
--   (i)   `add`    `LinearAlgebra.RankSum.rank-add`
--   (ii)  `mul`    `LinearAlgebra.KroneckerRank.kronecker-rank` (equality)
--   (iii) `perm`   commutativity of * on the two ranks given by (ii)
--   (iv)  `scale`  α·M and M have the same kernel for α ≠ 0 (`rank-scale` below)
--   (v)   `bdd`    rank ≤ number of columns b
-- This is the packaging of `Tensor.CutFlattenEquality.rank-flatten-kronCut-≡` (rank of
-- the flattening of a Kronecker product of cuts is the product of the ranks) as an
-- instance of `Tensor.AdmissibleFunctional`.  Flattening rank is Strassen's example of a
-- spectral point of tensors for matrices; the rate of flattening rank on T is its matrix
-- rank, so it only bounds the asymptotic rank from below.
-- Reference: V. Strassen, J. reine angew. Math. 384 (1988), 102–152,
-- https://doi.org/10.1515/crll.1988.384.102 ; Christandl–Hoeberechts–Nieuwboer–Vrana–Zuiddam, arXiv:2411.15789v2 (Definition 2.1 as cited in the review; not re-read).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.AdmissibleFlattening {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (a b : ℕ) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (_^_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-comm; ^-distribˡ-+-*)
  renaming (*-comm to *ₙ-comm)
open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Base using (combine; remQuot)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.PropositionalEquality
  using (refl; sym; trans; cong; cong₂; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; Kernel; dot; dot-scale; module Solve)
open import LinearAlgebra.KroneckerRank isField inverse nontrivial using (kronecker-rank)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-add; _+M_)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong; rank-same-kernel)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank≤columns)
open import Tensor.AdmissibleFunctional

private
  Fld : CommutativeRing _ _
  Fld = Field
  module Fd = CommutativeRing Fld
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Fld) as KR

------------------------------------------------------------------------
-- Matrices of tensor-power dimensions

Pow′ : ℕ → Set
Pow′ n = Matrix (a ^ n) (b ^ n)

rk : ∀ {n} → Pow′ n → ℕ
rk {n} M = Solve.rank {a ^ n} {b ^ n} M

-- Re-index a matrix along equalities of its dimensions.
recast : ∀ {m m′ n n′} → m ≡ m′ → n ≡ n′ → Matrix m n → Matrix m′ n′
recast refl refl M = M

rank-recast : ∀ {m m′ n n′} (e : m ≡ m′) (e′ : n ≡ n′) (M : Matrix m n) →
  Solve.rank (recast e e′ M) ≡ Solve.rank M
rank-recast refl refl M = refl

-- Pointwise equality of matrices.
infix 4 _≈′_
_≈′_ : ∀ {m n} → Matrix m n → Matrix m n → Set
M ≈′ N = ∀ i j → M i j ≡ N i j

kron : ∀ {n m} → Pow′ n → Pow′ m → Pow′ (n ℕ.+ m)
kron {n} {m} S U = recast (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m)) (S KR.⊗ U)

------------------------------------------------------------------------
-- (iv) scaling by a nonzero scalar does not change the rank

smul : ∀ {m n} → Fin q → Matrix m n → Matrix m n
smul α M i j = α Fd.* M i j

rank-scale : ∀ {m n} α (M : Matrix m n) → α ≢ 𝟘 → Solve.rank (smul α M) ≡ Solve.rank M
rank-scale α M nz with inverse α nz
... | β , αβ = rank-same-kernel (smul α M) M to from
  where
  open Fd using (_*_; 0#; 1#; *-assoc; *-comm; *-identityˡ; zeroʳ)
  to : ∀ x → Kernel (smul α M) x → Kernel M x
  to x k i =
    trans (sym (*-identityˡ _))
      (trans (cong (_* dot (M i) x) (trans (sym αβ) (Fd.*-comm α β)))
        (trans (*-assoc β α _)
          (trans (cong (β *_) (trans (sym (dot-scale α (M i) x)) (k i))) (zeroʳ β))))
  from : ∀ x → Kernel M x → Kernel (smul α M) x
  from x k i = trans (dot-scale α (M i) x) (trans (cong (α *_) (k i)) (zeroʳ α))

------------------------------------------------------------------------
-- Laws of the re-indexed Kronecker product

recast-≈ : ∀ {m m′ n n′} (e : m ≡ m′) (e′ : n ≡ n′) {M N : Matrix m n} →
  M ≈′ N → recast e e′ M ≈′ recast e e′ N
recast-≈ refl refl d = d

recast-+ : ∀ {m m′ n n′} (e : m ≡ m′) (e′ : n ≡ n′) (A B : Matrix m n) →
  recast e e′ (A +M B) ≈′ (recast e e′ A +M recast e e′ B)
recast-+ refl refl A B _ _ = refl

recast-smul : ∀ {m m′ n n′} (e : m ≡ m′) (e′ : n ≡ n′) α (A : Matrix m n) →
  recast e e′ (smul α A) ≈′ smul α (recast e e′ A)
recast-smul refl refl α A _ _ = refl

rank-subst : ∀ {n n′} (p : n ≡ n′) (M : Pow′ n) → rk {n′} (subst Pow′ p M) ≡ rk {n} M
rank-subst refl M = refl

rank-kron : ∀ {n m} (S : Pow′ n) (U : Pow′ m) → rk {n ℕ.+ m} (kron {n} {m} S U) ≡ rk {n} S ℕ.* rk {m} U
rank-kron {n} {m} S U = trans (rank-recast (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m)) (S KR.⊗ U))
  (kronecker-rank {a ^ n} {b ^ n} {a ^ m} {b ^ m} S U)

------------------------------------------------------------------------
-- The instance

flattening : AdmissibleFunctional
flattening = record
  { Scalar = Fin q
  ; Nonzero = λ α → α ≢ 𝟘
  ; Pow = Pow′
  ; _≈_ = _≈′_
  ; ≈-equiv = record { refl = λ _ _ → refl ; sym = λ e i j → sym (e i j) ; trans = λ e f i j → trans (e i j) (f i j) }
  ; _⊞_ = λ {n} → _+M_ {a ^ n} {b ^ n}
  ; _⊗_ = λ {n} {m} → kron {n} {m}
  ; _•_ = λ {n} → smul {a ^ n} {b ^ n}
  ; unit = λ _ _ → 𝟙
  ; ⊗-congˡ = λ {n} {m} {S} {S′} {U} e → recast-≈ (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m))
      (λ x y → cong (Fd._* _) (e _ _))
  ; ⊗-distrib = λ {n} {m} S T U i j →
      trans (recast-≈ (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m))
              (λ x y → Fd.distribʳ _ _ _) i j)
            (recast-+ (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m)) (S KR.⊗ U) (T KR.⊗ U) i j)
  ; ⊗-scale = λ {n} {m} α S U i j →
      trans (recast-≈ (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m))
              (λ x y → Fd.*-assoc _ _ _) i j)
            (recast-smul (sym (^-distribˡ-+-* a n m)) (sym (^-distribˡ-+-* b n m)) α (S KR.⊗ U) i j)
  ; ⊞-cong = λ e f i j → cong₂ _⊕_ (e i j) (f i j)
  ; F = λ {n} → rk {n}
  ; F-cong = λ {n} {S} {T} → rank-cong {a ^ n} {b ^ n} {S} {T}
  ; add = λ {n} → rank-add {a ^ n} {b ^ n}
  ; mul = λ {n} {m} S U → ≤-reflexive (rank-kron {n} {m} S U)
  ; perm = λ {n} {m} T U →
      trans (rank-kron {m} {n} U T)
        (trans (*ₙ-comm (rk {m} U) (rk {n} T))
          (sym (trans (rank-subst (+-comm n m) (kron {n} {m} T U)) (rank-kron {n} {m} T U))))
  ; scale = λ {n} α T nz → rank-scale {a ^ n} {b ^ n} α T nz
  ; bound = b ^ 1
  ; bdd = rank≤columns {a ^ 1} {b ^ 1}
  ; unit-F = rank≤columns {1} {1} (λ _ _ → 𝟙)
  }
