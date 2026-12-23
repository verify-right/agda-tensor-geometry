{-# OPTIONS --safe --without-K #-}
-- The halving driver for one-leg tensors (matrices) over a finite field F_q, against the real
-- zero count `Tensor.AnalyticBias.Zero` and the real certificates `Tensor.PartitionRank.PR`.
--
-- Objects are matrices M : w × n, viewed as the linear map `fun M` (zero count Z M = Zero (fun M) = q^nullity M,
-- `Tensor.ZeroRank`) and as the two-leg tensor `asTensor M` (`Tensor.PartitionRankFactor`).
-- `Step 1` holds with the split M = M + 0: from analytic rank ≤ a/b the bias gives rank M·b ≤ a
-- (`Tensor.HalvingDriverRank.rank-bias`) and `PR-rank` gives a certificate of length rank M.
-- Conclusion (`matrix-driver`): ARankLE q (q^n) (Zero (fun M)) a b ⇒ ∃ ℓ. PR ℓ (asTensor M) ∧ b·ℓ ≤ 2a.
-- Scope: d = 1 only. The hypothesis `Step C` for d ≥ 2 is not established here.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.HalvingDriverMatrix {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (w n : ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _∸_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (*-monoˡ-≤; ≤-refl; ≤-trans; *-comm; +-identityʳ; m^n>0; ^-monoʳ-≤; m∸n≤m; ≤-pred; ≤-reflexive)
open import Data.Fin.Base using (toℕ; fromℕ<) renaming (zero to fz)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-fromℕ<)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst; subst₂)
open import Tensor.BiasHalving using (Halves; ARankLE)
open import Tensor.AnalyticBias isField using (R; Zero; zero-≥1; zero-all; all-zero; N; Map)
open import Tensor.AnalyticBiasRestrict isField inverse nontrivial using (zero-via-matrix; N-leg)
open import Tensor.ZeroRank isField inverse nontrivial using (nullity-∸)
open import Tensor.PartitionRank R as P using (PR; nil; PR-+; PR-cong; 0ᵗ; _+ᵗ_)
open import Tensor.PartitionRankFactor isField inverse nontrivial using (asTensor; PR-rank)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank≤columns)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#) renaming (_+_ to _+F_; +-identityʳ to +F-identityʳ)

private
  1<q : 1 < q
  1<q = aux q 𝟘 𝟙 (λ e → nontrivial (sym e))
    where
    aux : ∀ m (a b : Fin m) → a ≢ b → 1 < m
    aux zero () _ _
    aux (suc zero) fz fz ne = ⊥-elim (ne refl)
    aux (suc (suc m)) _ _ _ = s≤s (s≤s z≤n)

import Tensor.HalvingDriverRank q n 1<q as HR

-- The linear map with coefficient matrix M.
fun : Matrix w n → Map w (n ∷ [])
fun M o (j , tt) = M o j

NN : ℕ
NN = q ^ n

Z : Matrix w n → ℕ
Z M = Zero (fun M)

Z≡ : ∀ M → Z M ≡ q ^ (n ∸ Solve.rank M)
Z≡ M = trans (zero-via-matrix (fun M) M (λ _ _ → refl)) (cong (q ^_) (nullity-∸ M))

private
  instance _ : Data.Nat.Base.NonZero q
  _ = Data.Nat.Base.>-nonZero (≤-trans (s≤s z≤n) (≤-trans (s≤s z≤n) 1<q))

Z≤N : ∀ M → Z M ≤ NN
Z≤N M = subst (_≤ NN) (sym (Z≡ M)) (^-monoʳ-≤ q (m∸n≤m n (Solve.rank M)))

Z≥1 : ∀ M → 1 ≤ Z M
Z≥1 M = zero-≥1 (fun M)

-- Z M = N forces M = 0, whose certificate is empty.
Z-full : ∀ M → Z M ≡ NN → PR 0 (asTensor M)
Z-full M e = nil (λ { (o , j , tt) → all-zero (fun M) (trans e (sym (N-leg n))) o (j , tt) })

PRM : ℕ → Matrix w n → Set
PRM ℓ M = PR ℓ (asTensor M)

-- F = Fm + Fr entrywise.
SplitM : Matrix w n → Matrix w n → Matrix w n → Set
SplitM F Fm Fr = ∀ o j → F o j ≡ Fm o j +F Fr o j

PR-split : ∀ {F Fm Fr r r′} → SplitM F Fm Fr → PRM r Fm → PRM r′ Fr → PRM (r + r′) F
PR-split s pm pr = PR-cong (PR-+ pm pr) (λ { (o , j , tt) → sym (s o j) })

open import Tensor.HalvingDriver Z NN q PRM SplitM PR-split Z≤N Z≥1 Z-full public

zeroM : Matrix w n
zeroM _ _ = 0#

step-1 : Step 1
step-1 M lt = M , zeroM , (λ o j → sym (+F-identityʳ (M o j))) , halves , cert
  where
  zeroZ : Z zeroM ≡ NN
  zeroZ = trans (zero-all (fun zeroM) (λ _ _ → refl)) (N-leg n)
  halves : Halves (Z zeroM) (Z M) NN
  halves = subst (λ x → Z M * NN ≤ x * x) (sym zeroZ) (*-monoˡ-≤ NN (Z≤N M))
  ρ = fromℕ< {Solve.rank M} {suc n} (s≤s (rank≤columns M))
  ρ-rank : toℕ ρ ≡ Solve.rank M
  ρ-rank = toℕ-fromℕ< (s≤s (rank≤columns M))
  Zρ : Z M ≡ HR.Z ρ
  Zρ = trans (Z≡ M) (cong (λ r → q ^ (n ∸ r)) (sym ρ-rank))
  cert : ∀ a b → ARankLE q NN (Z M) a b → Σ ℕ λ ℓ → PRM ℓ M × b * ℓ ≤ 1 * a
  cert a b h = Solve.rank M , PR-rank M , subst₂ _≤_ (*-comm (Solve.rank M) b) (sym (+-identityʳ a)) bound
    where
    bound : Solve.rank M * b ≤ a
    bound = subst (λ r → r * b ≤ a) ρ-rank (HR.rank-bias ρ a b (subst (λ z → ARankLE q NN z a b) Zρ h))

matrix-driver : ∀ M a b → ARankLE q NN (Z M) a b → Σ ℕ λ ℓ → PRM ℓ M × b * ℓ ≤ (1 + 1) * a
matrix-driver = driver 1 step-1
