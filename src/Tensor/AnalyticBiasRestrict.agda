{-# OPTIONS --safe --without-K #-}
-- Monotonicity of the zero count under restriction, one leg (d = 1).
--
-- Source statement (partition-rank-vs-analytic-rank, Lemma 3.1(a); Lovett, "The analytic rank of tensors
-- and its applications", doi:10.19086/da.8390, Section 2): for a linear map M over F_q and any linear map
-- λ, Pr_y[M λ y = 0] = q^{−rank(Mλ)} ≥ q^{−rank M} = Pr_x[M x = 0], since rank(Mλ) ≤ rank M.
-- λ need not be injective. In cleared integer form, for F : K^n → K^w linear (`Map w (n ∷ [])`) and
-- the restriction F′(y) = F(Lᵀ y), F′ o = act (L ∷ []) (F o), L : m × n:
--   Zero F · q^m ≤ Zero F′ · q^n                                              (`restrict-zero`)
-- i.e. Zero F / q^n ≤ Zero F′ / q^m. Both counts are kernel counts (`zero-via-matrix`: Zero F = q^nullity);
-- the inequality is rank(M·Lᵀ) ≤ rank M (`LinearAlgebra.ImageCount.Product.rank-productʳ`) with rank–nullity.
-- Needs a field. Multilinear d ≥ 2: see `LESSONS` of the branch (the proof applies the case d = 1 one leg
-- at a time and sums over the other legs; not formalised here).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.AnalyticBiasRestrict {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
import Data.Nat.Base
open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Base as Fin using (toℕ)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; lookup)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (does)
open import Algebra.Bundles using (CommutativeRing)
open import Counting.Finite using (Finite; size; to; count; indicator; vectors; does-⇔)
open import Counting.FunctionCount using (vectors-size)
open import Counting.CountProduct using (finite-×)
open import Counting.CountConvolution using (count-pairs)
open import Tensor.Index using (Shape; Index)
open import Tensor.AnalyticBias isField
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; dot; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.KernelCount isField inverse using (kernel?)
open import LinearAlgebra.ConditionalFibre isField inverse nontrivial using (kernel-count-vectors)

private
  Field : CommutativeRing _ _
  Field = record { isCommutativeRing = isField }

open CommutativeRing Field using (*-comm)
import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid as NS
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)

------------------------------------------------------------------------
-- One-leg maps are matrices; their zero count is a kernel count

mat : ∀ {w n} → Map w (n ∷ []) → Matrix w n
mat F o i = F o (i , tt)

-- F vanishes at (v, tt) iff the matrix H (equal to F on unit vectors) kills v.
vanishes⇔kernel : ∀ {w n} (F : Map w (n ∷ [])) (H : Matrix w n) → (∀ o j → F o (j , tt) ≡ H o j) →
  ∀ (v : Vec (Fin q) n) → Vanishes F (v , tt) ⇔ (∀ o → dot (H o) (lookup v) ≡ 𝟘)
vanishes⇔kernel {n = n} F H e v = mk⇔
  (λ van o → trans (sym (eqs o)) (van o))
  (λ ker o → trans (eqs o) (ker o))
  where
  eqs : ∀ o → evalT (F o) (v , tt) ≡ dot (H o) (lookup v)
  eqs o = sum-cong-≋ {n} (λ j → trans (cong (lookup v j ⊗_) (e o j)) (*-comm _ _))

zero-via-matrix : ∀ {w n} (F : Map w (n ∷ [])) (H : Matrix w n) → (∀ o j → F o (j , tt) ≡ H o j) →
  Zero F ≡ q ^ Solve.nullity H
zero-via-matrix {w} {n} F H e = trans (trans (count-pairs (vectors q n) (points []) (vanishes? F))
  (NS.sum-cong-≋ {n = size (vectors q n)} (λ i → trans (NP.+-identityʳ _)
    (cong indicator (does-⇔ (to⇔ i) (from⇔ i) (vanishes? F (to (vectors q n) i , tt)) (kernel? H (lookup (to (vectors q n) i))))))))
  (kernel-count-vectors H)
  where
  open import Function.Bundles using (module Equivalence)
  to⇔ = λ i → Equivalence.to (vanishes⇔kernel F H e (to (vectors q n) i))
  from⇔ = λ i → Equivalence.from (vanishes⇔kernel F H e (to (vectors q n) i))

------------------------------------------------------------------------
-- Restriction along L : m × n, F′(y) = F(Lᵀ y); F′ o = act (L ∷ []) (F o)

open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum)
import Data.Nat.Tactic.RingSolver as RS

restrict : ∀ {w n m} → Matrix m n → Map w (n ∷ []) → Map w (m ∷ [])
restrict L F o (j , tt) = sum (λ i → L j i ⊗ F o (i , tt))

N-leg : ∀ k → N (k ∷ []) ≡ q ^ k
N-leg k = trans (NP.*-identityʳ _) (vectors-size q k)

private
  1≤q : 1 ≤ q
  1≤q = NP.≤-trans (s≤s z≤n) (FP.toℕ<n 𝟘)

  arith : ∀ r r′ ν ν′ n m → r + ν ≡ n → r′ + ν′ ≡ m → r′ ≤ r → ν + m ≤ ν′ + n
  arith r r′ ν ν′ n m refl refl le = NP.≤-trans (NP.≤-reflexive (shuffle ν r′ ν′))
    (NP.≤-trans (NP.+-monoˡ-≤ (ν + ν′) le) (NP.≤-reflexive (shuffle′ r ν ν′)))
    where
    shuffle : ∀ a b c → a + (b + c) ≡ b + (a + c)
    shuffle = RS.solve-∀
    shuffle′ : ∀ a b c → a + (b + c) ≡ c + (a + b)
    shuffle′ = RS.solve-∀

-- Zero F · q^m ≤ Zero F′ · q^n.
-- Transpose.
tr : ∀ {n m} → Matrix m n → Matrix n m
tr L i j = L j i

restrict-zero : ∀ {w n m} (L : Matrix m n) (F : Map w (n ∷ [])) →
  Zero F * N (m ∷ []) ≤ Zero (restrict L F) * N (n ∷ [])
restrict-zero {w} {n} {m} L F rewrite zero-via-matrix F (mat F) (λ _ _ → refl)
  | zero-via-matrix (restrict L F) (mat F ∙ tr L) (λ o j → sum-cong-≋ {n} (λ i → *-comm _ _))
  | N-leg m | N-leg n = begin
  q ^ ν * q ^ m   ≡⟨ sym (NP.^-distribˡ-+-* q ν m) ⟩
  q ^ (ν + m)     ≤⟨ NP.^-monoʳ-≤ q {{Data.Nat.Base.>-nonZero 1≤q}} (arith (Solve.rank (mat F)) (Solve.rank (mat F ∙ tr L)) ν ν′ n m (Solve.rank-nullity (mat F)) (Solve.rank-nullity (mat F ∙ tr L)) (Product.rank-productʳ (mat F) (tr L))) ⟩
  q ^ (ν′ + n)    ≡⟨ NP.^-distribˡ-+-* q ν′ n ⟩
  q ^ ν′ * q ^ n  ∎
  where
  open NP.≤-Reasoning
  ν = Solve.nullity (mat F)
  ν′ = Solve.nullity (mat F ∙ tr L)

-- `restrict` is the leg-wise action `Tensor.Finite.act` of the one-leg family (L ∷ []) on each output table.
open import Tensor.Finite R using (act)
open import Tensor.Finite R using () renaming (Maps to Maps; _∷_ to _∷ᵐ_; [] to []ᵐ)

restrict≡act : ∀ {w n m} (L : Matrix m n) (F : Map w (n ∷ [])) o j → restrict L F o (j , tt) ≡ act (L ∷ᵐ []ᵐ) (F o) (j , tt)
restrict≡act L F o j = refl
