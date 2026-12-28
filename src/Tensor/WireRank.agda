{-# OPTIONS --safe --without-K #-}
-- Flattening ranks of a wire.
--
-- A wire of width m is the m × m identity matrix regarded as a tensor with two legs of dimension m,
-- W(i, j) = δᵢⱼ.  Over a field, its flattening rank across a cut is
--
--   m   if the cut separates the two legs   (`rank-wire-separated`),
--   1   if both legs lie on one side        (`rank-wire-left`, `rank-wire-right`; needs m ≥ 1),
--
-- that is m ^ (0 or 1) (`rank-wire`).  A wire between two of several legs is this tensor tensored with
-- tensors of dimension 1 on the other legs, which does not change flattening ranks.  Together with
-- `Arithmetic.FourPointCondition` this makes the flattening rank across a cut at wires of a four-leg
-- tensor a one-edge tree (`rank-wire-four-point`).
-- Source: Strassen, "The asymptotic spectrum of tensors" (1988), doi:10.1515/crll.1988.384.102 (flattening
-- ranks); the wire and the four-point statement are those of the head comment of `New/Seed/Main.lean`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.WireRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _*_; _^_; _⊔_; s≤s; z≤n)
open import Arithmetic.FourPointCondition using (p₀; p₁; p₂; p₃; sep; cut; cut-four-point; four-point-pow)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity; rank≤columns)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-through)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
open import Tensor.IndexFin using (size)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten; rank-flatten-≤; factor-flatten)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor; Index; sum)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Field) using (Factor; left; right; equal)

wire : ∀ m → Tensor (m ∷ m ∷ [])
wire m (i , j , tt) = if does (i ≟ j) then 𝟙 else 𝟘

-- Both legs on one side: the flattening has one column (or one row).
rank-wire-left≤ : ∀ m → Solve.rank (flatten {m ∷ m ∷ []} {[]} (wire m)) ≤ 1
rank-wire-left≤ m = rank≤columns (flatten {m ∷ m ∷ []} {[]} (wire m))

rank-wire-right≤ : ∀ m → Solve.rank (flatten {[]} {m ∷ m ∷ []} (wire m)) ≤ 1
rank-wire-right≤ m = rank≤rows (flatten {[]} {m ∷ m ∷ []} (wire m))

rank-wire-separated≤ : ∀ m → Solve.rank (flatten {m ∷ []} {m ∷ []} (wire m)) ≤ m
rank-wire-separated≤ m = NP.≤-trans (rank≤rows (flatten {m ∷ []} {m ∷ []} (wire m))) (NP.≤-reflexive (NP.*-identityʳ m))

-- Lower bounds.
private
  open import Data.Empty using (⊥-elim)
  import LinearAlgebra.RankTranspose isField inverse nontrivial as RT

  -- A wire is not zero, so it has no factorization with no terms.
  positive : ∀ {r ds es} {W : Tensor (ds ++ es)} (x : Index (ds ++ es)) → W x ≡ 𝟙 → Factor {ds} {es} r W → 1 ≤ r
  positive {r = suc r} x w F = s≤s z≤n
  positive {r = zero} x w F = ⊥-elim (nontrivial (trans (sym w) (equal F x)))

rank-wire-left≥ : ∀ n → 1 ≤ Solve.rank (flatten {suc n ∷ suc n ∷ []} {[]} (wire (suc n)))
rank-wire-left≥ n = positive (Fin.zero , Fin.zero , tt) refl (factor-flatten {suc n ∷ suc n ∷ []} {[]} (wire (suc n)))

rank-wire-right≥ : ∀ n → 1 ≤ Solve.rank (flatten {[]} {suc n ∷ suc n ∷ []} (wire (suc n)))
rank-wire-right≥ n = positive (Fin.zero , Fin.zero , tt) refl (factor-flatten {[]} {suc n ∷ suc n ∷ []} (wire (suc n)))

-- The identity matrix factors through Fin r, so r ≥ m.
rank-wire-separated≥ : ∀ m → m ≤ Solve.rank (flatten {m ∷ []} {m ∷ []} (wire m))
rank-wire-separated≥ m = go (Solve.rank (flatten {m ∷ []} {m ∷ []} (wire m))) (factor-flatten {m ∷ []} {m ∷ []} (wire m))
  where
  go : ∀ r → Factor {m ∷ []} {m ∷ []} r (wire m) → m ≤ r
  go r F = subst (_≤ r) (RT.rank-identity m) (subst (_≤ r) (sym (RT.rank-cong {M = Id m} {M′ = X ∙ Y} eq)) (rank-through X Y))
    where
    X : Matrix m r
    X i k = left F k (i , tt)
    Y : Matrix r m
    Y k j = right F k (j , tt)
    eq : ∀ i j → Id m i j ≡ (X ∙ Y) i j
    eq i j = equal F (i , j , tt)

-- The wire at two legs whose sides are a, b (true = left): its flattening rank across the cut.
cutRank : ℕ → Bool → Bool → ℕ
cutRank m true true = Solve.rank (flatten {m ∷ m ∷ []} {[]} (wire m))
cutRank m false false = Solve.rank (flatten {[]} {m ∷ m ∷ []} (wire m))
cutRank m true false = Solve.rank (flatten {m ∷ []} {m ∷ []} (wire m))
cutRank m false true = Solve.rank (flatten {m ∷ []} {m ∷ []} (wire m))

-- Matches the cut metric: the rank is m ^ 1 if the legs are separated and m ^ 0 otherwise.
rank-wire : ∀ n a b → cutRank (suc n) a b ≡ suc n ^ sep a b
rank-wire n true true = NP.≤-antisym (rank-wire-left≤ (suc n)) (rank-wire-left≥ n)
rank-wire n false false = NP.≤-antisym (rank-wire-right≤ (suc n)) (rank-wire-right≥ n)
rank-wire n true false = NP.≤-antisym (NP.≤-trans (rank-wire-separated≤ (suc n)) (NP.≤-reflexive (sym (NP.^-identityʳ (suc n))))) (NP.≤-trans (NP.≤-reflexive (NP.^-identityʳ (suc n))) (rank-wire-separated≥ (suc n)))
rank-wire n false true = NP.≤-antisym (NP.≤-trans (rank-wire-separated≤ (suc n)) (NP.≤-reflexive (sym (NP.^-identityʳ (suc n))))) (NP.≤-trans (NP.≤-reflexive (NP.^-identityʳ (suc n))) (rank-wire-separated≥ (suc n)))

-- Four-point condition for the wire ranks across any 2-colouring of four points.
rank-wire-four-point : ∀ n (c : Fin 4 → Bool) →
  cutRank (suc n) (c p₀) (c p₂) * cutRank (suc n) (c p₁) (c p₃)
    ≤ (cutRank (suc n) (c p₀) (c p₁) * cutRank (suc n) (c p₂) (c p₃))
      ⊔ (cutRank (suc n) (c p₀) (c p₃) * cutRank (suc n) (c p₁) (c p₂))
rank-wire-four-point n c
  rewrite rank-wire n (c p₀) (c p₂) | rank-wire n (c p₁) (c p₃) | rank-wire n (c p₀) (c p₁)
        | rank-wire n (c p₂) (c p₃) | rank-wire n (c p₀) (c p₃) | rank-wire n (c p₁) (c p₂)
  = four-point-pow (suc n) (cut c) (s≤s z≤n) (cut-four-point c)
