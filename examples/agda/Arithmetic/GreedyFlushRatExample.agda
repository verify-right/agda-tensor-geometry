{-# OPTIONS --safe --without-K #-}
-- Satisfiability of the `Arithmetic.GreedyFlush` hypotheses over ℚ.
--
-- V = A = ℚ (one-dimensional), scalar type S = ℤ with ι the embedding ℤ → ℚ. Two blocks, each with rᵢ = 1:
--   block 0 (identity block): q = id,   z = 1,   P = 1, M₀ = id;
--   block 1 (constrained):    q = 2·,   z = 1/2, P = 1, M₁ = 2·.
-- Both blocks are active at t = 0, so the stage needs 2 + 1 = 3 distinct scalars, supplied by
-- `Arithmetic.RationalScalarSupply.supply`. The blocks, the factorization hypothesis and `scal` are constructed,
-- and the greedy run of length 1 yields the column 1/2 by `refl` (both functionals are nonzero there: id(1/2) = 1/2 and 2·(1/2) = 1).
-- This shows that the hypotheses are satisfiable. It is an instance check, not a field-size statement.
module Arithmetic.GreedyFlushRatExample where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Construct.TensorUnit using (leftModule)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; _<_)
import Data.Nat.Base
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)
open import Relation.Nullary.Negation using (¬_)
open import Level using (0ℓ)

open import Arithmetic.ColumnFlushRat using (K; inverse; ι)
open import Arithmetic.RationalScalarSupply using (supply)

Vℚ = leftModule {R = CommutativeRing.ring K}

1≢0 : ¬ (1ℚ ≡ 0ℚ)
1≢0 ()

import Arithmetic.GreedyFlush K Vℚ Vℚ ℚP._≟_ inverse 1≢0 ℤ ι as GFl
import Arithmetic.GreedyIterate K Vℚ ℚP._≟_ inverse 1≢0 ℤ ι ℚ as GI

open import Arithmetic.BiorthogonalExtension K Vℚ inverse using (Lin)
import Arithmetic.GreedyFlushSpan K Vℚ Vℚ ℚP._≟_ inverse 1≢0 ℤ ι as GFS
open GFS using (LinMap)
import Arithmetic.FlushState K Vℚ inverse as FV
open import Data.Integer.Base as ℤ using (+_)
open import Relation.Binary.PropositionalEquality using (trans; sym)

two half : ℚ
two = 1ℚ +ℚ 1ℚ
half = (+ 1) / 2

-- Scaling by c, as a functional and as a linear map.
scale : ℚ → ℚ → ℚ
scale c x = c *ℚ x

smul-comm : ∀ c a x → c *ℚ (a *ℚ x) ≡ a *ℚ (c *ℚ x)
smul-comm c a x = trans (sym (ℚP.*-assoc c a x)) (trans (cong (_*ℚ x) (ℚP.*-comm c a)) (ℚP.*-assoc a c x))

scale-lin : ∀ c → Lin (scale c)
scale-lin c = record { q-cong = cong (scale c) ; q-add = ℚP.*-distribˡ-+ c ; q-smul = smul-comm c }

scale-map : ∀ c → LinMap (scale c)
scale-map c = record { m-cong = cong (scale c) ; m-add = ℚP.*-distribˡ-+ c ; m-smul = smul-comm c }

coef : Fin 2 → ℚ
coef zero = 1ℚ
coef (suc zero) = two

zdual : Fin 2 → ℚ
zdual zero = 1ℚ
zdual (suc zero) = half

B : GI.Blocks
B = record
  { n = 2
  ; r = λ _ → 1
  ; q = λ i _ → scale (coef i)
  ; z = λ i _ → zdual i
  ; P = λ _ _ → 1ℚ
  ; lin = λ i _ _ → scale-lin (coef i)
  ; dual = dual
  ; off = off
  }
  where
    dual : ∀ i s → s Data.Nat.Base.< 1 → scale (coef i) (zdual i) ≡ 1ℚ
    dual zero zero _ = refl
    dual (suc zero) zero _ = refl
    dual _ (suc s) (s≤s ())
    off : ∀ i s s′ → s Data.Nat.Base.< 1 → s′ Data.Nat.Base.< 1 → ¬ (s ≡ s′) → scale (coef i) (zdual i) ≡ 0ℚ
    off i zero zero _ _ ne = ⊥-elim (ne refl)
    off i (suc s) _ (s≤s ()) _ _
    off i zero (suc s′) _ (s≤s ()) _

import Arithmetic.GreedyStepList K Vℚ ℚP._≟_ inverse 1≢0 ℤ ι as GS

-- Hypothesis `scal`: m + 1 distinct scalars at every step, m = number of active blocks.
scal : ∀ t → Σ (Fin (suc (length (GI.actives B t))) → ℤ) (λ σ → _)
scal t = supply GS.ray (length (GI.actives B t))

-- One step suffices: every block has r = 1 ≤ 1.
rt : ∀ i → GI.Blocks.r B i Data.Nat.Base.≤ 1
rt _ = s≤s z≤n

cols = GFl.columns B scal 1 rt

-- Hypothesis `Factorization`: Mᵢ v = qᵢ(v)·Pᵢ + 0 + 0, with M₀ = id, M₁ = 2·.
fact : GFS.Factorization B (λ i → proj₁ (cols i)) (λ i → scale (coef i)) (λ i → scale-map (coef i))
fact i v = 0ℚ , FV.span0 , sym (trans (ℚP.+-identityʳ _) (trans (ℚP.+-identityʳ _) (ℚP.*-identityʳ _)))

-- The flushed columns span every image (here: all of ℚ).
spans : ∀ i v → _
spans = GFl.flush-spans B scal 1 rt (λ i → scale (coef i)) (λ i → scale-map (coef i)) fact

-- The greedy run of length 1 returns the column 1/2, the scalar 1 along the ray with direction z₁.
column : GI.Run.us (GI.run B scal 1) ≡ (half ∷ [])
column = refl
