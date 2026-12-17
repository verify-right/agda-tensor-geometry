{-# OPTIONS --safe --without-K #-}
-- Perfect hiding of linear observations over 𝔽_q, with a constructive certificate.
-- For X uniform on 𝔽_q^n, once BX is known the possible values of AX form a coset of A(ker B) = im (A·K_B)
-- (`LinearAlgebra.ConditionalInformation`, agda-linear-algebra). AX leaks nothing beyond BX exactly when that
-- coset is a single point:
--   `perfect-hiding`: |im (A·K_B)| = 1  ⇔  rank [A;B] = rank B.
-- The certificate for the right side is computable (two eliminations); by `RankSubspace.rank-equality⇔factors`
-- it is equivalent to every row of A being a combination of rows of B (the simulator computes AX from BX).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module ZK.PerfectHiding {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as N using (_*_; _^_; >-nonZero; z<s)
open import Data.Nat.Properties using (*-identityʳ; *-cancelˡ-≡; m^n≢0; ≤-antisym; ≤-reflexive)
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Fibres; power-cancel)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K)
open import LinearAlgebra.ConditionalInformation isField inverse nontrivial using (observation-count)

private
  q-positive : ∀ {k} → Fin k → N.NonZero k
  q-positive zero = _
  q-positive (suc _) = _

perfect-hiding : ∀ {a b n} (A : Matrix a n) (B : Matrix b n) →
  Fibres.image (A ∙ K B) ≡ 1 ⇔ Solve.rank (stackM A B) ≡ Solve.rank B
perfect-hiding A B = mk⇔ to from
  where
  count = observation-count A B
  instance
    nzq : N.NonZero q
    nzq = q-positive 𝟘
  to : Fibres.image (A ∙ K B) ≡ 1 → Solve.rank (stackM A B) ≡ Solve.rank B
  to h = ≤-antisym (power-cancel _ _ (≤-reflexive (sym e))) (power-cancel _ _ (≤-reflexive e))
    where
    e : q ^ Solve.rank B ≡ q ^ Solve.rank (stackM A B)
    e = trans (sym (*-identityʳ _)) (trans (cong (q ^ Solve.rank B *_) (sym h)) count)
  from : Solve.rank (stackM A B) ≡ Solve.rank B → Fibres.image (A ∙ K B) ≡ 1
  from h = *-cancelˡ-≡ (Fibres.image (A ∙ K B)) 1 (q ^ Solve.rank B) {{m^n≢0 q (Solve.rank B)}}
    (trans count (trans (cong (q ^_) h) (sym (*-identityʳ _))))
