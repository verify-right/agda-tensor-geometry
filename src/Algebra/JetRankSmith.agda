{-# OPTIONS --safe --without-K #-}
-- The determinantal rank of the jet matrix of a Smith form: rank T_L(A) = Σ_i (L ∸ σ_i).
--
-- For a Smith form s of B over K[t] (K a field) and L ≥ 0, T_L(B) is equivalent over K to a partial permutation matrix
-- with `jetDim s L` ones (`jet-partial-permutation`). Hence
--   * `jet-rank`:   RankIs (T L B) (jetDim s L);
--   * `jet-rank-result`: for every matrix M with Smith form D, RankIs (T L M) (jetDim D L).
-- Proof by induction on s. A pivot step splits T_L(corner d D) = dsum (Tp L d) (T_L D) on the index types
-- Fin ((1 + m)·L) = Fin (L + m·L) (`corner-split`); Tp L d ~ Tp L (t^σ) for σ = v(d) (`Algebra.JetBlock`), and Tp L (t^σ)
-- is a partial permutation matrix with L ∸ σ ones (`Algebra.JetShift`); `Matrix.DirectSum.dsum-equivalent` and
-- `Matrix.PartialPermutationSum.pp-dsum` finish the step.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §3 (rank is invariant under equivalence).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.JetRankSmith {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Polynomial.Base isField as PB
open PB using (polyRing; Ring)
import Polynomial.ListRing Ring as LR
open import Polynomial.ListTruncated Ring using (lift)
open import Polynomial.SeriesMatrix Ring using (tm)
open import Matrix.SeriesExpansion Ring using (expand; expand-combine; tm-cong; tm-zero)
import Algebra.JetToeplitz isField as J
import Algebra.JetRank isField as JR
open import Algebra.JetBlock isField _≟_ inverse 1≢0 using (Tp; Tp-pivot-equivalent)
open import Algebra.JetShift isField _≟_ inverse 1≢0 using (Tp-shift-pp)
open import Algebra.JetImage isField _≟_ inverse 1≢0 using (jetDim)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 using (T)
open import Algebra.UniformizerValuation polyRing using (valuation; πpow)
import Algebra.SmithShape polyRing as S
open S using (Smith; Result)
open import Matrix.Corner polyRing using (corner)
import Matrix.Base (CommutativeRing.semiring polyRing) as MP
import Matrix.Base (CommutativeRing.semiring Ring) as MK
import Matrix.Equivalence Ring as EK
import Matrix.Equivalence polyRing as EP
open import Matrix.DirectSum Ring using (dsum; dsum-equivalent)
open import Matrix.PartialPermutation Ring using (PP; pp-zero; pp-nonzero; pp-vanishing)
open import Matrix.PartialPermutationSum Ring using (pp-dsum; dsum-ll; dsum-lr; dsum-rl; dsum-rr)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base using (Fin; combine; remQuot; toℕ)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (combine-remQuot; toℕ<n)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂; Σ)
open import Relation.Binary.PropositionalEquality as P using (refl)

private
  variable m n : ℕ

-- The jet matrix of a corner matrix is the direct sum of the jet matrices of its blocks.
corner-split : ∀ L d (D : MP.Matrix m n) → J.T L (corner d D) MK.≋ dsum (Tp L d) (J.T L D)
corner-split {m} {n} L d D p q =
  P.subst₂ (λ x y → J.T L (corner d D) x y ≡ dsum (Tp L d) (J.T L D) x y) (combine-remQuot {suc m} L p) (combine-remQuot {suc n} L q)
    (core (proj₁ (remQuot {suc m} L p)) (proj₂ (remQuot {suc m} L p)) (proj₁ (remQuot {suc n} L q)) (proj₂ (remQuot {suc n} L q)))
  where
  core : ∀ i a j b → J.T L (corner d D) (combine i a) (combine j b) ≡ dsum (Tp L d) (J.T L D) (combine i a) (combine j b)
  core Fin.zero a Fin.zero b = P.trans (expand-combine L (corner d D) Fin.zero a Fin.zero b) (P.sym (dsum-ll (Tp L d) (J.T L D) a b))
  core Fin.zero a (Fin.suc j) b = P.trans (expand-combine L (corner d D) Fin.zero a (Fin.suc j) b)
    (P.trans (tm-zero L (toℕ a) (toℕ b)) (P.sym (dsum-lr (Tp L d) (J.T L D) a (combine j b))))
  core (Fin.suc i) a Fin.zero b = P.trans (expand-combine L (corner d D) (Fin.suc i) a Fin.zero b)
    (P.trans (tm-zero L (toℕ a) (toℕ b)) (P.sym (dsum-rl (Tp L d) (J.T L D) (combine i a) b)))
  core (Fin.suc i) a (Fin.suc j) b = P.trans (expand-combine L (corner d D) (Fin.suc i) a (Fin.suc j) b)
    (P.trans (P.sym (expand-combine L D i a j b)) (P.sym (dsum-rr (Tp L d) (J.T L D) (combine i a) (combine j b))))

-- The jet matrix of a zero matrix is zero.
zero-entry : ∀ L {A : MP.Matrix m n} → A MP.≋ MP.O → ∀ x y → J.T L A x y ≡ 𝟘
zero-entry {m} {n} L {A} h x y =
  P.trans (tm-cong L (A i j) [] (toℕ a) (toℕ b) (toℕ<n a) (lift (J.≈⇒≈ (h i j)))) (tm-zero L (toℕ a) (toℕ b))
  where
  open import Data.List.Base using ([])
  i = proj₁ (remQuot {m} L x)
  a = proj₂ (remQuot {m} L x)
  j = proj₁ (remQuot {n} L y)
  b = proj₂ (remQuot {n} L y)

-- The jet matrix of a Smith form is equivalent to a partial permutation matrix with jetDim ones.
jet-partial-permutation : ∀ L {B : MP.Matrix m n} (s : Smith B) →
  Σ (MK.Matrix (m ℕ.* L) (n ℕ.* L)) λ N → EK.Equivalent (J.T L B) N × PP N (jetDim s L)
jet-partial-permutation L (S.no-rows A) = J.T L A , EK.refl-equivalent , pp-zero _ (λ ())
jet-partial-permutation L (S.no-cols A) = J.T L A , EK.refl-equivalent , pp-zero _ (λ x ())
jet-partial-permutation L (S.zeros A h) = J.T L A , EK.refl-equivalent , pp-zero _ (zero-entry L h)
jet-partial-permutation L (S.pivot d D nz eq _ s) with jet-partial-permutation L s
... | N , e , pp = dsum (Tp L (πpow T (valuation T d nz))) N , chain , pp-dsum (Tp-shift-pp L (valuation T d nz)) pp
  where
  chain = EK.eq-trans (EK.equivalent-≋ EK.refl-equivalent
            (MK.≋-trans (J.T-cong L (J.lift-matrix L eq)) (corner-split L d D)))
          (dsum-equivalent (Tp-pivot-equivalent L d nz) e)

private
  pp-rank : ∀ {m n r} {N : MK.Matrix m n} → PP N r → JR.RankIs N r
  pp-rank pp = (λ h → pp-nonzero (λ e → 1≢0 e) pp (h (PP.ι pp) (PP.κ pp))) , pp-vanishing pp

jet-rank : ∀ L {B : MP.Matrix m n} (s : Smith B) → JR.RankIs (J.T L B) (jetDim s L)
jet-rank L s with jet-partial-permutation L s
... | N , e , pp = JR.rank-equivalent (EK.eq-sym e) (pp-rank pp)

-- For every matrix M with Smith form D: rank T_L(M) = Σ_i (L ∸ σ_i).
jet-rank-result : ∀ L {M : MP.Matrix m n} (r : Result M) → JR.RankIs (J.T L M) (jetDim (Result.normal r) L)
jet-rank-result L r = JR.rank-equivalent (EK.eq-sym (J.T-equivalent L (Result.equivalent r))) (jet-rank L (Result.normal r))
