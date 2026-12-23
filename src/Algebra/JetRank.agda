{-# OPTIONS --safe --without-K #-}
-- Determinantal rank of the jet matrix T_L(A) over K is invariant under equivalence over K[t].
--
-- `RankIs M r` (some r-minor is nonzero, every (r+1)-minor is zero) is the determinantal rank over the coefficient ring K.
--   * `vanishes-equivalent`: the vanishing of all k-minors is invariant under equivalence over K, because it says that 0
--     divides every k-minor (`Algebra.MinorMonotone.equivalent`);
--   * `rank-equivalent`: hence `RankIs` is invariant under equivalence over K;
--   * `jet-rank-equivalent`: A ~ B over K[t] gives T_L A ~ T_L B over K (`Algebra.JetToeplitz.T-equivalent`), so
--     RankIs (T_L A) r ⇒ RankIs (T_L B) r. With the Smith form B = D of A this reduces rank T_L(A) to rank T_L(D).
-- Remaining step toward rank T_L(A) = Σ_i (L ∸ σ i) (`Algebra.JetImage.jetDim`): rank T_L(diag d) for diagonal D;
-- see the notes in `Algebra.JetToeplitz`.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §3 (rank is an invariant of equivalence).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Algebra.JetRank {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing using (polyRing; Ring)
import Algebra.JetToeplitz isRing as J
import Algebra.MinorMonotone Ring as MM
import Matrix.Equivalence polyRing as EP
open import Algebra.SmithShape polyRing using (Result)
open import Matrix.Equivalence Ring using (Equivalent; eq-sym)
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix)
open import Matrix.Determinant Ring using (det)
open import Algebra.SmithDivisors Ring using (Divides)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; trans; cong)
open CommutativeRing Ring using (0#; zeroˡ; _*_)

-- All k-minors of M vanish.
Vanishes : ∀ {m n} → Matrix m n → ℕ → Set
Vanishes {m} {n} M k = ∀ (i : Fin k → Fin m) (j : Fin k → Fin n) → det (λ a b → M (i a) (j b)) ≡ 0#

-- Determinantal rank over K.
RankIs : ∀ {m n} → Matrix m n → ℕ → Set
RankIs M r = ¬ Vanishes M r × Vanishes M (suc r)

private
  to : ∀ {m n k} {M : Matrix m n} → Vanishes M k → Divides M k 0#
  to h i j = 0# , trans (h i j) (CommutativeRing.sym Ring (zeroˡ 0#))
  from : ∀ {m n k} {M : Matrix m n} → Divides M k 0# → Vanishes M k
  from h i j with h i j
  ... | y , e = trans e (zeroˡ y)

vanishes-equivalent : ∀ {m n k} {M N : Matrix m n} → Equivalent M N → Vanishes M k → Vanishes N k
vanishes-equivalent {M = M} {N} e h = from {M = N} (MM.equivalent e (to {M = M} h))

rank-equivalent : ∀ {m n r} {M N : Matrix m n} → Equivalent M N → RankIs M r → RankIs N r
rank-equivalent {M = M} {N} e (nz , z) = (λ h → nz (vanishes-equivalent {M = N} {N = M} (eq-sym e) h)) , vanishes-equivalent {M = M} {N = N} e z

-- The rank of the jet matrix is an invariant of equivalence over K[t].
jet-rank-equivalent : ∀ L {m n r} {M N : _} → EP.Equivalent M N → RankIs (J.T {m} {n} L M) r → RankIs (J.T L N) r
jet-rank-equivalent L {m} {n} {r} {M} {N} e = rank-equivalent {M = J.T L M} {J.T L N} (J.T-equivalent L e)

-- Reduction to the Smith form D of A (`Algebra.SmithShape.Result`): rank T_L(A) = rank T_L(D).
smith-jet-rank : ∀ L {m n r} {M : _} (s : Result {m} {n} M) → RankIs (J.T L M) r → RankIs (J.T L (Result.D s)) r
smith-jet-rank L s = jet-rank-equivalent L (Result.equivalent s)
