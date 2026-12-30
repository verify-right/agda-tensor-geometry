{-# OPTIONS --safe --without-K #-}
-- A rectangular array of columns, each a linear combination of edges.
-- Every nonzero minor pays for all its finite places from the same
-- row and column shifts. Ground vertices need no assigned weight.
module Arithmetic.MixedMinorBudget where

open import Data.Nat.Base using (ℕ; _^_) renaming (_*_ to _*ₙ_; _≤_ to _≤ₙ_)
import Data.Nat.Properties as N
open import Data.Integer.Base using (ℤ; ∣_∣; +_; 0ℤ; _+_; _-_; _*_; _≤_)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (<-cmp)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Vec.Base using (tabulate)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; cong; sym; trans)
open import Matrix.Base Z.+-*-semiring using (Matrix; sum)
open import Matrix.Determinant Z.+-*-commutativeRing using (det) renaming (∏ to ∏ℤ)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (det-transpose)
open import Matrix.PartialPermutation Z.+-*-commutativeRing using (repeated-minor)
open import Matrix.IncidenceMinors using (Injection; δ)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.MinorProductBound using (sumN)
open import Arithmetic.IncidenceMixture using (volume)
open import Arithmetic.MixedEdgeDeterminant using (weighted-bound; mix)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.PrimeBudget using (Primes)
open import Arithmetic.PrimeLogLedger using (expense)
open import Arithmetic.MinorScaleBudget using (account; lower; upper; lower-bound; upper-bound)

private
  vol : ∀ {k m} (B : Matrix k m) →
    volume (tabulate B) ≡ ∏ (λ i → sumN (λ j → ∣ B i j ∣))
  vol {0} B = refl
  vol {Data.Nat.Base.suc k} B =
    cong (sumN (λ j → ∣ B fz j ∣) *ₙ_) (vol (λ i → B (fs i)))

module _ {n m v u : ℕ} (A : Matrix n m) (src dst : Fin m → Fin n → Fin v)
         (vertex : Fin u → Fin v) where

  private
    full : Matrix v n
    full z i = sum (λ j → A i j * (δ z (dst j i) - δ z (src j i)))

  lift : Matrix u n
  lift l i = full (vertex l) i

  module Scale (a : Fin m → ℤ) (w : Fin u → ℤ)
    (left : ∀ i j l → vertex l ≡ src j i → w l ≡ a j)
    (right : ∀ i j l → vertex l ≡ dst j i → w l ≡ a j) where

    cost : Fin n → ℕ
    cost i = sumN (λ j → ∣ A i j * a j ∣)

    module _ {k : ℕ} (I : Fin k → Fin u) (J : Fin k → Fin n) where
      private
        d = det (λ l i → lift (I l) (J i))
        V = λ l → vertex (I l)
        C = λ i → A (J i)
        S = λ j i → src j (J i)
        T = λ j i → dst j (J i)
        W = λ l → w (I l)

        distinct : d ≢ 0ℤ → Injection V
        distinct nz {i} {j} eq with <-cmp i j
        ... | tri< lt _ _ = ⊥-elim (nz (repeated-minor full V J i j lt eq))
        ... | tri≈ _ e _ = e
        ... | tri> _ _ gt = ⊥-elim (nz (repeated-minor full V J j i gt (sym eq)))

      weighted : d ≢ 0ℤ → ∣ d ∣ *ₙ ∣ ∏ℤ W ∣ ≤ₙ ∏ (λ i → cost (J i))
      weighted nz =
        N.≤-trans (N.≤-reflexive (cong (λ z → ∣ z ∣ *ₙ ∣ ∏ℤ W ∣) (det-transpose (mix C S T V))))
        (N.≤-trans (weighted-bound C S T V a W
          (λ i j l → left (J i) j (I l)) (λ i j l → right (J i) j (I l)) (distinct nz))
          (N.≤-reflexive (vol (λ i j → A (J i) j * a j))))

    module _ (L : ℕ) {qs} (ps : Primes qs) (us : Unique qs) (H : ℤ) where
      budget : (p : Fin u → ℕ) (q : Fin n → ℕ) →
        (∀ l → 2 ^ p l ≤ₙ ∣ w l ∣ ^ L) → (∀ i → cost i ^ L ≤ₙ 2 ^ q i) →
        ∀ {k} (I : Fin k → Fin u) (J : Fin k → Fin n) →
        let d = det (λ l i → lift (I l) (J i)) in d ≢ 0ℤ →
        + expense L qs d ≤ wsum (λ l → H - + p (I l)) + wsum (λ i → + q (J i) - H)
      budget p q lo hi I J nz = account L ps us H (det (λ l i → lift (I l) (J i))) nz
        (λ l → w (I l)) (λ i → cost (J i)) (λ l → p (I l)) (λ i → q (J i))
        (weighted I J nz) (λ l → lo (I l)) (λ i → hi (J i))

      automatic : (∀ l → w l ≢ 0ℤ) → ∀ {k} (I : Fin k → Fin u) (J : Fin k → Fin n) →
        let d = det (λ l i → lift (I l) (J i)) in d ≢ 0ℤ →
        + expense L qs d ≤ wsum (λ l → H - + lower L (w (I l)))
                          + wsum (λ i → + upper L (cost (J i)) - H)
      automatic ne = budget (λ l → lower L (w l)) (λ i → upper L (cost i))
        (λ l → lower-bound L (w l) (ne l)) (λ i → upper-bound L (cost i))
