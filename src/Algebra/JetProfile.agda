{-# OPTIONS --safe --without-K #-}
-- Sums of a function of the t-orders of a polynomial matrix, and the jet rank formula in valuation-list form.
--
-- For a Smith form r of a matrix M over K[t] with orders σ₀, …, σ_{R−1} and f : ℕ → ℕ put
--     ordSum f r = Σ_{j<R} f (σ_j).
-- Then (K a field, L ≥ 0, jetDim as in `Algebra.JetImage`):
--   * `jetDim-ordSum`:  jetDim r L = ordSum (L ∸_) r = Σ_j (L ∸ σ_j); with `Algebra.JetRankSmith.jet-rank-result` the
--     determinantal rank over K of the jet matrix T_L(M) is Σ_j max (L − σ_j, 0);
--   * `jet-step`:       jetDim r (L+1) = jetDim r L + ordSum (below L) r, where below L σ = 1 if σ ≤ L and 0 otherwise,
--     so the first difference counts the orders σ_j < L+1;
--   * `direct-sum-ordSum`: ordSum f (A ⊕ B) = ordSum f A + ordSum f B (the order list of A ⊕ B is the concatenation, up
--     to order, `Algebra.SpecializationProfile.DirectSum`);
--   * `kron-ordSum`:   ordSum f (A ⊗ B) = Σ_{i<R_A} Σ_{j<R_B} f (σᴬ_i + σᴮ_j);
--   * `jet-direct-sum`, `jet-kron`: the two laws for jetDim, and `jet-rank-direct-sum`: the jet matrix T_L(A ⊕ B) has
--     determinantal rank jetDim A L + jetDim B L.
-- A sum over a family depends only on the multiset of values, by the sorting bijection of `Fin.SelectionSort`
-- (the argument of `Algebra.GeneratingSum.gen-sorted`, with the observable f in place of x^σ).
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III §7 (elementary divisors of direct sums and tensor products).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.JetProfile {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 hiding (RankIs)
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse 1≢0 using (Profile)
open import Algebra.SpecializationProfile.DirectSum isField _≟_ inverse 1≢0 using (direct-sum-profile; merged)
open import Algebra.SpecializationProfile.Kronecker isField _≟_ inverse 1≢0 using (kron-profile; pair-sums)
open import Algebra.JetImage isField _≟_ inverse 1≢0 using (jetDim)
open import Algebra.JetRankSmith isField _≟_ inverse 1≢0 using (jet-rank-result)
open import Algebra.JetRank isField using (RankIs)
import Algebra.JetToeplitz isField as J
open import Algebra.MonomialDirectSum polyRing T using (pair-↑ˡ; pair-↑ʳ)
open import Fin.SelectionSort using (Sorting; e; pos; rank; w-rank; rank-pos; pos-rank)
import Algebra.SmithShape polyRing as SS
open SS using (Smith; Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Matrix.DirectSum polyRing using (dsum)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using () renaming (_⊗_ to _⊗ₘ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_)
open import Data.Fin.Base as Fin using (Fin; toℕ; combine)
import Data.Fin.Properties as FP
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Nullary using (yes; no)
open import Function.Bundles using (mk↔ₛ′)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl; cong; trans; sym)

private
  NS = ℕP.+-*-commutativeSemiring
  open import Algebra.GeneratingSum NS using (sumUpTo; sumUpTo-cong; sum-upTo)
  open import Matrix.Kronecker NS using (sum; sum-cong-≋; sum-↑; sum-combine)
  import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid as CMSum

-- Σ_{j<R} f (σ_j).
ordSum : (ℕ → ℕ) → ∀ {m n} {M : Matrix m n} → Result M → ℕ
ordSum f r = sumUpTo (R r) (λ j → f (ord r j))

------------------------------------------------------------------------
-- Sums over the sorted order

sorted-sum : ∀ (f : ℕ → ℕ) {Rk} (w : Fin Rk → ℕ) (T : Sorting w) →
  sum {Rk} (λ a → f (w a)) ≡ sumUpTo Rk (λ j → f (e T j))
sorted-sum f {Rk} w T = trans
  (sum-cong-≋ {Rk} (λ a → cong f (w-rank T a)))
  (trans (sym (CMSum.sum-permute {Rk} {Rk} (λ j → f (e T (toℕ j))) π)) (sum-upTo Rk (λ j → f (e T j))))
  where π = mk↔ₛ′ (rank T) (pos T) (rank-pos T) (pos-rank T)

profile-ordSum : ∀ f {m n} {M : Matrix m n} {r : Result M} {Rk} {w : Fin Rk → ℕ} →
  Profile r Rk w → ordSum f r ≡ sum {Rk} (λ a → f (w a))
profile-ordSum f {r = r} {w = w} P =
  trans (cong (λ k → sumUpTo k (λ j → f (ord r j))) (Profile.rank-eq P))
    (trans (sumUpTo-cong _ (λ j lt → cong f (Profile.σ-eq P j lt))) (sym (sorted-sum f w (Profile.S P))))

------------------------------------------------------------------------
-- Direct sums and Kronecker products

module _ {m n p q} {M : Matrix m n} {N : Matrix p q} (rA : Result M) (rB : Result N) (r : Result (dsum M N)) (f : ℕ → ℕ) where
  private
    F = merged rA rB r
    left : sum {R rA} (λ i → f (F (Fin._↑ˡ_ i (R rB)))) ≡ ordSum f rA
    left = trans (sum-cong-≋ {R rA} (λ i → cong f (pair-↑ˡ {Rb = R rB} (λ a → ord rA (toℕ a)) (λ b → ord rB (toℕ b)) i)))
      (sum-upTo (R rA) (λ j → f (ord rA j)))
    right : sum {R rB} (λ j → f (F (Fin._↑ʳ_ (R rA) j))) ≡ ordSum f rB
    right = trans (sum-cong-≋ {R rB} (λ j → cong f (pair-↑ʳ {Ra = R rA} (λ a → ord rA (toℕ a)) (λ b → ord rB (toℕ b)) j)))
      (sum-upTo (R rB) (λ j → f (ord rB j)))

  direct-sum-ordSum : ordSum f r ≡ ordSum f rA + ordSum f rB
  direct-sum-ordSum = trans (profile-ordSum f (direct-sum-profile rA rB r))
    (trans (sum-↑ (R rA) {R rB} (λ i → f (F i))) (cong₂ᴺ left right))
    where cong₂ᴺ = P.cong₂ _+_

module _ {m n p q} {M : Matrix m n} {N : Matrix p q} (rA : Result M) (rB : Result N) (r : Result (M ⊗ₘ N)) (f : ℕ → ℕ) where
  private
    pair-sums-combine : ∀ i j → pair-sums rA rB r (combine i j) ≡ ord rA (toℕ i) + ord rB (toℕ j)
    pair-sums-combine i j = P.cong₂ (λ u v → ord rA (toℕ u) + ord rB (toℕ v))
      (cong proj₁ (FP.remQuot-combine {R rA} {R rB} i j)) (cong proj₂ (FP.remQuot-combine {R rA} {R rB} i j))

  kron-ordSum : ordSum f r ≡ sumUpTo (R rA) (λ i → sumUpTo (R rB) (λ j → f (ord rA i + ord rB j)))
  kron-ordSum = trans (profile-ordSum f (kron-profile rA rB r))
    (trans (sum-combine (R rA) {R rB} (λ x → f (pair-sums rA rB r x)))
      (trans (sum-cong-≋ {R rA} (λ i → sum-cong-≋ {R rB} (λ j → cong f (pair-sums-combine i j))))
        (trans (sum-cong-≋ {R rA} (λ i → sum-upTo (R rB) (λ j → f (ord rA (toℕ i) + ord rB j))))
          (sum-upTo (R rA) (λ i → sumUpTo (R rB) (λ j → f (ord rA i + ord rB j)))))))

------------------------------------------------------------------------
-- The jet rank formula

jetDim-sum : ∀ {m n} {B : Matrix m n} (s : Smith B) L → jetDim s L ≡ sumUpTo (rk s) (λ j → L ∸ σ s j)
jetDim-sum (SS.pivot d _ nz _ _ s) L = P.cong₂ _+_ refl (jetDim-sum s L)
jetDim-sum (SS.no-rows _) L = refl
jetDim-sum (SS.no-cols _) L = refl
jetDim-sum (SS.zeros _ _) L = refl

-- jetDim r L = Σ_j (L ∸ σ_j).
jetDim-ordSum : ∀ {m n} {M : Matrix m n} (r : Result M) L → jetDim (Result.normal r) L ≡ ordSum (L ∸_) r
jetDim-ordSum r L = jetDim-sum (Result.normal r) L

-- Laws for jetDim.
jet-direct-sum : ∀ {m n p q} {M : Matrix m n} {N : Matrix p q} (rA : Result M) (rB : Result N) (r : Result (dsum M N)) L →
  jetDim (Result.normal r) L ≡ jetDim (Result.normal rA) L + jetDim (Result.normal rB) L
jet-direct-sum rA rB r L = trans (jetDim-ordSum r L)
  (trans (direct-sum-ordSum rA rB r (L ∸_)) (P.cong₂ _+_ (sym (jetDim-ordSum rA L)) (sym (jetDim-ordSum rB L))))

jet-kron : ∀ {m n p q} {M : Matrix m n} {N : Matrix p q} (rA : Result M) (rB : Result N) (r : Result (M ⊗ₘ N)) L →
  jetDim (Result.normal r) L ≡ sumUpTo (R rA) (λ i → sumUpTo (R rB) (λ j → L ∸ (ord rA i + ord rB j)))
jet-kron rA rB r L = trans (jetDim-ordSum r L) (kron-ordSum rA rB r (L ∸_))

-- The jet matrix of a direct sum has the sum of the ranks.
jet-rank-direct-sum : ∀ {m n p q} {M : Matrix m n} {N : Matrix p q} (rA : Result M) (rB : Result N) (r : Result (dsum M N)) L →
  RankIs (J.T L (dsum M N)) (jetDim (Result.normal rA) L + jetDim (Result.normal rB) L)
jet-rank-direct-sum {M = M} {N = N} rA rB r L = P.subst (RankIs (J.T L (dsum M N))) (jet-direct-sum rA rB r L) (jet-rank-result L r)

-- First differences: rank_{L+1} − rank_L = #{j : σ_j ≤ L}.
below : ℕ → ℕ → ℕ
below L v = 1 ∸ (v ∸ L)

suc-∸ : ∀ L v → suc L ∸ v ≡ (L ∸ v) + below L v
suc-∸ L v with v ℕP.≤? L
... | yes le = trans (ℕP.+-∸-assoc 1 le)
  (trans (ℕP.+-comm 1 (L ∸ v)) (cong ((L ∸ v) +_) (sym (cong (1 ∸_) (ℕP.m≤n⇒m∸n≡0 le)))))
... | no ¬le = trans (ℕP.m≤n⇒m∸n≡0 gt)
  (sym (trans (P.cong₂ _+_ (ℕP.m≤n⇒m∸n≡0 (ℕP.<⇒≤ gt)) (ℕP.m≤n⇒m∸n≡0 (ℕP.m<n⇒0<n∸m gt))) refl))
  where gt : suc L ≤ v
        gt = ℕP.≰⇒> ¬le

sumUpTo-+ : ∀ k (f g : ℕ → ℕ) → sumUpTo k (λ j → f j + g j) ≡ sumUpTo k f + sumUpTo k g
sumUpTo-+ zero f g = refl
sumUpTo-+ (suc k) f g = trans (cong ((f 0 + g 0) +_) (sumUpTo-+ k (λ j → f (suc j)) (λ j → g (suc j))))
  (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl (f 0) (g 0)
    (sumUpTo k (λ j → f (suc j))) (sumUpTo k (λ j → g (suc j))))

jet-step : ∀ {m n} {M : Matrix m n} (r : Result M) L →
  jetDim (Result.normal r) (suc L) ≡ jetDim (Result.normal r) L + ordSum (below L) r
jet-step r L = trans (jetDim-ordSum r (suc L))
  (trans (sumUpTo-cong (R r) (λ j _ → suc-∸ L (ord r j)))
    (trans (sumUpTo-+ (R r) (λ j → L ∸ ord r j) (λ j → below L (ord r j)))
      (cong (_+ ordSum (below L) r) (sym (jetDim-ordSum r L)))))
