{-# OPTIONS --safe --without-K #-}
-- The polytabloids of the standard tableaux are an integral basis of the span of all polytabloids.
--
-- Shape a × k (a rows, k columns), d = k·a. L is the group of integral combinations of the polytabloids v_t, t any
-- tableau; `InSpan x` is a combination equal to the tensor x at every word.
-- Parameters: a list `ts` of standard tableaux, pairwise different (`nodup`), in which every standard tableau
-- occurs (`complete`; tableaux are compared by their entries, `_≈π_`). Sorting `ts` by the lex rank of ρ_t gives the
-- family b₀, …, b_{m−1} (`b`), m = length ts (`m≡length`).
--
-- Theorem.
--   * Spanning (`spans`): every x ∈ L is Σᵢ cᵢ bᵢ with integers cᵢ. Each v_t is straightened
--     (`Arithmetic.SpechtStraightening.straighten-polytabloid`) and equal standard tableaux are collected.
--   * Independence (`independent`): over every commutative ring R, Σᵢ cᵢ bᵢ(ρⱼ) = 0 for all j implies c = 0.
--     This is `Arithmetic.SpechtLeading.S-Ind`.
--   * Reconstruction (`coordinates-unique`): if x = Σᵢ cᵢ bᵢ at the pivot words ρ₀, …, ρ_{m−1}, then
--     cᵢ = Σₛ Linv(i, s) x(ρₛ) = `coordinates x i`, where Linv is the integral inverse of the unit-triangular pivot matrix.
--   * Membership (`expand`, `combination-in-span`): x ∈ L if and only if x = Σᵢ (coordinates x i) bᵢ.
-- For every tensor x, in L or not, the combination with the coefficients `coordinates x` agrees with x at the pivot
-- words (`pivot-agreement`).
--
-- `Arithmetic.StandardTableauList` provides a list `ts` with these properties. The equality of m with the number of growth paths enumerated in
-- `Arithmetic.SYTEnumeration` is not proved here.
-- References: G. D. James, LNM 682, Theorem 8.4 and Corollary 8.5; W. Fulton, Young Tableaux, §7.4.
-- Setting: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.SpechtStandardBasis where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base as List using (List; []; _∷_; length)
open import Data.List.Relation.Unary.Any as Any using (Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Unary.All using (universal)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (Any-resp-↭; ↭-length)
open import Data.Vec.Properties using (tabulate-cong)
open import Data.Vec.Base using (lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Base R.semiring using (I; delta-left)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Matrix.GramProjector Z.+-*-commutativeRing using (Cancel; left-adjugate)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+; ∑-comm; sum-replicate-zero)
open import Algebra.Properties.Semiring.Sum R.semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Tensor.WordBasis using (Word; Perm)
open import Tensor.SpechtColumns using (size; column-vector)
open import Arithmetic.BeltRelation Z.+-*-commutativeRing using (lc; lc-cong; bind; lc-bind)
open import Arithmetic.SpechtVector
open import Arithmetic.SpechtStandard
open import Arithmetic.SpechtLeading using (rank; module Independence; module PivotMatrix)
open import Arithmetic.SpechtStraightening using (straightenTab; straighten-polytabloid)
import Arithmetic.SpechtStandardSort as Sort

------------------------------------------------------------------------
-- The span of all polytabloids

-- v_t depends only on the entries of t.
v-cong : ∀ {a k} (s t : StdTab a k) → s ≈π t → ∀ w → v a k (tab s) w ≡ v a k (tab t) w
v-cong {a} {k} s t e w = cong (column-vector a (rect a k)) (tabulate-cong (λ b → cong (lookup w) (e b)))

-- Integral combinations of polytabloids.
InSpan : ∀ a k → (Word a (size (rect a k)) → ℤ) → Set
InSpan a k x = Σ (List (ℤ × Perm (size (rect a k)))) (λ l → ∀ w → x w ≡ lc l (λ t → v a k t w))

-- A combination listed by Fin m is a finite sum.
lc-tabulate : ∀ {A : Set} {m} (c : Fin m → ℤ) (g : Fin m → A) (f : A → ℤ) →
  lc (List.tabulate (λ i → c i , g i)) f ≡ sum (λ i → c i ZB.* f (g i))
lc-tabulate {m = ℕ.zero} c g f = refl
lc-tabulate {m = ℕ.suc m} c g f = cong (λ r → c zero ZB.* f (g zero) ZB.+ r) (lc-tabulate (λ i → c (suc i)) (λ i → g (suc i)) f)

------------------------------------------------------------------------
-- The basis

module Basis (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts)
  (complete : ∀ s → Any (s ≈π_) ts) where

  private
    d = size (rect a k)

    module ByRank = Sort.ByKey {StdTab a k} (λ t → rank (rho a k (tab t)))

  -- The list sorted by the lex rank of ρ, and the family of its tableaux.
  sorted : List (StdTab a k)
  sorted = Sort.sorted a k ts nodup

  m : ℕ
  m = Sort.m a k ts nodup

  family : Fin m → Perm d
  family = Sort.family a k ts nodup

  private
    column-increasing : ∀ i → ColumnIncreasing a k (family i)
    column-increasing = Sort.family-column-increasing a k ts nodup

  open PivotMatrix a k m family column-increasing (Sort.family-sorted a k ts nodup) public using (P; Linv; left-inverse)
  private
    open module Pivots = PivotMatrix a k m family column-increasing (Sort.family-sorted a k ts nodup) using (X; det-X; I-sym; reconstruct)

  m≡length : m ≡ length ts
  m≡length = ↭-length (ByRank.sort-↭ ts)

  -- The basis tensors and the pivot words.
  b : Fin m → Word a d → ℤ
  b i = v a k (family i)

  ρ : Fin m → Word a d
  ρ i = rho a k (family i)

  combination : (Fin m → ℤ) → Word a d → ℤ
  combination c w = sum (λ i → c i ZB.* b i w)

  ----------------------------------------------------------------------
  -- Spanning

  -- The position of a standard tableau in the sorted list.
  position : ∀ s → Σ (Fin m) (λ i → s ≈π List.lookup sorted i)
  position s = Any.index q , AnyP.lookup-index q
    where
    import Data.List.Relation.Unary.Any.Properties as AnyP
    q : Any (s ≈π_) sorted
    q = Any-resp-↭ (↭-sym (ByRank.sort-↭ ts)) (complete s)

  -- The total coefficient of bᵢ in a list of standard tableaux with coefficients.
  collect : List (ℤ × StdTab a k) → Fin m → ℤ
  collect [] i = + 0
  collect ((c , s) ∷ l) i = c ZB.* I (proj₁ (position s)) i ZB.+ collect l i

  collect-value : ∀ l w → lc l (λ s → v a k (tab s) w) ≡ combination (collect l) w
  collect-value [] w = sym (trans (sum-cong-≋ {m} (λ i → Z.*-zeroˡ (b i w))) (sum-replicate-zero m))
  collect-value ((c , s) ∷ l) w = sym
    (trans (sum-cong-≋ {m} (λ i → trans (Z.*-distribʳ-+ (b i w) (c ZB.* I p i) (collect l i)) (cong (ZB._+ collect l i ZB.* b i w) (Z.*-assoc c (I p i) (b i w)))))
    (trans (∑-distrib-+ (λ i → c ZB.* (I p i ZB.* b i w)) (λ i → collect l i ZB.* b i w))
    (cong₂ ZB._+_
      (trans (sym (*-distribˡ-sum c (λ i → I p i ZB.* b i w)))
        (cong (c ZB.*_) (trans (delta-left p (λ i → b i w)) (sym (v-cong s (List.lookup sorted p) (proj₂ (position s)) w)))))
      (sym (collect-value l w)))))
    where
    p = proj₁ (position s)

  -- Every integral combination of polytabloids is an integral combination of the bᵢ.
  spans : ∀ {x} → InSpan a k x → Σ (Fin m → ℤ) (λ c → ∀ w → x w ≡ combination c w)
  spans (l , e) = collect (bind l (straightenTab a k)) , λ w →
    trans (e w)
    (trans (lc-cong (universal (λ t → straighten-polytabloid a k (proj₂ t) w) l))
    (trans (sym (lc-bind l (straightenTab a k) (λ s → v a k (tab s) w)))
      (collect-value (bind l (straightenTab a k)) w)))

  combination-in-span : ∀ c → InSpan a k (combination c)
  combination-in-span c = List.tabulate (λ i → c i , family i) , λ w → sym (lc-tabulate c family (λ t → v a k t w))

  ----------------------------------------------------------------------
  -- Independence

  module _ {r ℓ} (S : CommutativeRing r ℓ) where
    open CommutativeRing S using (Carrier; _≈_; 0#; 1#; _*_; +-commutativeMonoid)
    open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using () renaming (sum to sumₛ)

    independent : (ι : ℤ → Carrier) → ι (+ 0) ≈ 0# → ι (+ 1) ≈ 1# → (c : Fin m → Carrier) →
      (∀ j → sumₛ (λ i → c i * ι (b i (ρ j))) ≈ 0#) → ∀ i → c i ≈ 0#
    independent ι ι0 ι1 = Independence.S-Ind S ι ι0 ι1 a k m family column-increasing (Sort.family-ρ-injective a k ts nodup)

  ----------------------------------------------------------------------
  -- Coordinates

  -- cᵢ = Σₛ Linv(i, s) x(ρₛ).
  coordinates : (Word a d → ℤ) → Fin m → ℤ
  coordinates x i = sum (λ s → Linv i s ZB.* x (ρ s))

  coordinates-unique : ∀ c x → (∀ s → x (ρ s) ≡ combination c (ρ s)) → ∀ i → c i ≡ coordinates x i
  coordinates-unique = reconstruct

  combination-cong : ∀ {c c′} → (∀ i → c i ≡ c′ i) → ∀ w → combination c w ≡ combination c′ w
  combination-cong e w = sum-cong-≋ {m} (λ i → cong (ZB._* b i w) (e i))

  -- A member of the span is the combination of the bᵢ with its own coordinates.
  expand : ∀ {x} → InSpan a k x → ∀ w → x w ≡ combination (coordinates x) w
  expand {x} h w = trans (proj₂ (spans h) w)
    (combination-cong (coordinates-unique (proj₁ (spans h)) x (λ s → proj₂ (spans h) (ρ s))) w)

  -- Linv is also a right inverse of P.
  right-inverse : ∀ s t → sum (λ i → P s i ZB.* Linv i t) ≡ I s t
  right-inverse s t = trans (sum-cong-≋ {m} (λ i → Z.*-comm (P s i) (Linv i t)))
    (trans (left-adjugate X cancel t s) (trans (cong (ZB._* I t s) det-X) (trans (Z.*-identityˡ (I t s)) (I-sym t s))))
    where
    cancel : Cancel (det X)
    cancel {x} {y} e = trans (sym (one x)) (trans e (one y))
      where
      one : ∀ z → det X ZB.* z ≡ z
      one z = trans (cong (ZB._* z) det-X) (Z.*-identityˡ z)

  -- The combination with the coordinates of x agrees with x at the pivot words.
  pivot-agreement : ∀ x s → combination (coordinates x) (ρ s) ≡ x (ρ s)
  pivot-agreement x s =
    trans (sum-cong-≋ {m} (λ i → trans (*-distribʳ-sum (P s i) (λ t → Linv i t ZB.* x (ρ t)))
      (sum-cong-≋ {m} (λ t → rearrange (Linv i t) (x (ρ t)) (P s i)))))
    (trans (∑-comm (λ i t → (P s i ZB.* Linv i t) ZB.* x (ρ t)))
    (trans (sum-cong-≋ {m} (λ t → trans (sym (*-distribʳ-sum (x (ρ t)) (λ i → P s i ZB.* Linv i t))) (cong (ZB._* x (ρ t)) (right-inverse s t))))
      (delta-left s (λ t → x (ρ t)))))
    where
    rearrange : ∀ l y p → l ZB.* y ZB.* p ≡ (p ZB.* l) ZB.* y
    rearrange l y p = trans (Z.*-comm (l ZB.* y) p) (sym (Z.*-assoc p l y))
