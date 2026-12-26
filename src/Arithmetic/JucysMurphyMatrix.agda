{-# OPTIONS --safe --without-K #-}
-- The Jucys–Murphy elements in the standard polytabloid basis: commuting integral triangular matrices with the
-- contents on the diagonal.
--
-- Shape a × k, d = k·a. b₀, …, b_{n−1} are the polytabloids of the standard tableaux t₀, …, t_{n−1} in increasing lex
-- order of their words ρ₀, …, ρ_{n−1} (`Arithmetic.SpechtStandardBasis.Basis`). For an entry μ let J_μ be the integer
-- matrix with
--     X_μ ▷ bᵢ = Σₛ J_μ(i, s) bₛ        (`jm-expansion`).
-- Theorem.
--   * `J-lower`:    J_μ(i, s) = 0 for s < i.
--   * `J-diagonal`: J_μ(i, i) = column − row of the box of tᵢ that holds μ (`content`).
--   * `J-commute`:  J_μ J_ν = J_ν J_μ.
-- Proof. By `Arithmetic.JucysMurphyLeading.jm-leading`, X_μ ▷ bᵢ and content · bᵢ agree at ρ₀, …, ρᵢ. The values at
-- ρ₀, …, ρᵢ determine the coordinates 0, …, i, because the pivot matrix bₛ(ρⱼ) is unitriangular (`triangular-solve`).
-- `J-commute` is X_μ X_ν = X_ν X_μ in ℤ[S_d] and uniqueness of coordinates.
--
-- `Arithmetic.JucysMurphyEigenvector` derives common eigenvectors of all X_μ with these eigenvalues.
-- `ts` is any list of standard tableaux in which each occurs once; `Arithmetic.StandardTableauList` provides one.
-- References: G. E. Murphy, J. Algebra 69 (1981) 287–297; A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605.
module Arithmetic.JucysMurphyMatrix where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Induction using (<-rec)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; _<_; _≤_)
open import Data.Fin.Properties using (<-cmp; toℕ<n)
open import Data.List.Base as List using (List)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Integer.Base as ZB using (ℤ; +_; _+_; _-_; _*_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Algebra.Properties.Semiring.Sum R.semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.FinSumSupport R.+-monoid using (sum-single)
open import Tensor.WordBasis using (Word; Perm)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.JucysMurphyGroupAlgebra using (jmE)
open import Arithmetic.JucysMurphyCentral using (jm-commute)
open import Arithmetic.PermGroupAlgebra using (Elt; _⊛_) renaming (Perm to Endo)
open import Arithmetic.PermWordAction using (_▷_; ▷-ext; ▷-add; ▷-scale; ▷-⊛; ▷-≃; jm-Dp)
open import Arithmetic.SpechtVector using (rect; box; box-surjective; v)
open import Arithmetic.SpechtStandard using (StdTab; _≈π_; tab)
open import Arithmetic.SpechtLeading using (_<ˡ_; <ˡ⇒rank<; module PivotMatrix)
import Arithmetic.SpechtStandardSort as Sort
open import Arithmetic.SpechtStandardBasis using (InSpan; module Basis)
open import Arithmetic.PolytabloidAction using (jm-span)
open import Arithmetic.PolytabloidExchange using (entry)
open import Arithmetic.JucysMurphyLeading using (jm-leading)

------------------------------------------------------------------------
-- The content of an entry

module _ {a k : ℕ} (t : Perm (size (rect a k))) (μ : Fin (size (rect a k))) where
  private
    place : Σ (Fin k) (λ c → Σ (Fin a) (λ r → box c r ≡ Perm.π⁻¹ t μ))
    place = box-surjective {a} k (Perm.π⁻¹ t μ)

  column-of : Fin k
  column-of = proj₁ place

  row-of : Fin a
  row-of = proj₁ (proj₂ place)

  entry-of : entry {a} {k} t column-of row-of ≡ μ
  entry-of = trans (cong (Perm.π t) (proj₂ (proj₂ place))) (Perm.ππ⁻¹ t μ)

  content : ℤ
  content = + toℕ column-of - + toℕ row-of

------------------------------------------------------------------------
-- The action on a finite combination

▷-combination : ∀ a d (y : Elt Endo) {n} (c : Fin n → ℤ) (T : Fin n → Word a d → ℤ) w →
  _▷_ a d y (λ u → sum (λ i → c i * T i u)) w ≡ sum (λ i → c i * _▷_ a d y (T i) w)
▷-combination a d y {zero} c T w = trans (▷-scale a d y (+ 0) (λ _ → + 0) w) (Z.*-zeroˡ (_▷_ a d y (λ _ → + 0) w))
▷-combination a d y {suc n} c T w =
  trans (▷-add a d y (λ u → c zero * T zero u) (λ u → sum (λ i → c (suc i) * T (suc i) u)) w)
    (cong₂ _+_ (▷-scale a d y (c zero) (T zero) w) (▷-combination a d y (λ i → c (suc i)) (λ i → T (suc i)) w))

------------------------------------------------------------------------
-- The matrices

module JMMatrix (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts)
  (complete : ∀ s → Any (s ≈π_) ts) where

  open Basis a k ts nodup complete using (family; b; ρ; combination; coordinates; coordinates-unique; expand; P)
    renaming (m to n)

  private
    d = size (rect a k)

    standard : Fin n → StdTab a k
    standard = List.lookup (Sort.sorted a k ts nodup)

    module Pivot = PivotMatrix a k n family (Sort.family-column-increasing a k ts nodup) (Sort.family-sorted a k ts nodup)

    not-after : ∀ {i j : Fin n} → j ≤ i → ¬ ρ i <ˡ ρ j
    not-after {i} {j} j≤i l = go (<-cmp j i)
      where
      go : Tri (j < i) (j ≡ i) (i < j) → _
      go (tri< j<i _ _) = NP.<-asym (<ˡ⇒rank< l) (<ˡ⇒rank< (Sort.family-sorted a k ts nodup j i j<i))
      go (tri≈ _ refl _) = NP.<-irrefl refl (<ˡ⇒rank< l)
      go (tri> _ _ i<j) = NP.<⇒≱ i<j j≤i

  -- If Σₛ cₛ bₛ = γ bᵢ at ρ₀, …, ρᵢ, then cⱼ = 0 for j < i and cᵢ = γ.
  module _ (c : Fin n → ℤ) (γ : ℤ) (i : Fin n) (h : ∀ j → j ≤ i → combination c (ρ j) ≡ γ * b i (ρ j)) where
    private
      -- With zero coordinates before j, the value at ρⱼ is cⱼ.
      value : ∀ j → (∀ s → s < j → c s ≡ + 0) → combination c (ρ j) ≡ c j
      value j before = trans (sum-single {n} (λ s → c s * b s (ρ j)) j (λ s ne → off s ne (<-cmp s j)))
        (trans (cong (c j *_) (Pivot.P-diag j)) (Z.*-identityʳ (c j)))
        where
        off : ∀ s → s ≢ j → Tri (s < j) (s ≡ j) (j < s) → c s * b s (ρ j) ≡ + 0
        off s ne (tri< s<j _ _) = trans (cong (_* b s (ρ j)) (before s s<j)) (Z.*-zeroˡ (b s (ρ j)))
        off s ne (tri≈ _ e _) with ne e
        ... | ()
        off s ne (tri> _ _ j<s) = trans (cong (c s *_) (Pivot.P-upper j s j<s)) (Z.*-zeroʳ (c s))

    triangular-solve : ∀ j → j < i → c j ≡ + 0
    triangular-solve j = <-rec (λ N → ∀ j → toℕ j ≡ N → j < i → c j ≡ + 0) step (toℕ j) j refl
      where
      step : ∀ N → (∀ {M} → M ℕ.< N → ∀ j → toℕ j ≡ M → j < i → c j ≡ + 0) → ∀ j → toℕ j ≡ N → j < i → c j ≡ + 0
      step N ih j refl j<i = trans (sym (value j (λ s s<j → ih s<j s refl (NP.<-trans s<j j<i))))
        (trans (h j (NP.<⇒≤ j<i)) (trans (cong (γ *_) (Pivot.P-upper j i j<i)) (Z.*-zeroʳ γ)))

    triangular-diagonal : c i ≡ γ
    triangular-diagonal = trans (sym (value i triangular-solve))
      (trans (h i NP.≤-refl) (trans (cong (γ *_) (Pivot.P-diag i)) (Z.*-identityʳ γ)))

  J : Fin d → Fin n → Fin n → ℤ
  J μ i = coordinates (_▷_ a d (jmE (toℕ μ)) (b i))

  jm-expansion : ∀ μ i w → _▷_ a d (jmE (toℕ μ)) (b i) w ≡ combination (J μ i) w
  jm-expansion μ i = expand (jm-span a k (toℕ<n μ) (family i))

  private
    leading : ∀ μ i j → j ≤ i → combination (J μ i) (ρ j) ≡ content {a} {k} (family i) μ * b i (ρ j)
    leading μ i j j≤i = trans (sym (jm-expansion μ i (ρ j)))
      (subst (λ e → _▷_ a d (jmE (toℕ e)) (b i) (ρ j) ≡ content {a} {k} (family i) μ * b i (ρ j))
        (entry-of {a} {k} (family i) μ)
        (jm-leading (standard i) (column-of {a} {k} (family i) μ) (row-of {a} {k} (family i) μ) (ρ j) (not-after j≤i)))

  J-lower : ∀ μ i s → s < i → J μ i s ≡ + 0
  J-lower μ i = triangular-solve (J μ i) (content {a} {k} (family i) μ) i (leading μ i)

  J-diagonal : ∀ μ i → J μ i i ≡ content {a} {k} (family i) μ
  J-diagonal μ i = triangular-diagonal (J μ i) (content {a} {k} (family i) μ) i (leading μ i)

  ----------------------------------------------------------------------
  -- Commutation

  -- X_ν maps the combination with coordinates c to the one with coordinates c J_ν.
  jm-combination : ∀ ν (c : Fin n → ℤ) w →
    _▷_ a d (jmE (toℕ ν)) (combination c) w ≡ combination (λ l → sum (λ s → c s * J ν s l)) w
  jm-combination ν c w = trans (▷-combination a d (jmE (toℕ ν)) c b w)
    (trans (sum-cong-≋ {n} (λ s → trans (cong (c s *_) (jm-expansion ν s w))
        (trans (*-distribˡ-sum (c s) (λ l → J ν s l * b l w))
          (sum-cong-≋ {n} (λ l → sym (Z.*-assoc (c s) (J ν s l) (b l w)))))))
      (trans (∑-comm (λ s l → c s * J ν s l * b l w))
        (sum-cong-≋ {n} (λ l → sym (*-distribʳ-sum (b l w) (λ s → c s * J ν s l))))))

  private
    product : Fin d → Fin d → Fin n → Fin n → ℤ
    product μ ν i l = sum (λ s → J μ i s * J ν s l)

    -- X_ν (X_μ bᵢ) has the coordinates (J_μ J_ν)(i, −).
    twice : ∀ μ ν i w → _▷_ a d (jmE (toℕ ν)) (_▷_ a d (jmE (toℕ μ)) (b i)) w ≡ combination (product μ ν i) w
    twice μ ν i w = trans (▷-ext a d (jmE (toℕ ν)) (jm-expansion μ i) w) (jm-combination ν (J μ i) w)

    swapped : ∀ μ ν T w → _▷_ a d (jmE (toℕ ν)) (_▷_ a d (jmE (toℕ μ)) T) w ≡ _▷_ a d (jmE (toℕ μ)) (_▷_ a d (jmE (toℕ ν)) T) w
    swapped μ ν T w = trans (sym (▷-⊛ a d {jmE (toℕ ν)} {jmE (toℕ μ)} (jm-Dp a d (toℕ<n ν)) (jm-Dp a d (toℕ<n μ)) T w))
      (trans (▷-≃ a d {jmE (toℕ ν) ⊛ jmE (toℕ μ)} {jmE (toℕ μ) ⊛ jmE (toℕ ν)} (jm-commute (toℕ μ) (toℕ ν)) T w)
        (▷-⊛ a d {jmE (toℕ μ)} {jmE (toℕ ν)} (jm-Dp a d (toℕ<n μ)) (jm-Dp a d (toℕ<n ν)) T w))

  J-commute : ∀ μ ν i l → sum (λ s → J μ i s * J ν s l) ≡ sum (λ s → J ν i s * J μ s l)
  J-commute μ ν i l = trans (coordinates-unique (product μ ν i) x (λ s → twice μ ν i (ρ s)) l)
    (sym (coordinates-unique (product ν μ i) x (λ s → trans (swapped μ ν (b i) (ρ s)) (twice ν μ i (ρ s))) l))
    where
    x : Word a d → ℤ
    x = _▷_ a d (jmE (toℕ ν)) (_▷_ a d (jmE (toℕ μ)) (b i))
