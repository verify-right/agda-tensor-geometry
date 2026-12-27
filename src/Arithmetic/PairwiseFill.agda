{-# OPTIONS --safe --without-K #-}
-- The two EPR extractions of Arithmetic.PairwiseCount, built from a three-leg tensor over a field.
--
-- Setting. T : d₁ · d₂ · d₃, slices Mᵢ(x,y) = T(x,y,i), columns col T i y ∈ K^{d₁}. Let Wᵢ be the list of all columns of
-- the slices j < i. Greedy pivot selection scans y = 0,…,d₂−1 and keeps y if col T i y is not a combination of Wᵢ and
-- the kept columns (decided by Arithmetic.RankSeparation.separate). The number of kept columns is
-- rᵢ = rank[M₀ … Mᵢ] − rank[M₀ … Mᵢ₋₁] (rank increment; recalled, checked on random tensors over F₅, not proved here).
--   * `wide-rank`: T ≳ E₁₂(rᵢ) for every i; no field size is needed.
--   * `tall-rank`: T ≳ E₁₃(#{i | rᵢ ≠ 0}) if K has d₃+1 distinct scalars.
--   * `fill`: for upper bounds q₁₂, q₁₃ on the sizes of EPR tensors that T restricts to, `PairwiseExtraction r q₁₂ q₁₃`,
--     hence Σ rᵢ ≤ q₁₃·q₁₂ (Arithmetic.PairwiseCount.pairwise-bound).
-- Functionals come from `separate`; the slices with rᵢ ≠ 0 are listed increasingly by `enumerate`. The proof of
-- Chen–Yuan, arXiv:2611.28474v2, Theorem 3.2 as reported, case k = 3, I = {1}.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.PairwiseFill {ℓ} (R : CommutativeRing 0ℓ ℓ)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; _≤_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; _<_; inject≤)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; []; _∷_; length; lookup; allFin; tabulate)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-allFin)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Function.Base using (id)
open import Relation.Nullary.Decidable using (¬?; Dec; yes; no; does)
open import Data.Bool.Base using (if_then_else_)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)
open import Matrix.Base semiring using (Matrix; _·_; sum; sum-cong-≋)
open import Tensor.Finite commutativeSemiring using (Tensor)
open import Tensor.Restriction commutativeSemiring using (Restricts)
open import Arithmetic.PairwiseWitness commutativeSemiring using (E₁₂; E₁₃; wide)
open import Arithmetic.PairwiseCount using (supp; PairwiseExtraction)
open import Arithmetic.RankSeparation R _≟_ inv
open import Arithmetic.PairwiseFromRank R _≟_ inv using (staircase; Sel; col; cols; Earlier; kills-earlier)
import Arithmetic.ColumnFlush R _≟_ inv as CF
open import Arithmetic.SingleColumnExtraction R _≟_ inv using (tall-extraction)

Scalars : ∀ d₂ n → Set _
Scalars d₂ n = Σ (Fin (ℕ.suc n) → Carrier) (CF.Distinct {V = Fin d₂ → Carrier} {S = Carrier} id ray)

private
  dot-entry : ∀ {d₁ d₂} (φ : Vec d₁) (N : Matrix d₁ d₂) y → sum {d₁} (λ x → φ x * N x y) ≈ dot φ (λ x → N x y)
  dot-entry {d₁} φ N y = sum-cong-≋ {d₁} (λ x → *-comm _ _)

  all-tab : ∀ {n d} {φ : Vec d} {g : Fin n → Vec d} → All (λ c → dot φ c ≈ 0#) (tabulate g) →
            ∀ i → dot φ (g i) ≈ 0#
  all-tab {ℕ.suc n} (p All.∷ ps) zero = p
  all-tab {ℕ.suc n} (p All.∷ ps) (suc i) = all-tab ps i

------------------------------------------------------------------------
-- Extractions from separating functionals

-- Wide: pivots ys of slice i, each separated from a context ctx k that contains the earlier pivots.
wide-ctx : ∀ {r d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (i : Fin d₃) (ys : Fin r → Fin d₂)
           (ctx : Fin r → List (Vec d₁)) →
           (∀ {k l} → l < k → col T i (ys l) ∈ ctx k) → (∀ k → Sep (ctx k) (col T i (ys k))) →
           Restricts T (E₁₂ r)
wide-ctx {r} {d₁} {d₂} T i ys ctx cover sep = wide T i (proj₁ st) (Sel ys) (proj₂ st)
  where
    N : Matrix d₁ d₂
    N x y = T (x , y , i , tt)

    Φ : Matrix r d₁
    Φ k = proj₁ (sep k)

    tri : ∀ {k l} → l < k → (Φ · N) k (ys l) ≈ 0#
    tri {k} {l} lk = trans (dot-entry (Φ k) N (ys l)) (All.lookup (proj₁ (proj₂ (sep k))) (cover lk))

    nz : ∀ k → ¬ ((Φ · N) k (ys k) ≈ 0#)
    nz k e = proj₂ (proj₂ (sep k)) (trans (sym (dot-entry (Φ k) N (ys k))) e)

    st = staircase N Φ ys tri nz

-- Tall: slices σ increasing, each with a column separated from all columns of the slices below σ k.
tall-ctx : ∀ {n d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (σ : Fin n → Fin d₃) →
           (∀ {k l} → l < k → σ l < σ k) →
           (∀ k → ∃ λ y → Sep (Earlier (cols T) (σ k)) (col T (σ k) y)) →
           Scalars d₂ n → Restricts T (E₁₃ n)
tall-ctx {n} {d₁} {d₂} T σ inc fresh scalars = tall-extraction T σ φ tri nz scalars
  where
    φ : Fin n → Fin d₁ → Carrier
    φ k = proj₁ (proj₂ (fresh k))

    tri : ∀ {k l} → l < k → ∀ y → sum {d₁} (λ x → φ k x * T (x , y , σ l , tt)) ≈ 0#
    tri {k} {l} lk y = trans (dot-entry (φ k) (λ x y′ → T (x , y′ , σ l , tt)) y)
      (all-tab {g = col T (σ l)} (kills-earlier (cols T) (φ k) (inc lk) (proj₁ (proj₂ (proj₂ (fresh k))))) y)

    nz : ∀ k → ∃ λ y → ¬ (sum {d₁} (λ x → φ k x * T (x , y , σ k , tt)) ≈ 0#)
    nz k = proj₁ (fresh k) , λ e → proj₂ (proj₂ (proj₂ (fresh k)))
             (trans (sym (dot-entry (φ k) (λ x y′ → T (x , y′ , σ k , tt)) _)) e)

------------------------------------------------------------------------
-- Greedy pivots of one slice

module _ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) (i : Fin d₃) where

  -- Each kept column is separated from the context W and the columns kept before it.
  data Piv : List (Vec d₁) → List (Fin d₂) → Set ℓ where
    nilP : ∀ {W} → Piv W []
    consP : ∀ {W y ys} → Sep W (col T i y) → Piv (col T i y ∷ W) ys → Piv W (y ∷ ys)

  greedy : ∀ W (ys : List (Fin d₂)) → Σ (List (Fin d₂)) (Piv W)
  greedy W [] = [] , nilP
  greedy W (y ∷ ys) with separate W (col T i y)
  ... | inj₁ _ = greedy W ys
  ... | inj₂ s with greedy (col T i y ∷ W) ys
  ...   | ks , p = y ∷ ks , consP s p

  -- Context seen by the k-th kept column.
  CtxAt : List (Vec d₁) → (ks : List (Fin d₂)) → Fin (length ks) → List (Vec d₁)
  CtxAt W (y ∷ ks) zero = W
  CtxAt W (y ∷ ks) (suc k) = CtxAt (col T i y ∷ W) ks k

  sep-at : ∀ {W ks} → Piv W ks → ∀ k → Sep (CtxAt W ks k) (col T i (lookup ks k))
  sep-at nilP ()
  sep-at (consP s p) zero = s
  sep-at (consP s p) (suc k) = sep-at p k

  ctx-mono : ∀ {W} ks {w} → w ∈ W → ∀ k → w ∈ CtxAt W ks k
  ctx-mono (y ∷ ks) m zero = m
  ctx-mono (y ∷ ks) m (suc k) = ctx-mono ks (there m) k

  cover : ∀ {W} ks {k l : Fin (length ks)} → l < k → col T i (lookup ks l) ∈ CtxAt W ks k
  cover (y ∷ ks) {zero} ()
  cover (y ∷ ks) {suc k} {zero} lt = ctx-mono ks (here ≡.refl) k
  cover (y ∷ ks) {suc k} {suc l} (s≤s lt) = cover ks lt

  wide-piv : ∀ {W ks} → Piv W ks → Restricts T (E₁₂ (length ks))
  wide-piv {W} {ks} p = wide-ctx T i (lookup ks) (CtxAt W ks) (cover ks) (sep-at p)

  -- A nonempty pivot list starts with a column separated from W.
  head-sep : ∀ {W ks} → Piv W ks → ¬ length ks ≡ 0 → ∃ λ y → Sep W (col T i y)
  head-sep nilP n = ⊥-elim (n ≡.refl)
  head-sep (consP {y = y} s p) n = y , s

------------------------------------------------------------------------
-- Rank increments

module _ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) where

  pivots : ∀ i → Σ (List (Fin d₂)) (Piv T i (Earlier (cols T) i))
  pivots i = greedy T i (Earlier (cols T) i) (allFin d₂)

  -- rᵢ = number of pivots of slice i beyond the columns of the slices below i.
  rk : Fin d₃ → ℕ
  rk i = length (proj₁ (pivots i))

  wide-rank : ∀ i → Restricts T (E₁₂ (rk i))
  wide-rank i = wide-piv T i (proj₂ (pivots i))

  active-sep : ∀ i → ¬ rk i ≡ 0 → ∃ λ y → Sep (Earlier (cols T) i) (col T i y)
  active-sep i = head-sep T i (proj₂ (pivots i))

------------------------------------------------------------------------
-- Listing the slices with rᵢ ≠ 0

record Enumeration {d} (r : Fin d → ℕ) : Set where
  field
    n : ℕ
    σ : Fin n → Fin d
    inc : ∀ {k l} → l < k → σ l < σ k
    active : ∀ k → ¬ r (σ k) ≡ 0
    count : n ≡ Σℕ (supp r)
    bounded : n ≤ d

private
  supp-pos : ∀ {n} (r : Fin n → ℕ) i → ¬ r i ≡ 0 → supp r i ≡ 1
  supp-pos r i = go (r i)
    where
      go : ∀ x → ¬ x ≡ 0 → (if does (¬? (x ℕP.≟ 0)) then 1 else 0) ≡ 1
      go ℕ.zero ne = ⊥-elim (ne ≡.refl)
      go (ℕ.suc x) ne = ≡.refl

  supp-zero : ∀ {n} (r : Fin n → ℕ) i → r i ≡ 0 → supp r i ≡ 0
  supp-zero r i = go (r i)
    where
      go : ∀ x → x ≡ 0 → (if does (¬? (x ℕP.≟ 0)) then 1 else 0) ≡ 0
      go .0 ≡.refl = ≡.refl

  extend : ∀ {d} (r : Fin (ℕ.suc d) → ℕ) → Dec (r zero ≡ 0) → Enumeration (λ k → r (suc k)) → Enumeration r
  extend {d} r (yes z) E = record
    { n = n ; σ = λ k → suc (σ k) ; inc = λ lt → s≤s (inc lt) ; active = active
    ; count = ≡.trans count (≡.sym (≡.cong (ℕ._+ Σℕ (supp (λ k → r (suc k)))) (supp-zero r zero z)))
    ; bounded = ℕP.≤-step bounded }
    where open Enumeration E
  extend {d} r (no nz) E = record
    { n = ℕ.suc n ; σ = σ′ ; inc = inc′ ; active = active′
    ; count = ≡.trans (≡.cong ℕ.suc count) (≡.sym (≡.cong (ℕ._+ Σℕ (supp (λ k → r (suc k)))) (supp-pos r zero nz)))
    ; bounded = s≤s bounded }
    where
      open Enumeration E
      σ′ : Fin (ℕ.suc n) → Fin (ℕ.suc d)
      σ′ zero = zero
      σ′ (suc k) = suc (σ k)
      inc′ : ∀ {k l} → l < k → σ′ l < σ′ k
      inc′ {zero} ()
      inc′ {suc k} {zero} lt = s≤s z≤n
      inc′ {suc k} {suc l} (s≤s lt) = s≤s (inc lt)
      active′ : ∀ k → ¬ r (σ′ k) ≡ 0
      active′ zero = nz
      active′ (suc k) = active k

enumerate : ∀ d (r : Fin d → ℕ) → Enumeration r
enumerate ℕ.zero r = record { n = 0 ; σ = λ () ; inc = λ { {()} _ } ; active = λ () ; count = ≡.refl ; bounded = z≤n }
enumerate (ℕ.suc d) r = extend r (r zero ℕP.≟ 0) (enumerate d (λ k → r (suc k)))

------------------------------------------------------------------------
-- Results

-- Fewer scalars: restrict a family on Fin (suc d₃) along an inclusion.
shrink : ∀ {d₂ n d} → n ≤ d → Scalars d₂ d → Scalars d₂ n
shrink p (f , dist) = (λ i → f (inject≤ i (s≤s p))) , λ i j e → FinP.inject≤-injective _ _ i j (dist _ _ e)

-- T ≳ E₁₃(#{i | rᵢ ≠ 0}) when K has d₃ + 1 distinct scalars.
tall-rank : ∀ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₂ d₃ →
            Restricts T (E₁₃ (Σℕ (supp (rk T))))
tall-rank {d₂ = d₂} {d₃ = d₃} T sc = ≡.subst (λ m → Restricts T (E₁₃ m)) count
  (tall-ctx T σ inc (λ k → active-sep T (σ k) (active k)) (shrink {d₂} bounded sc))
  where open Enumeration (enumerate d₃ (rk T))

-- Both extractions, relative to upper bounds on the EPR sizes of T.
fill : ∀ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) {q₁₂ q₁₃} →
       (∀ m → Restricts T (E₁₂ m) → m ≤ q₁₂) → (∀ m → Restricts T (E₁₃ m) → m ≤ q₁₃) →
       Scalars d₂ d₃ → PairwiseExtraction (rk T) q₁₂ q₁₃
fill T b₁₂ b₁₃ sc = record { wide = λ i → b₁₂ _ (wide-rank T i) ; tall = b₁₃ _ (tall-rank T sc) }
