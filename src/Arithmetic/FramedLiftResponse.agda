{-# OPTIONS --safe --without-K #-}
-- The product-loss response for the framed two-line lift, with its determinant budget discharged.
--
-- Setting (`Arithmetic.FramedLiftWeighted.Frames`). W = frameLift V G E, blocks V(j,i)·G_j E_i, with column frames E_i
-- made of two of the lines A, B, C and row frames G_j two-sided inverse to a pair of lines E′_j.
-- Inputs of the response: column scores x of W, one nonzero minor of V on rows i and columns j, row exponents
-- u : Fin r → ℕ and column budgets c₀ : Fin m → ℕ with, for every column i of V,
--     (Σ_j |V(j,i)| · 2^{u_j})^L ≤ 2^{c₀ i}                                             (`Columns`).
--
-- `budget` (the hypothesis `Budget` of `Arithmetic.MatrixProductLoss.Response`): for every nonzero square minor d
-- of W on rows ρ and columns σ, with h = −L·u on row group j and c = c₀ on column group i,
--     expense_L(d) ≤ Σₜ h(ρ t) + Σₛ c(σ s).
-- Proof: 2^{expense} ≤ |d|^L (`PrimeLogLedger.product-bound`); |d|·2^{Σₜ u} ≤ ∏ₛ Σⱼ |V(j, col s)| 2^{u_j}
-- (`FramedLiftWeighted.weighted-bound`); raise to the L-th power and use `Columns`; compare exponents of 2.
-- The nonzero minor of W on the full blocks i ⊠ id, j ⊠ id comes from `FrameBlockMinor.minor-zero-⇒`.
-- `response` is then `MatrixProductLoss.Response.Sample.estimate`, with no hypothesis left beyond the ones listed.
module Arithmetic.FramedLiftResponse where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base using (List)
open import Data.Product.Base using (_,_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Integer.Base as Z using (ℤ; ∣_∣; +_; -_; 0ℤ)
import Data.Integer.Properties as IP
open import Data.Vec.Base using (tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix; _·_; _≋_; I)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; ∏)
open import Matrix.KroneckerMinor IP.+-*-commutativeRing using (_⊠_)
open import Arithmetic.TwoLineKronMinor using (idF)
open import Arithmetic.IncidenceMixture using (volume)
open import Arithmetic.MinorProductBound using (sumN)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.PrimeBudget using (Primes)
open import Arithmetic.PrimeLogLedger using (expense; product-bound; reflect; weight; ord)
open import Arithmetic.PrimeProfileLoss using (loss; credit)
open import Arithmetic.AllocationLineInstance using (Λ₀)
open import Arithmetic.FrameBlockMinor using (blk; minor-zero-⇒)
import Arithmetic.FramedLiftWeighted as FLW
import Arithmetic.MatrixProductLoss as MPL

------------------------------------------------------------------------
-- Finite sums and products over Fin k.

Σ : ∀ {k} → (Fin k → ℕ) → ℕ
Σ {zero} f = 0
Σ {suc k} f = f F.zero ℕ.+ Σ (λ i → f (F.suc i))

private
  ∏-pow : ∀ {k} (e : Fin k → ℕ) → ∏ (λ t → + (2 ^ e t)) ≡ + (2 ^ Σ e)
  ∏-pow {zero} e = refl
  ∏-pow {suc k} e = trans (cong (λ z → + (2 ^ e F.zero) Z.* z) (∏-pow (λ i → e (F.suc i))))
    (trans (sym (IP.pos-* (2 ^ e F.zero) (2 ^ Σ (λ i → e (F.suc i))))) (cong +_ (sym (NP.^-distribˡ-+-* 2 (e F.zero) (Σ (λ i → e (F.suc i)))))))

  wsum-pos : ∀ {k} (g : Fin k → ℕ) → wsum (λ s → + g s) ≡ + Σ g
  wsum-pos {zero} g = refl
  wsum-pos {suc k} g = trans (cong (λ z → + g F.zero Z.+ z) (wsum-pos (λ i → g (F.suc i)))) refl

  wsum-neg : ∀ {k} (L : ℕ) (g : Fin k → ℕ) → wsum (λ s → - (+ (L ℕ.* g s))) ≡ - (+ (L ℕ.* Σ g))
  wsum-neg {zero} L g = cong (λ z → - (+ z)) (sym (NP.*-zeroʳ L))
  wsum-neg {suc k} L g = trans (cong (λ z → - (+ (L ℕ.* g F.zero)) Z.+ z) (wsum-neg L (λ i → g (F.suc i))))
    (trans (sym (IP.neg-distrib-+ (+ (L ℕ.* g F.zero)) (+ (L ℕ.* Σ (λ i → g (F.suc i))))))
      (cong (λ z → - (+ z)) (sym (NP.*-distribˡ-+ L (g F.zero) (Σ (λ i → g (F.suc i)))))))

  -- volume (tabulate f)^L ≤ 2^{Σ c} from the same bound on each row sum.
  vol-pow : ∀ {k m} (L : ℕ) (f : Fin k → Fin m → ℤ) (c : Fin k → ℕ) →
    (∀ s → sumN (λ j → ∣ f s j ∣) ^ L ℕ.≤ 2 ^ c s) → volume (tabulate f) ^ L ℕ.≤ 2 ^ Σ c
  vol-pow {zero} L f c h = NP.≤-reflexive (NP.^-zeroˡ L)
  vol-pow {suc k} L f c h = NP.≤-trans (NP.≤-reflexive (NP.^-distribʳ-* L (sumN (λ j → ∣ f F.zero j ∣)) _))
    (NP.≤-trans (NP.*-mono-≤ (h F.zero) (vol-pow L (λ s → f (F.suc s)) (λ s → c (F.suc s)) (λ s → h (F.suc s))))
      (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 (c F.zero) (Σ (λ s → c (F.suc s)))))))

  -- From e + L·U ≤ C over ℕ: + e ≤ −(L·U) + C over ℤ.
  shift : ∀ e LU C → e ℕ.+ LU ℕ.≤ C → + e Z.≤ - (+ LU) Z.+ + C
  shift e LU C le = subst (Z._≤ - (+ LU) Z.+ + C) (trans (IP.+-comm (- (+ LU)) (+ (e ℕ.+ LU)))
      (trans (IP.+-assoc (+ e) (+ LU) (- (+ LU))) (trans (cong (λ z → + e Z.+ z) (IP.+-inverseʳ (+ LU))) (IP.+-identityʳ (+ e)))))
    (IP.+-monoʳ-≤ (- (+ LU)) (Z.+≤+ le))

module Lift {r m : ℕ} (V : Matrix r m)
  (G : Fin r → Matrix 2 2) (fr : Fin r → Fin 2 → Fin 3) (left : ∀ j → FLW.Left (G j , fr j))
  (fc : Fin m → Fin 2 → Fin 3) where

  open FLW.Frames V G fr left fc public using (E; W; lift-bound; weighted-bound)

  -- The row frame's lines E′_j.
  E′ : Fin r → Matrix 2 2
  E′ j x a = Λ₀ x (fr j a)

  module Budgeted (u : Fin r → ℕ) (c₀ : Fin m → ℕ) (L : ℕ) (qs : List ℕ) (ps : Primes qs) (us : Unique qs)
    (Columns : ∀ i → sumN (λ j → ∣ V j i Z.* + (2 ^ u j) ∣) ^ L ℕ.≤ 2 ^ c₀ i) where

    h : Fin (r ℕ.* 2) → ℤ
    h l = - (+ (L ℕ.* u (blk {r} l)))

    c : Fin (m ℕ.* 2) → ℤ
    c l = + c₀ (blk {m} l)

    budget : ∀ {k} (ρ : Fin k → Fin (r ℕ.* 2)) (σ : Fin k → Fin (m ℕ.* 2)) →
      let d = det (λ t s → W (ρ t) (σ s)) in d ≢ 0ℤ →
      + expense L qs d Z.≤ wsum (λ t → h (ρ t)) Z.+ wsum (λ s → c (σ s))
    budget ρ σ nz = subst₂′ (shift (expense L qs d) (L ℕ.* U) C exps)
      where
      d = det (λ t s → W (ρ t) (σ s))
      U = Σ (λ t → u (blk {r} (ρ t)))
      C = Σ (λ s → c₀ (blk {m} (σ s)))
      -- |d| · 2^U ≤ ∏ₛ Σⱼ |V(j, col s)| 2^{u_j}
      wb : ∣ d ∣ ℕ.* 2 ^ U ℕ.≤ volume (tabulate (λ s j → V j (blk {m} (σ s)) Z.* + (2 ^ u j)))
      wb = subst (λ z → ∣ d ∣ ℕ.* z ℕ.≤ _) (cong ∣_∣ (∏-pow (λ t → u (blk {r} (ρ t)))))
        (weighted-bound ρ σ (λ j → + (2 ^ u j)))
      pw : (∣ d ∣ ℕ.* 2 ^ U) ^ L ℕ.≤ 2 ^ C
      pw = NP.≤-trans (NP.^-monoˡ-≤ L wb) (vol-pow L _ (λ s → c₀ (blk {m} (σ s))) (λ s → Columns (blk {m} (σ s))))
      two : 2 ^ (expense L qs d ℕ.+ L ℕ.* U) ℕ.≤ 2 ^ C
      two = NP.≤-trans (NP.≤-reflexive (NP.^-distribˡ-+-* 2 (expense L qs d) (L ℕ.* U)))
        (NP.≤-trans (NP.*-mono-≤ (product-bound L ps us d nz)
            (NP.≤-reflexive (trans (cong (2 ^_) (NP.*-comm L U)) (sym (NP.^-*-assoc 2 U L)))))
          (NP.≤-trans (NP.≤-reflexive (sym (NP.^-distribʳ-* L ∣ d ∣ (2 ^ U)))) pw))
      exps : expense L qs d ℕ.+ L ℕ.* U ℕ.≤ C
      exps = reflect two
      subst₂′ : + expense L qs d Z.≤ - (+ (L ℕ.* U)) Z.+ + C →
        + expense L qs d Z.≤ wsum (λ t → h (ρ t)) Z.+ wsum (λ s → c (σ s))
      subst₂′ le = subst (λ z → + expense L qs d Z.≤ z)
        (sym (cong₂ Z._+_ (wsum-neg L (λ t → u (blk {r} (ρ t)))) (wsum-pos (λ s → c₀ (blk {m} (σ s)))))) le

    -- The response, for a nonzero k-minor of V on rows i, columns j, with column inverses H′ of E.
    module Response {k : ℕ} (x : Fin (m ℕ.* 2) → ℤ) (i : Fin k → Fin r) (j : Fin k → Fin m)
      (vz : det (λ a b → V (i a) (j b)) ≢ 0ℤ)
      (back : ∀ a → (E′ a · G a) ≋ I) (H′ : Fin m → Matrix 2 2) (hH : ∀ b → (H′ b · E b) ≋ I)
      (t δ : ℕ) where

      I₀ : Fin (k ℕ.* 2) → Fin (r ℕ.* 2)
      I₀ = i ⊠ idF

      J₀ : Fin (k ℕ.* 2) → Fin (m ℕ.* 2)
      J₀ = j ⊠ idF

      good : det (λ a b → W (I₀ a) (J₀ b)) ≢ 0ℤ
      good eq = vz (minor-zero-⇒ V G E′ E H′ back hH i j eq)

      open MPL.Response W x I₀ J₀ good h c L qs t δ public using (Budget; width; module Sample)

      discharged : Budget
      discharged k′ _ ρ σ nz = budget ρ σ nz

      response : ∀ B d H → width ℕ.≤ H →
        + δ Z.* loss (weight L) qs (Sample.base B d H) (Sample.at-place B d H)
          Z.≤ credit t δ (Sample.base B d H) (Sample.row B d H) (Sample.column B d H)
      response B d H le = Sample.estimate B d H discharged le
