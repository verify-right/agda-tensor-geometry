{-# OPTIONS --safe --without-K #-}
-- The framed-lift allocation bound for frames indexed by Fin r, with row weights.
--
-- Setting (as in `Arithmetic.FramedLiftBound`). V is an integer r × m matrix. Row group j has a 2 × 2 integer matrix
-- G j and a pair of lines fr j with G j · E′ j = I (`left`), E′ j = [ℓ_{fr j 0} | ℓ_{fr j 1}]. Column group i has the
-- lines fc i, E i = [ℓ_{fc i 0} | ℓ_{fc i 1}]. The lift is `FrameBlockMinor.frameLift V G E`, blocks V(j,i)·G_j E_i.
--
-- Results.
--   `lift-bound`: every square minor has |det| ≤ ∏ₛ Σⱼ |V(j, col s)|. FramedLiftBound indexes frames by ℕ; here
--     they are extended from Fin r by the identity frame (`ext`), which satisfies `left`.
--   `weighted-bound`: for integer row weights a, |det W_{ρ,σ}| · |∏ₜ a(row group of ρ t)| ≤ ∏ₛ Σⱼ |V(j, col s)·a j|.
--     Proof: the lift of diag(a)·V is W with row (j, ·) scaled by a j (`det-row-scale`).
module Arithmetic.FramedLiftWeighted where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (fromℕ<-toℕ; toℕ<n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Integer.Base as Z using (ℤ; ∣_∣)
import Data.Integer.Properties as IP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥-elim)
open import Data.Vec.Base using (tabulate)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix; _·_; I)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong; ∏; det-row-scale)
open import Matrix.IncidenceMinors using (δ)
open import Arithmetic.IncidenceMixture using (volume)
open import Arithmetic.AllocationLineInstance using (Λ₀; β₀)
open import Arithmetic.FrameBlockMinor using (frameLift; blk; sub)
import Arithmetic.FramedLiftBound as FLB

------------------------------------------------------------------------
-- Extending data on Fin r to ℕ by a default value.

pick : ∀ {A : Set} {r} → (Fin r → A) → A → (n : ℕ) → Dec (n ℕ.< r) → A
pick f x n (yes p) = f (fromℕ< p)
pick f x n (no _) = x

ext : ∀ {A : Set} {r} → (Fin r → A) → A → ℕ → A
ext {r = r} f x n = pick f x n (n NP.<? r)

ext-toℕ : ∀ {A : Set} {r} (f : Fin r → A) (x : A) (j : Fin r) → ext f x (toℕ j) ≡ f j
ext-toℕ {r = r} f x j = go (toℕ j NP.<? r)
  where
  go : (q : Dec (toℕ j ℕ.< r)) → pick f x (toℕ j) q ≡ f j
  go (yes p) = cong f (fromℕ<-toℕ j p)
  go (no ¬p) = ⊥-elim (¬p (toℕ<n j))

ext-all : ∀ {A : Set} {r} (P : A → Set) (f : Fin r → A) (x : A) → (∀ j → P (f j)) → P x → ∀ n → P (ext f x n)
ext-all {r = r} P f x hf hx n = go (n NP.<? r)
  where
  go : (q : Dec (n ℕ.< r)) → P (pick f x n q)
  go (yes p) = hf (fromℕ< p)
  go (no _) = hx

------------------------------------------------------------------------
-- Frames.

-- A row frame: G with G · [ℓ_{fr 0} | ℓ_{fr 1}] = I.
Left : Matrix 2 2 × (Fin 2 → Fin 3) → Set
Left (G , fr) = ∀ a i → (G · Λ₀) i (fr a) ≡ δ a i

private
  identity-left : Left (I , β₀)
  identity-left F.zero F.zero = refl
  identity-left F.zero (F.suc F.zero) = refl
  identity-left (F.suc F.zero) F.zero = refl
  identity-left (F.suc F.zero) (F.suc F.zero) = refl

  scale : ∀ v a g → (v Z.* a) Z.* g ≡ a Z.* (v Z.* g)
  scale = solve-∀

module Frames {r m : ℕ} (V : Matrix r m)
  (G : Fin r → Matrix 2 2) (fr : Fin r → Fin 2 → Fin 3) (left : ∀ j → Left (G j , fr j))
  (fc : Fin m → Fin 2 → Fin 3) where

  E : Fin m → Matrix 2 2
  E i x b = Λ₀ x (fc i b)

  private
    Gℕ : ℕ → Matrix 2 2 × (Fin 2 → Fin 3)
    Gℕ = ext (λ j → G j , fr j) (I , β₀)

    leftℕ : ∀ n → Left (Gℕ n)
    leftℕ = ext-all Left (λ j → G j , fr j) (I , β₀) left identity-left

    module F0 (U : Matrix r m) = FLB.Frames U (λ n → proj₁ (Gℕ n)) (λ n → proj₂ (Gℕ n)) leftℕ fc

    W-eq : ∀ (U : Matrix r m) l l′ → F0.W U l l′ ≡ frameLift U G E l l′
    W-eq U l l′ = cong (λ g → U (blk {r} l) (blk {m} l′) Z.* (g · E (blk {m} l′)) (sub {r} l) (sub {m} l′))
      (cong proj₁ (ext-toℕ (λ j → G j , fr j) (I , β₀) (blk {r} l)))

  W : Matrix (r ℕ.* 2) (m ℕ.* 2)
  W = frameLift V G E

  bound-for : ∀ (U : Matrix r m) {k} (ρ : Fin k → Fin (r ℕ.* 2)) (σ : Fin k → Fin (m ℕ.* 2)) →
    ∣ det (λ t s → frameLift U G E (ρ t) (σ s)) ∣ ℕ.≤ volume (tabulate (λ s j → U j (blk {m} (σ s))))
  bound-for U ρ σ = subst (λ z → ∣ z ∣ ℕ.≤ _) (det-cong (λ t s → W-eq U (ρ t) (σ s))) (F0.framed-bound U ρ σ)

  lift-bound : ∀ {k} (ρ : Fin k → Fin (r ℕ.* 2)) (σ : Fin k → Fin (m ℕ.* 2)) →
    ∣ det (λ t s → W (ρ t) (σ s)) ∣ ℕ.≤ volume (tabulate (λ s j → V j (blk {m} (σ s))))
  lift-bound = bound-for V

  weighted-bound : ∀ {k} (ρ : Fin k → Fin (r ℕ.* 2)) (σ : Fin k → Fin (m ℕ.* 2)) (a : Fin r → ℤ) →
    ∣ det (λ t s → W (ρ t) (σ s)) ∣ ℕ.* ∣ ∏ (λ t → a (blk {r} (ρ t))) ∣
      ℕ.≤ volume (tabulate (λ s j → V j (blk {m} (σ s)) Z.* a j))
  weighted-bound ρ σ a = NP.≤-trans (NP.≤-reflexive eq) (bound-for (λ j i → V j i Z.* a j) ρ σ)
    where
    u = λ t → a (blk {r} (ρ t))
    M = λ t s → W (ρ t) (σ s)
    eq : ∣ det M ∣ ℕ.* ∣ ∏ u ∣ ≡ ∣ det (λ t s → frameLift (λ j i → V j i Z.* a j) G E (ρ t) (σ s)) ∣
    eq = trans (NP.*-comm ∣ det M ∣ ∣ ∏ u ∣) (trans (sym (IP.abs-* (∏ u) (det M)))
      (cong ∣_∣ (trans (sym (det-row-scale u M))
        (det-cong (λ t s → sym (scale (V (blk {r} (ρ t)) (blk {m} (σ s))) (u t) _))))))
