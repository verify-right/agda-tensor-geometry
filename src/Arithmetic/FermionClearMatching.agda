{-# OPTIONS --safe --without-K #-}
-- The cleared matrix entry of one Wick matching.
--
-- Let M be a matching of two words l, r of the same length d + 1, with pole
-- order p = `pole M` and residual ρ (`Arithmetic.MatchingWeight`). Put
-- L = Σ l + Σ r + d, the clearing exponent. Let P be a Laurent residual
-- (`Arithmetic.FermionClear.Residual`) and let two families of truncated
-- coefficient sequences f N, g N agree, from the cutoffs cutF, cutG on, with
-- a · F p and a · R p (the forward and reverse kernels of pole order p). Then
-- for every N at least the finite window bound `bound` of both cutoffs,
--
--   Δ^L (act P (f N)) s − Δ^L (act P (g N)) s  =  a · Σ P    if ρ = [],
--                                              =  0           if ρ ≠ [].
--
-- The case ρ = [] combines `FermionClear.clear-full` with
-- `MatchingWeight.full-pole-order` (p = L + 1); the case ρ ≠ [] combines
-- `FermionClear.clear-partial` with `MatchingWeight.partial-pole-order` (p ≤ L).
-- `clear-empty-residual` specializes P to the residual of the empty normal
-- product, whose single monomial has coefficient δ(α, β).
--
-- Source: constructive counterpart of `Fermion.Matching.eventually_clear_of_coeff`
-- and its helper `sum_empty_residual` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickClearMatching.lean
-- Differences from the Lean: the filter `∀ᶠ N in atTop` is the explicit window
-- bound; `hlen : l.length = r.length`, `hne : l ≠ []` are `length l ≡ suc d`,
-- `length r ≡ suc d`; labels are the modes themselves (Lean `Prod.snd`);
-- the Laurent polynomial `mixedNormal ρ α β` of a nonempty residual is not
-- constructed, so P is an arbitrary residual; `(1 − T)^L * (f N * P)` is
-- `iterate Δ (act P (f N)) L`.
module Arithmetic.FermionClearMatching where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Data.Integer.Base using (ℤ; _-_; _*_; 0ℤ; 1ℤ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Data.Integer.Properties as ℤP
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.FermionKernel using (F; R; Δ)
open import Arithmetic.MatchingWeight using (Σ; Matching; pole; full-pole-order; partial-pole-order)
open import Arithmetic.FermionClear using (Residual; act; sumC; Agree; bound; agree-from-cut; clear-full; clear-partial)

private _⊔_ = ℕ._⊔_

-- The residual-dependent value: c for a complete matching, 0 otherwise.
whenEmpty : List ℕ → ℤ → ℤ
whenEmpty []      c = c
whenEmpty (_ ∷ _) c = 0ℤ

private
  ≤-both : ∀ {a b N} → a ⊔ b ≤ N → a ≤ N × b ≤ N
  ≤-both h = ℕP.≤-trans (ℕP.m≤m⊔n _ _) h , ℕP.≤-trans (ℕP.m≤n⊔m _ _) h

-- Lean `Matching.eventually_clear_of_coeff`.
clear-of-coeff : ∀ {l r ρ d} (M : Matching l r ρ) → length l ≡ suc d → length r ≡ suc d →
  ∀ (cutF cutG : ℤ → ℕ) (P : Residual) (a : ℤ) (f g : ℕ → ℤ → ℤ) s →
  (∀ s′ N → cutF s′ ≤ N → f N s′ ≡ a * F (pole M) s′) →
  (∀ s′ N → cutG s′ ≤ N → g N s′ ≡ a * R (pole M) s′) →
  ∀ N → bound cutF (Σ l ℕ.+ Σ r ℕ.+ d) P s ⊔ bound cutG (Σ l ℕ.+ Σ r ℕ.+ d) P s ≤ N →
  iterate Δ (act P (f N)) (Σ l ℕ.+ Σ r ℕ.+ d) s - iterate Δ (act P (g N)) (Σ l ℕ.+ Σ r ℕ.+ d) s
    ≡ whenEmpty ρ (a * sumC P)
clear-of-coeff {l} {r} {[]} {d} M el er cutF cutG P a f g s hf hg N b =
  clear-full {Σ l ℕ.+ Σ r ℕ.+ d} P a (f N) (g N) s
    (subst (λ k → Agree (Σ l ℕ.+ Σ r ℕ.+ d) P s (f N) (λ s′ → a * F k s′))
           (full-pole-order M el er) (agree-from-cut cutF _ P s f (λ s′ → a * F (pole M) s′) hf N (proj₁ (≤-both b))))
    (subst (λ k → Agree (Σ l ℕ.+ Σ r ℕ.+ d) P s (g N) (λ s′ → a * R k s′))
           (full-pole-order M el er) (agree-from-cut cutG _ P s g (λ s′ → a * R (pole M) s′) hg N (proj₂ (≤-both b))))
clear-of-coeff {l} {r} {x ∷ ρ} {d} M el er cutF cutG P a f g s hf hg N b =
  clear-partial {Σ l ℕ.+ Σ r ℕ.+ d} {pole M} (partial-pole-order M el er) P a (f N) (g N) s
    (agree-from-cut cutF _ P s f (λ s′ → a * F (pole M) s′) hf N (proj₁ (≤-both b)))
    (agree-from-cut cutG _ P s g (λ s′ → a * R (pole M) s′) hg N (proj₂ (≤-both b)))

-- The residual of the empty normal product: one monomial of degree 0 with
-- coefficient δ(α, β) (Lean `mixedNormal [] α β`).
emptyResidual : ℤ → Residual
emptyResidual δ = (0ℤ , δ) ∷ []

-- A complete matching clears to its numerator times δ(α, β) (Lean `sum_empty_residual`
-- supplies sumC (emptyResidual δ) = δ).
clear-empty-residual : ∀ {l r d} (M : Matching l r []) → length l ≡ suc d → length r ≡ suc d →
  ∀ cutF cutG (δ a : ℤ) f g s →
  (∀ s′ N → cutF s′ ≤ N → f N s′ ≡ a * F (pole M) s′) →
  (∀ s′ N → cutG s′ ≤ N → g N s′ ≡ a * R (pole M) s′) →
  ∀ N → bound cutF (Σ l ℕ.+ Σ r ℕ.+ d) (emptyResidual δ) s ⊔ bound cutG (Σ l ℕ.+ Σ r ℕ.+ d) (emptyResidual δ) s ≤ N →
  iterate Δ (act (emptyResidual δ) (f N)) (Σ l ℕ.+ Σ r ℕ.+ d) s - iterate Δ (act (emptyResidual δ) (g N)) (Σ l ℕ.+ Σ r ℕ.+ d) s ≡ a * δ
clear-empty-residual M el er cutF cutG δ a f g s hf hg N b =
  trans (clear-of-coeff M el er cutF cutG (emptyResidual δ) a f g s hf hg N b)
        (cong (a *_) (ℤP.+-identityʳ δ))
