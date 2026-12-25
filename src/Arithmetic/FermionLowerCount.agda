{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionLowerCount where

-- Lower bounds for the fermionic state count (C2 plan, Lemma 5 and §5;
-- fermionic-state-count-C2-reviewed.md).
--
-- Energy bounds for a state x on n modes with degree d, counting modes from p:
--
--   `weight-top`  : weightFrom p x + d² ≤ d·(2p+2n)    (the d highest modes cost most)
--   `weight-all`  : weightFrom p x ≤ n·(2p+n)           (every mode occupied)
--
-- Lemma 5 (crude lower bound):
--
--   `central-lower`  : 2^k ≤ choose (2k) k
--   `choose-lower`   : choose (2k) k ≤ D (2k) (3k²)
--
-- The k-subsets of the first 2k modes are `Arithmetic.FermionBasis.decode`;
-- by `weight-top` with p = 0, n = 2k, d = k their energy is ≤ 4k² − k² = 3k².
--
-- All subsets of the first k² modes have energy ≤ (k²)² = k⁴:
--
--   `subsets-lower`  : 2^N ≤ D N (N·N)                  (N = k²: D(h) ≥ 2^(k²) for h = k⁴)
--
-- Versions at `Dstar` (Arithmetic.FermionModeMonotone), which need no mode
-- count: `choose-lower*`, `subsets-lower*`, `subsets-lower-k⁴`.

open import Arithmetic.FermionBasis using (State; degree; Basis; decode; weight; unique)
open import Arithmetic.FermionEnergy using (weightFrom; energy; enumerate; allStates; all-complete; complete; sound)
open import Arithmetic.FermionStateCount using (D; Unique-allStates)
open import Arithmetic.FermionModeMonotone using (Dstar; D-mono-n)
open import Arithmetic.ListCardinality using (length-inj)
open import Probability.FixedWeight using (choose)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (m≤n⇒∃[o]m+o≡n; ≤-trans; ≤-reflexive; ≤-refl; +-monoˡ-≤; +-monoʳ-≤; +-mono-≤; m≤m+n; m≤n+m; +-cancelʳ-≤; *-monoʳ-≤; +-suc; m≤m*n; m≤n*m; *-comm)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset.Properties using (∣p∣≤n)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_; _++_; map; length; allFin)
open import Data.List.Properties using (length-++; length-map; length-tabulate)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)

------------------------------------------------------------------------
-- Energy bounds

private
  -- Occupying mode p raises the bound d·(2p+2n) by exactly the cost 2p+1 of the mode,
  -- plus 2d+1 for d² ↦ (d+1)², when d ≤ n.
  step-true : ∀ p w d n → d ≤ n → w + d * d ≤ d * (2 * suc p + 2 * n)
    → (2 * p + 1) + w + suc d * suc d ≤ suc d * (2 * p + 2 * suc n)
  step-true p w d n d≤n ih with m≤n⇒∃[o]m+o≡n d≤n
  ... | e , refl = ≤-trans (≤-reflexive (lhs p w d e))
                     (≤-trans (+-monoˡ-≤ (2 * p + 2 * d + 2) ih)
                       (≤-trans (m≤m+n _ (2 * e)) (≤-reflexive (rhs p d e))))
    where
    lhs : ∀ p w d e → (2 * p + 1) + w + suc d * suc d ≡ (w + d * d) + (2 * p + 2 * d + 2)
    lhs = solve-∀
    rhs : ∀ p d e → d * (2 * suc p + 2 * (d + e)) + (2 * p + 2 * d + 2) + 2 * e ≡ suc d * (2 * p + 2 * suc (d + e))
    rhs = solve-∀

  step-false : ∀ p d n → d * (2 * suc p + 2 * n) ≡ d * (2 * p + 2 * suc n)
  step-false = solve-∀

weight-top : ∀ {n} p (x : State n) → weightFrom p x + degree x * degree x ≤ degree x * (2 * p + 2 * n)
weight-top p []           = ≤-refl
weight-top {suc n} p (false ∷ x) =
  ≤-trans (weight-top (suc p) x) (≤-reflexive (step-false p (degree x) n))
weight-top {suc n} p (true ∷ x) =
  step-true p (weightFrom (suc p) x) (degree x) n (∣p∣≤n x) (weight-top (suc p) x)

private
  step-all-false : ∀ p n → n * (2 * suc p + n) + (2 * p + 1) ≡ suc n * (2 * p + suc n)
  step-all-false = solve-∀

  step-all-true : ∀ p n → (2 * p + 1) + n * (2 * suc p + n) ≡ suc n * (2 * p + suc n)
  step-all-true = solve-∀

weight-all : ∀ {n} p (x : State n) → weightFrom p x ≤ n * (2 * p + n)
weight-all p []           = z≤n
weight-all {suc n} p (false ∷ x) =
  ≤-trans (weight-all (suc p) x) (≤-trans (m≤m+n _ (2 * p + 1)) (≤-reflexive (step-all-false p n)))
weight-all {suc n} p (true ∷ x) =
  ≤-trans (+-monoʳ-≤ (2 * p + 1) (weight-all (suc p) x)) (≤-reflexive (step-all-true p n))

------------------------------------------------------------------------
-- Lemma 5

private
  cl : ∀ k → 3 * (k * k) + k * k ≡ k * (2 * 0 + 2 * (k + k))
  cl = solve-∀

-- k occupied modes among 2k: energy ≤ 3k².
energy-top : ∀ k (x : State (k + k)) → degree x ≡ k → energy x ≤ 3 * (k * k)
energy-top k x d≡k = +-cancelʳ-≤ (k * k) _ _
  (≤-trans (subst (λ t → energy x + t * t ≤ t * (2 * 0 + 2 * (k + k))) d≡k (weight-top 0 x))
           (≤-reflexive (sym (cl k))))

-- binom(2k,k) ≤ D(2k, 3k²).
choose-lower : ∀ k → choose (k + k) k ≤ D (k + k) (3 * (k * k))
choose-lower k = subst (_≤ D (k + k) (3 * (k * k))) (length-tabulate (λ i → i))
  (length-inj {f = decode {k + k} {k}} (λ {i} {j} → unique {k + k} {k} i j) (allFin⁺ (choose (k + k) k)) sub)
  where
  sub : ∀ {i : Fin (choose (k + k) k)} → i ∈ allFin (choose (k + k) k) → decode {k + k} {k} i ∈ enumerate {k + k} (3 * (k * k))
  sub {i} _ = complete {k + k} (3 * (k * k)) (decode {k + k} {k} i) (energy-top k (decode {k + k} {k} i) (weight {k + k} {k} i))

-- 2^k ≤ binom(2k,k): binom(2k+2,k+1) = binom(2k+1,k) + binom(2k+1,k+1) ≥ 2·binom(2k,k).
private
  shift : ∀ k → suc k + suc k ≡ suc (suc (k + k))
  shift k = cong suc (+-suc k k)

  -- binom(2k+1,k) ≥ binom(2k,k)
  below : ∀ k → choose (k + k) k ≤ choose (suc (k + k)) k
  below zero    = ≤-refl
  below (suc j) = m≤n+m _ (choose (suc (j + suc j)) j)

  -- binom(2k+1,k+1) ≥ binom(2k,k)
  above : ∀ k → choose (k + k) k ≤ choose (suc (k + k)) (suc k)
  above k = m≤m+n _ (choose (k + k) (suc k))

private
  pw : ∀ k → 2 ^ suc k ≡ 2 * 2 ^ k
  pw k = refl

  two : ∀ c → 2 * c ≡ c + c
  two = solve-∀

central-step : ∀ k → 2 * choose (k + k) k ≤ choose (suc k + suc k) (suc k)
central-step k = subst (λ n → 2 * choose (k + k) k ≤ choose n (suc k)) (sym (shift k))
  (≤-trans (≤-reflexive (two (choose (k + k) k))) (+-mono-≤ (below k) (above k)))

central-lower : ∀ k → 2 ^ k ≤ choose (k + k) k
central-lower zero    = s≤s z≤n
central-lower (suc k) =
  ≤-trans (≤-trans (≤-reflexive (pw k)) (*-monoʳ-≤ 2 (central-lower k))) (central-step k)

------------------------------------------------------------------------
-- All subsets of the first N modes: 2^N ≤ D(N, N²)

length-allStates : ∀ n → length (allStates n) ≡ 2 ^ n
length-allStates zero    = refl
length-allStates (suc n) =
  trans (length-++ (map (false ∷_) (allStates n)))
    (trans (cong₂ _+_ (trans (length-map (false ∷_) (allStates n)) (length-allStates n))
                      (trans (length-map (true ∷_) (allStates n)) (length-allStates n)))
           (sym (two' (2 ^ n))))
  where
  two' : ∀ c → 2 * c ≡ c + c
  two' = solve-∀

private
  id0 : ∀ N → 2 * 0 + N ≡ N
  id0 = solve-∀

-- Every state on N modes has energy ≤ N².
subsets-lower : ∀ N → 2 ^ N ≤ D N (N * N)
subsets-lower N = subst (_≤ D N (N * N)) (length-allStates N)
  (length-inj {f = λ x → x} (λ eq → eq) (Unique-allStates N)
    (λ {x} _ → complete {N} (N * N) x (≤-trans (weight-all 0 x) (≤-reflexive (cong (N *_) (id0 N))))))

private
  fits : ∀ N → N ≤ suc (N * N)
  fits zero    = z≤n
  fits (suc N) = ≤-trans (m≤n*m (suc N) (suc N)) (m≤n+m _ 1)

-- 2^N ≤ Dstar(N²), in particular 2^(k²) ≤ Dstar(k⁴) (N = k²).
subsets-lower* : ∀ N → 2 ^ N ≤ Dstar (N * N)
subsets-lower* N = ≤-trans (subsets-lower N) (D-mono-n (N * N) (fits N))

-- binom(2k,k) ≤ Dstar(3k²).
choose-lower* : ∀ k → choose (k + k) k ≤ Dstar (3 * (k * k))
choose-lower* k = ≤-trans (choose-lower k) (D-mono-n (3 * (k * k)) (fits2 k))
  where
  fits2 : ∀ k → k + k ≤ suc (3 * (k * k))
  fits2 zero    = z≤n
  fits2 (suc j) = ≤-trans (m≤m+n _ (3 * j * j + 4 * j + 2)) (≤-reflexive (sym (e j)))
    where
    e : ∀ j → suc (3 * (suc j * suc j)) ≡ (suc j + suc j) + (3 * j * j + 4 * j + 2)
    e = solve-∀

-- D(h) ≥ 2^(k²) for h = k⁴.
subsets-lower-k⁴ : ∀ k → 2 ^ (k * k) ≤ Dstar (k ^ 4)
subsets-lower-k⁴ k = subst (λ h → 2 ^ (k * k) ≤ Dstar h) (sym (p4 k)) (subsets-lower* (k * k))
  where
  q : ∀ k → k * (k * (k * (k * 1))) ≡ (k * k) * (k * k)
  q = solve-∀

  p4 : ∀ k → k ^ 4 ≡ (k * k) * (k * k)
  p4 = q
