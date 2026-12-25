{-# OPTIONS --safe --without-K #-}
module Arithmetic.ResidueDecomposition where

-- Residue decomposition of a fermionic state (C2 plan, Lemma 6,
-- fermionic-state-count-C2-reviewed.md §3).
--
-- `unsection n m` cuts a state T of n·m modes into its m residue classes
-- Tⱼ = {i : m·i + j ∈ T}; it is a right inverse of `ResidueInjection.section`:
--
--   `section-unsection` : section (unsection T) ≡ T.
--
-- Lemma 6 (cleared).  If energy T ≤ N ≤ m², then, with m = m'+1,
--
--   `residue-bound` : Σⱼ energy Tⱼ ≤ m + m' = 2m − 1.
--
-- Proof: Lemma 2 (`ResidueInjection.energy-section`) gives
-- w(T) + m·|T| = m·Σⱼ w(Tⱼ) + Σⱼ (2j+1)|Tⱼ|, where Σⱼ (2j+1)|Tⱼ| ≥ |T|, and
-- |T|² ≤ w(T) ≤ m² (Lemma 1) gives |T| ≤ m, so (m−1)|T| ≤ (m−1)m.
-- The report's rational form is  m·Σⱼ w(Tⱼ) ≤ N + (m−1)|T|.

open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (energy)
open import Arithmetic.FermionStateCount using (degree²≤energy)
open import Arithmetic.ResidueInjection using (sum; oddW; section; degree-section; energy-section)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_)
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; +-mono-≤; +-monoʳ-≤; *-monoʳ-≤; *-mono-<; *-cancelˡ-≤; +-cancelʳ-≤; <⇒≱; ≰⇒>; _≤?_; m≤m+n)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; map; replicate; zipWith; take; drop)
open import Data.Vec.Properties using (take++drop≡id)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Arithmetic.ResidueInjection using (heads; tails)

private variable
  n m : ℕ

------------------------------------------------------------------------
-- unsection

unsection : ∀ n m → State (n * m) → Vec (State n) m
unsection zero    m x = replicate m []
unsection (suc n) m x = zipWith _∷_ (take m x) (unsection n m (drop m x))

private
  heads-zip : ∀ {n m} (hs : Vec Bool m) (Us : Vec (State n) m) → heads (zipWith _∷_ hs Us) ≡ hs
  heads-zip []       []       = refl
  heads-zip (h ∷ hs) (U ∷ Us) = cong (h ∷_) (heads-zip hs Us)

  tails-zip : ∀ {n m} (hs : Vec Bool m) (Us : Vec (State n) m) → tails (zipWith _∷_ hs Us) ≡ Us
  tails-zip []       []       = refl
  tails-zip (h ∷ hs) (U ∷ Us) = cong (U ∷_) (tails-zip hs Us)

section-unsection : ∀ n m (x : State (n * m)) → section (unsection n m x) ≡ x
section-unsection zero    m []       = refl
section-unsection (suc n) m x =
  trans (cong₂ _++_ (heads-zip (take m x) U) (cong section (tails-zip (take m x) U)))
    (trans (cong (take m x ++_) (section-unsection n m (drop m x)))
           (take++drop≡id m x))
  where U = unsection n m (drop m x)

------------------------------------------------------------------------
-- Lemma 6

private
  sum≤oddW : ∀ {m} (ds : Vec ℕ m) → sum ds ≤ oddW ds
  sum≤oddW []       = ≤-refl
  sum≤oddW (d ∷ ds) =
    +-monoʳ-≤ d (≤-trans (sum≤oddW ds) (m≤m+n (oddW ds) (2 * sum ds)))

  sq≤sq⇒≤ : ∀ d m → d * d ≤ m * m → d ≤ m
  sq≤sq⇒≤ d m h with d ≤? m
  ... | yes p = p
  ... | no ¬p = ⊥-elim (<⇒≱ (*-mono-< m<d m<d) h)
    where m<d = ≰⇒> ¬p

  arith : ∀ m' g S sd o e N → sd ≤ o → e + suc m' * sd ≡ suc m' * S + o
    → e ≤ N → N ≤ suc m' * (suc m' * (g * g)) → sd ≤ suc m' * g → S ≤ suc m' * (g * g) + m' * g
  arith m' g S sd o e N sd≤o eq e≤N N≤mm sd≤m =
    *-cancelˡ-≤ (suc m') (+-cancelʳ-≤ sd (suc m' * S) (suc m' * (suc m' * (g * g) + m' * g)) chain)
    where
    expand : ∀ m' sd → suc m' * sd ≡ sd + m' * sd
    expand = solve-∀
    chain : suc m' * S + sd ≤ suc m' * (suc m' * (g * g) + m' * g) + sd
    chain =
      ≤-trans (+-monoʳ-≤ (suc m' * S) sd≤o)
        (≤-trans (≤-reflexive (sym eq))
          (≤-trans (+-mono-≤ (≤-trans e≤N N≤mm) (≤-reflexive (expand m' sd)))
            (≤-trans (+-monoʳ-≤ (suc m' * (suc m' * (g * g))) (+-monoʳ-≤ sd (*-monoʳ-≤ m' sd≤m)))
              (≤-reflexive (final′ m' g sd)))))
      where final′ : ∀ m' g sd → suc m' * (suc m' * (g * g)) + (sd + m' * (suc m' * g)) ≡ suc m' * (suc m' * (g * g) + m' * g) + sd
            final′ = solve-∀

-- Lemma 6 for an explicit tuple of classes, with the energy bound m²g² (g = 1 is Lemma 6).
residue-bound-tuple-gen : ∀ {n} m' g (Ss : Vec (State n) (suc m')) {N}
  → energy (section Ss) ≤ N → N ≤ suc m' * (suc m' * (g * g)) → sum (map energy Ss) ≤ suc m' * (g * g) + m' * g
residue-bound-tuple-gen {n} m' g Ss {N} e≤N N≤mm =
  arith m' g (sum (map energy Ss)) sd (oddW (map degree Ss)) (energy (section Ss)) N
    (subst (_≤ oddW (map degree Ss)) sd≡ (sum≤oddW (map degree Ss)))
    (trans (cong (λ z → energy (section Ss) + suc m' * z) (sym sd≡)) (energy-section Ss))
    e≤N N≤mm
    d≤m
  where
  sd = degree (section Ss)
  sd≡ : sum (map degree Ss) ≡ sd
  sd≡ = sym (degree-section Ss)
  d≤m : degree (section Ss) ≤ suc m' * g
  d≤m = sq≤sq⇒≤ _ _ (≤-trans (degree²≤energy (section Ss)) (≤-trans e≤N (≤-trans N≤mm (≤-reflexive (e m' g)))))
    where e : ∀ m' g → suc m' * (suc m' * (g * g)) ≡ suc m' * g * (suc m' * g)
          e = solve-∀

-- Lemma 6 generalised: if energy T ≤ m²g² then Σⱼ energy Tⱼ ≤ m g² + (m−1) g.
residue-bound-gen : ∀ n m' g (T : State (n * suc m')) {N}
  → energy T ≤ N → N ≤ suc m' * (suc m' * (g * g))
  → sum (map energy (unsection n (suc m') T)) ≤ suc m' * (g * g) + m' * g
residue-bound-gen n m' g T e≤N N≤mm =
  residue-bound-tuple-gen m' g (unsection n (suc m') T)
    (subst (λ x → energy x ≤ _) (sym (section-unsection n (suc m') T)) e≤N) N≤mm

-- Lemma 6: the residue classes of T have total energy at most 2m − 1.
residue-bound : ∀ n m' (T : State (n * suc m')) {N}
  → energy T ≤ N → N ≤ suc m' * suc m'
  → sum (map energy (unsection n (suc m') T)) ≤ suc m' + m'
residue-bound n m' T e≤N N≤mm =
  ≤-trans (residue-bound-gen n m' 1 T e≤N (≤-trans N≤mm (≤-reflexive (e1 m'))))
          (≤-reflexive (e2 m'))
  where e1 : ∀ m' → suc m' * suc m' ≡ suc m' * (suc m' * (1 * 1))
        e1 = solve-∀
        e2 : ∀ m' → suc m' * (1 * 1) + m' * 1 ≡ suc m' + m'
        e2 = solve-∀
