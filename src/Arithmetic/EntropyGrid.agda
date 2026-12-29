{-# OPTIONS --safe --without-K #-}
-- Integer rounding of a count vector to a prescribed total.
--
-- Statement.  For m : Fin d → ℕ and M > 0, N, the vector rnd m (cumulative rounding of N·m/M) satisfies
--   ⌊N·m z / M⌋ ≤ rnd m z ≤ ⌊N·m z / M⌋ + 1   (`rnd-lo`, `rnd-hi`)  and  Σ rnd m = N  when Σ m = M  (`rnd-total`).
-- Proof idea.  Put rnd m z = ⌊N·S_z/M⌋ − ⌊N·S_{z+1}/M⌋ for the suffix sums S_z of m.  The sums telescope, and
-- ⌊x/M⌋ + ⌊y/M⌋ ≤ ⌊(x+y)/M⌋ ≤ ⌊x/M⌋ + ⌊y/M⌋ + 1 (`div-super`, `div-sub`) bounds each entry.
-- Source: standard cumulative (largest-remainder style) rounding; no reference claimed beyond folklore.
module Arithmetic.EntropyGrid where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_/_; _%_; m/n*n≤m; m*n/n≡m; m%n<n; m≡m%n+[m/n]*n; /-monoˡ-≤)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Empty using (⊥-elim)
open import Arithmetic.MixedRadixGraph using (sum)
open import Data.Nat.DivMod using (0/n≡0)

------------------------------------------------------------------------
-- Floors of sums

div-super : ∀ M .{{_ : NonZero M}} x y → x / M + y / M ≤ (x + y) / M
div-super M x y = NP.≤-trans (NP.≤-reflexive (sym (m*n/n≡m (x / M + y / M) M)))
  (/-monoˡ-≤ M (NP.≤-trans (NP.≤-reflexive (NP.*-distribʳ-+ M (x / M) (y / M)))
                           (NP.+-mono-≤ (m/n*n≤m x M) (m/n*n≤m y M))))

private
  lin : ∀ a b u v M → (a + u * M) + (b + v * M) ≡ (a + b) + (u + v) * M
  lin = solve-∀
  two : ∀ Q M → (Q + 2) * M ≡ Q * M + (M + M)
  two = solve-∀

div-sub : ∀ M .{{_ : NonZero M}} x y → (x + y) / M ≤ x / M + y / M + 1
div-sub M x y with NP.≤-<-connex ((x + y) / M) (suc (x / M + y / M))
... | inj₁ le = NP.≤-trans le (NP.≤-reflexive (NP.+-comm 1 (x / M + y / M)))
... | inj₂ gt = ⊥-elim (NP.<⇒≱ key (NP.≤-trans (NP.*-monoˡ-≤ M gt′) (m/n*n≤m (x + y) M)))
  where
  Q = x / M + y / M
  gt′ : Q + 2 ≤ (x + y) / M
  gt′ = NP.≤-trans (NP.≤-reflexive (NP.+-comm Q 2)) gt
  eq1 : x + y ≡ (x % M + y % M) + Q * M
  eq1 = trans (cong₂ _+_ (m≡m%n+[m/n]*n x M) (m≡m%n+[m/n]*n y M)) (lin (x % M) (y % M) (x / M) (y / M) M)
  lt : (x % M + y % M) + Q * M < (M + M) + Q * M
  lt = NP.+-monoˡ-< (Q * M) (NP.+-mono-< (m%n<n x M) (m%n<n y M))
  key : x + y < (Q + 2) * M
  key = NP.<-≤-trans (subst (_< (M + M) + Q * M) (sym eq1) lt) (NP.≤-reflexive (trans (NP.+-comm (M + M) (Q * M)) (sym (two Q M))))

------------------------------------------------------------------------
-- Cumulative rounding of a count vector to total N

private
  shuf : ∀ u v → u + v + 1 ≡ v + (u + 1)
  shuf = solve-∀

-- x ≤ M · ⌊x/M⌋ + M
div-ub : ∀ x M .{{_ : NonZero M}} → x ≤ M * (x / M) + M
div-ub x M = NP.≤-trans (NP.≤-reflexive (m≡m%n+[m/n]*n x M))
  (NP.≤-trans (NP.+-mono-≤ (NP.<⇒≤ (m%n<n x M)) (NP.≤-reflexive (NP.*-comm (x / M) M))) (NP.≤-reflexive (NP.+-comm M _)))

module Round (M N : ℕ) .{{_ : NonZero M}} where

  -- F t = ⌊N t / M⌋
  F : ℕ → ℕ
  F t = N * t / M

  F-mono : ∀ {x y} → x ≤ y → F x ≤ F y
  F-mono h = /-monoˡ-≤ M (NP.*-monoʳ-≤ N h)

  F-zero : F 0 ≡ 0
  F-zero = trans (cong (_/ M) (NP.*-zeroʳ N)) (0/n≡0 M)

  F-add : ∀ a s → F a + F s ≤ F (a + s)
  F-add a s = NP.≤-trans (div-super M (N * a) (N * s)) (NP.≤-reflexive (cong (_/ M) (sym (NP.*-distribˡ-+ N a s))))

  F-add′ : ∀ a s → F (a + s) ≤ F a + F s + 1
  F-add′ a s = NP.≤-trans (NP.≤-reflexive (cong (_/ M) (NP.*-distribˡ-+ N a s))) (div-sub M (N * a) (N * s))

  rnd : ∀ {d} → (Fin d → ℕ) → Fin d → ℕ
  rnd {suc d} m fz = F (sum m) ∸ F (sum (m ∘ fs))
  rnd {suc d} m (fs z) = rnd (m ∘ fs) z

  sum-rnd : ∀ {d} (m : Fin d → ℕ) → sum (rnd m) ≡ F (sum m)
  sum-rnd {zero} m = sym F-zero
  sum-rnd {suc d} m = trans (cong (F (sum m) ∸ F (sum (m ∘ fs)) +_) (sum-rnd (m ∘ fs)))
    (NP.m∸n+n≡m (F-mono (NP.m≤n+m (sum (m ∘ fs)) (m fz))))

  rnd-lo : ∀ {d} (m : Fin d → ℕ) z → F (m z) ≤ rnd m z
  rnd-lo {suc d} m fz = NP.m+n≤o⇒m≤o∸n (F (m fz)) (F-add (m fz) (sum (m ∘ fs)))
  rnd-lo {suc d} m (fs z) = rnd-lo (m ∘ fs) z

  rnd-hi : ∀ {d} (m : Fin d → ℕ) z → rnd m z ≤ F (m z) + 1
  rnd-hi {suc d} m fz = NP.m≤n+o⇒m∸n≤o (F (sum m)) (F (sum (m ∘ fs)))
    (NP.≤-trans (F-add′ (m fz) (sum (m ∘ fs))) (NP.≤-reflexive (shuf (F (m fz)) (F (sum (m ∘ fs))))))
  rnd-hi {suc d} m (fs z) = rnd-hi (m ∘ fs) z

  -- If the counts of m total M, the rounded vector totals N.
  rnd-total : ∀ {d} (m : Fin d → ℕ) → sum m ≡ M → sum (rnd m) ≡ N
  rnd-total m h = trans (sum-rnd m) (trans (cong (λ t → N * t / M) h) (m*n/n≡m N M))

  -- rnd m z is a lower approximation up to one unit: N · m z ≤ M · rnd m z + M.
  rnd-num : ∀ {d} (m : Fin d → ℕ) z → N * m z ≤ M * rnd m z + M
  rnd-num m z = NP.≤-trans (div-ub (N * m z) M) (NP.+-monoˡ-≤ M (NP.*-monoʳ-≤ M (rnd-lo m z)))

  -- the rounding keeps the support
  rnd-zero : ∀ {d} (m : Fin d → ℕ) z → m z ≡ 0 → rnd m z ≡ 0
  rnd-zero {suc d} m fz h = trans (cong (λ t → F t ∸ F (sum (m ∘ fs))) (cong (_+ sum (m ∘ fs)) h)) (NP.n∸n≡0 (F (sum (m ∘ fs))))
  rnd-zero {suc d} m (fs z) h = rnd-zero (m ∘ fs) z h
