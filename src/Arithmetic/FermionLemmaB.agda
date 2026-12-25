{-# OPTIONS --safe --without-K #-}
-- Lemma B of the C2 plan (fermionic-state-count-C2-reviewed.md §5–6), in cleared form.
-- For j ≥ 256, k = 4j, h = 256 j⁴ = k⁴ and m ≥ 1,
--
--     D*(m² h)  ≤  (2^(53312 j + 18) · D*(h))^m  ≤  (2^(15000 k + 2) · D*(h))^m,
--
-- where D*(H) = D(H+1, H) counts the states of energy ≤ H.
-- Proof: residue decomposition of an (m²h+1)-mode state into m tuples of N-mode states
-- (Arithmetic.ResidueTupleCount), the Chernoff bound over the tuples at the tilt of
-- Lemma 15 (Arithmetic.TiltTupleChernoff), Lemma 14 (Arithmetic.TiltWindow), the block
-- bound (Arithmetic.BlockProduct) and the exponent count of Arithmetic.LemmaBNat.
module Arithmetic.FermionLemmaB where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; _+_; _*_; _^_; _≤_; _<_)
open import Data.Nat.Properties
open import Data.Integer.Base as ℤ using (+_)
open import Data.Nat.Tactic.RingSolver as NR using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.FermionStateCount using (D)
open import Arithmetic.FermionModeMonotone using (Dstar; D-mono-n)
open import Arithmetic.FermionModeSaturation using (D-saturated)
open import Arithmetic.EnergyCounting using (numer)
open import Arithmetic.FermionAsymptoticUpper using (oddWeights)
open import Arithmetic.TupleChernoff using (tupleCount)
open import Arithmetic.ResidueTupleCount using (D≤tupleCount-gen)
open import Arithmetic.TiltTupleChernoff using (tuple-bound-tilt)
open import Arithmetic.TiltWindow using (module Window)
open import Arithmetic.TiltWindowNat using (hyp-at; tilt-ℕ; C-nat; cube-le)
open import Arithmetic.LemmaBNat using (lemma-B-nat)

-- Index bookkeeping, generic in the constants.
suc-H≤N*m : ∀ m' h N → suc (suc m' * h) ≤ N → suc (suc m' * (suc m' * h)) ≤ N * suc m'
suc-H≤N*m m' h N hN = ≤-trans (s≤s (≤-trans (≤-reflexive (e m' h)) (m≤n+m (suc m' * h * suc m') m')))
                        (*-monoˡ-≤ (suc m') hN)
  where e : ∀ m' h → suc m' * (suc m' * h) ≡ suc m' * h * suc m'
        e = solve-∀

private
  hg : ∀ j → 256 * (j * j * (j * j)) ≡ 16 * (j * j) * (16 * (j * j))
  hg = solve-∀

  t≡ : ∀ j K (hj : 256 ≤ j) → Window.t j K hj ≡ + 25600 ℤ.* (+ j ℤ.* + j ℤ.* + j)
  t≡ j K hj = refl

-- Lemma B, cleared form, exponent 53312 j + 18.
lemma-B : ∀ j m' → 256 ≤ j →
  Dstar (suc m' * (suc m' * (256 * (j * j * (j * j))))) ≤
    (2 ^ (53312 * j + 16 + 2) * Dstar (256 * (j * j * (j * j)))) ^ suc m'
lemma-B j m' hj = go
  where
  h g m K N : ℕ
  h = 256 * (j * j * (j * j))
  g = 16 * (j * j)
  m = suc m'
  K = suc (m * h)
  N = K + 32 * (j * j)

  0<j : 0 < j
  0<j = ≤-trans (s≤s z≤n) hj

  hN : suc (m * h) ≤ N
  hN = m≤m+n (suc (m * h)) (32 * (j * j))

  sat : D N h ≤ Dstar h
  sat = D-saturated (≤-trans (s≤s (m≤n*m h m)) hN)

  le : 53312 * (j * j * j) ≤ h
  le = cube-le 53312 256 j (≤-trans (≤ᵇ⇒≤ 53312 65536 tt) (*-monoʳ-≤ 256 hj))

  step : ∀ cnt → D (N * m) (m * (m * h)) ≤ cnt → cnt ≤ (2 ^ (53312 * j + 16 + 2) * D N h) ^ m →
    Dstar (m * (m * h)) ≤ (2 ^ (53312 * j + 16 + 2) * Dstar h) ^ m
  step cnt r c = ≤-trans (D-mono-n (m * (m * h)) (≤-trans (suc-H≤N*m m' h N hN) ≤-refl))
    (≤-trans r (≤-trans c (^-monoˡ-≤ m (*-monoʳ-≤ (2 ^ (53312 * j + 16 + 2)) sat))))

  cj : j * j * j ≡ j * (j * j)
  cj = cj′ j
    where cj′ : ∀ j → j * j * j ≡ j * (j * j)
          cj′ = solve-∀

  fin : ∀ L → L + 53312 * (j * j * j) ≡ h →
    ∀ p → p ≤ h → h ≤ p + 64 * (j * j) →
    3 * numer p h (oddWeights 0 N) * h ^ L ≤ 4 * (p ^ L * h ^ (N * N)) * D N h →
    Dstar (m * (m * h)) ≤ (2 ^ (53312 * j + 16 + 2) * Dstar h) ^ m
  fin L eL p p≤h h≤p w = step cnt D≤cnt cb
    where
    W = m * h + m' * g
    cnt = tupleCount m N W
    D≤cnt : D (N * m) (m * (m * h)) ≤ cnt
    D≤cnt = subst (λ z → D (N * suc m') (suc m' * (suc m' * z)) ≤ tupleCount (suc m') N (suc m' * z + m' * g))
              (sym (hg j)) (D≤tupleCount-gen N m' g)
    cb : cnt ≤ (2 ^ (53312 * j + 16 + 2) * D N h) ^ m
    cb = lemma-B-nat j m' N p L (numer p h (oddWeights 0 N)) (D N h) cnt 0<j p≤h h≤p w
           (subst (λ z → L + 53312 * z ≡ h) cj eL) (tuple-bound-tilt p h p≤h m N W)

  go′ : ∃ (λ L → 53312 * (j * j * j) + L ≡ h) →
    Dstar (m * (m * h)) ≤ (2 ^ (53312 * j + 16 + 2) * Dstar h) ^ m
  go′ (L , e) = fin′ (tilt-ℕ N L (D N h) h (64 * (j * j)) _ _ (Window.B≡h j K hj) (C-nat j)
                        (Window.window j K hj L (hyp-at j L _ _ _ (t≡ j K hj) refl refl hj eL)))
    where
    eL : L + 53312 * (j * j * j) ≡ 256 * (j * j * (j * j))
    eL = trans (+-comm L _) e
    fin′ : (∃ λ p → (p ≤ h) × (h ≤ p + 64 * (j * j)) ×
             (3 * numer p h (oddWeights 0 N) * h ^ L ≤ 4 * (p ^ L * h ^ (N * N)) * D N h)) →
           Dstar (m * (m * h)) ≤ (2 ^ (53312 * j + 16 + 2) * Dstar h) ^ m
    fin′ (p , p≤h , h≤p , w) = fin L eL p p≤h h≤p w

  go : Dstar (m * (m * h)) ≤ (2 ^ (53312 * j + 16 + 2) * Dstar h) ^ m
  go = go′ (m≤n⇒∃[o]m+o≡n le)

-- The exponent 53312 j + 18 is at most 15000 k + 2 with k = 4j.
expo-gen : ∀ a b c j → 1 ≤ j → a + b ≤ c → a * j + b + 2 ≤ c * j + 2
expo-gen a b c j 1≤j ab = +-monoˡ-≤ 2 (≤-trans step (*-monoˡ-≤ j ab))
  where
  b≤bj : b ≤ b * j
  b≤bj = ≤-trans (≤-reflexive (sym (*-identityʳ b))) (*-monoʳ-≤ b 1≤j)
  step : a * j + b ≤ (a + b) * j
  step = ≤-trans (+-monoʳ-≤ (a * j) b≤bj) (≤-reflexive (sym (*-distribʳ-+ j a b)))

-- Lemma B in the form of the report: D*(m² h) ≤ (2^(15000 k + 2) · D*(h))^m, k = 4j, h = k⁴.
lemma-B-report : ∀ j m' → 256 ≤ j →
  Dstar (suc m' * (suc m' * (256 * (j * j * (j * j))))) ≤
    (2 ^ (15000 * (4 * j) + 2) * Dstar (256 * (j * j * (j * j)))) ^ suc m'
lemma-B-report j m' hj = ≤-trans (lemma-B j m' hj)
  (^-monoˡ-≤ (suc m') (*-monoˡ-≤ (Dstar (256 * (j * j * (j * j))))
    (^-monoʳ-≤ 2 (≤-trans (expo-gen 53312 16 60000 j (≤-trans (s≤s z≤n) hj) (≤ᵇ⇒≤ 53328 60000 tt))
                          (≤-reflexive (cong (_+ 2) (e j)))))))
  where e : ∀ j → 60000 * j ≡ 15000 * (4 * j)
        e = solve-∀
