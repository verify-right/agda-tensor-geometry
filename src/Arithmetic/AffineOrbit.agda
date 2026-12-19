{-# OPTIONS --safe --without-K #-}
-- Orbits of the affine map of a permutation cycle, and when they are bounded.
--
-- `Arithmetic.AffineCycle` treats the fixed points of the affine map
--     (T x) p = x (next p) + u p
-- of a single cycle 0 → 1 → … → m → 0, and proves that a fixed point exists exactly when the cycle sum
-- S = u 0 + … + u m vanishes. This module iterates the map.
--   * `iter-formula`: after k steps the p-th coordinate is x (nextⁱ k p) + Σ_{j<k} u (nextⁱ j p): the orbit reads
--     the starting vector along the cycle and accumulates the u it passes.
--   * `nextⁱ-return`: after m+1 steps every index is back, and `rotate`: the cycle sum does not depend on where the
--     walk starts — rotation invariance, the fact behind reading Newton slopes as cycle averages.
--   * `return`: T^{m+1} x = x + S on the cycle. Hence
--       S = 0  ⇒  T^{m+1} x = x, so every orbit is periodic, with period dividing m+1   (`periodic`);
--       S ≠ 0  ⇒  the iterates T^{k(m+1)} x are pairwise distinct, so every orbit is infinite and drifts by k·S
--                 (`drift`, `orbit-injective`).
-- So orbits are bounded exactly when the obstruction of `Arithmetic.AffineCycle` vanishes, which is also exactly when
-- a fixed point exists. The statements are about one cycle; a general permutation is a disjoint union of cycles, and
-- its obstructions are the family of cycle sums (not formalized here).
-- Reference: C. Cornut, "Mazur's Inequality and Laffaille's Theorem", the finite apartment model (affine maps
-- x ↦ Px + v − w with P a permutation matrix).
module Arithmetic.AffineOrbit where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; -_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; _≢_)
open import Lattice.PairingMonotone using (Σ<)
open import Arithmetic.AffineCycle using (next; next-suc; next-end)

private
  -- Bounded congruence for Σ<.
  Σ<-cong-< : ∀ n {f g : ℕ → ℤ} → (∀ i → i < n → f i ≡ g i) → Σ< n f ≡ Σ< n g
  Σ<-cong-< zero h = PE.refl
  Σ<-cong-< (suc n) h = PE.cong₂ _+_ (Σ<-cong-< n (λ i lt → h i (NP.m<n⇒m<1+n lt))) (h n (NP.n<1+n n))

  cancelˡ : ∀ a b c → a + b ≡ a + c → b ≡ c
  cancelˡ a b c e = PE.trans (PE.sym (r a b)) (PE.trans (PE.cong (λ t → - a + t) e) (r a c))
    where r : ∀ a x → - a + (a + x) ≡ x
          r = solve-∀

  cancelʳ : ∀ a b c → a + c ≡ b + c → a ≡ b
  cancelʳ a b c e = PE.trans (PE.sym (r a c)) (PE.trans (PE.cong (λ t → t - c) e) (r b c))
    where r : ∀ a c → (a + c) - c ≡ a
          r = solve-∀

  -- Shifting the summand by one: Σ_{j<N} g (j+1) + g 0 = Σ_{j<N} g j + g N.
  shift-sum : ∀ N (g : ℕ → ℤ) → Σ< N (λ j → g (suc j)) + g 0 ≡ Σ< N g + g N
  shift-sum zero g = r (g 0)
    where r : ∀ a → 0ℤ + a ≡ 0ℤ + a
          r _ = PE.refl
  shift-sum (suc N) g = PE.trans (assoc (Σ< N (λ j → g (suc j))) (g (suc N)) (g 0))
    (PE.cong (_+ g (suc N)) (shift-sum N g))
    where assoc : ∀ a b c → (a + b) + c ≡ (a + c) + b
          assoc = solve-∀

module _ (m : ℕ) (u : ℕ → ℤ) where

  -- The cycle sum.
  S : ℤ
  S = Σ< (suc m) u

  -- Walking j steps along the cycle.
  nextⁱ : ℕ → ℕ → ℕ
  nextⁱ zero p = p
  nextⁱ (suc j) p = next m (nextⁱ j p)

  nextⁱ-+ : ∀ a b p → nextⁱ (a +ₙ b) p ≡ nextⁱ a (nextⁱ b p)
  nextⁱ-+ zero b p = PE.refl
  nextⁱ-+ (suc a) b p = PE.cong (next m) (nextⁱ-+ a b p)

  nextⁱ-suc : ∀ j q → nextⁱ j (next m q) ≡ next m (nextⁱ j q)
  nextⁱ-suc zero q = PE.refl
  nextⁱ-suc (suc j) q = PE.cong (next m) (nextⁱ-suc j q)

  -- Inside the range the walk just adds.
  nextⁱ-inrange : ∀ j p → p +ₙ j ≤ m → nextⁱ j p ≡ p +ₙ j
  nextⁱ-inrange zero p le = PE.sym (NP.+-identityʳ p)
  nextⁱ-inrange (suc j) p le =
    PE.trans (PE.cong (next m) (nextⁱ-inrange j p le′)) (PE.trans (next-suc m (p +ₙ j) ne) (PE.sym (NP.+-suc p j)))
    where
    le′ : p +ₙ j ≤ m
    le′ = NP.≤-trans (NP.+-monoʳ-≤ p (NP.n≤1+n j)) le
    ne : ¬ (p +ₙ j ≡ m)
    ne e = NP.1+n≰n (NP.≤-trans (NP.≤-reflexive (PE.trans (PE.cong suc (PE.sym e)) (PE.sym (NP.+-suc p j)))) le)

  -- One lap returns every index to itself.
  nextⁱ-return : ∀ p → p ≤ m → nextⁱ (suc m) p ≡ p
  nextⁱ-return p le = PE.trans (PE.cong (λ k → nextⁱ k p) (PE.sym split))
    (PE.trans (nextⁱ-+ p (suc (m ℕ.∸ p)) p)
      (PE.trans (PE.cong (nextⁱ p) wrap) (PE.trans (nextⁱ-inrange p 0 (NP.≤-trans (NP.≤-reflexive (NP.+-identityˡ p)) le)) (NP.+-identityˡ p))))
    where
    split : p +ₙ suc (m ℕ.∸ p) ≡ suc m
    split = PE.trans (NP.+-suc p (m ℕ.∸ p)) (PE.cong suc (NP.m+[n∸m]≡n le))
    wrap : nextⁱ (suc (m ℕ.∸ p)) p ≡ 0
    wrap = PE.trans (PE.cong (next m) (nextⁱ-inrange (m ℕ.∸ p) p (NP.≤-reflexive (NP.m+[n∸m]≡n le))))
      (PE.trans (PE.cong (next m) (NP.m+[n∸m]≡n le)) (next-end m))

  -- Rotation invariance of the cycle sum.
  rotate : ∀ p → p ≤ m → Σ< (suc m) (λ j → u (nextⁱ j p)) ≡ S
  rotate zero le = Σ<-cong-< (suc m) (λ i lt → PE.cong u (nextⁱ-inrange i 0 (NP.≤-trans (NP.≤-reflexive (PE.trans (NP.+-identityˡ i) PE.refl)) (NP.≤-pred lt))))
  rotate (suc p) le = PE.trans step (rotate p (NP.<⇒≤ le))
    where
    g : ℕ → ℤ
    g j = u (nextⁱ j p)
    at-next : ∀ j → u (nextⁱ j (suc p)) ≡ g (suc j)
    at-next j = PE.trans (PE.cong (λ q → u (nextⁱ j q)) (PE.sym (next-suc m p (λ e → NP.1+n≰n (NP.≤-trans le (NP.≤-reflexive (PE.sym e)))))))
      (PE.cong u (nextⁱ-suc j p))
    ends : g (suc m) ≡ g 0
    ends = PE.cong u (nextⁱ-return p (NP.<⇒≤ le))
    step : Σ< (suc m) (λ j → u (nextⁱ j (suc p))) ≡ Σ< (suc m) g
    step = PE.trans (Σ<-cong-< (suc m) (λ i _ → at-next i))
      (cancelʳ _ _ (g 0) (PE.trans (shift-sum (suc m) g) (PE.cong (λ t → Σ< (suc m) g + t) ends)))

  -- The affine map and its iterates.
  T : (ℕ → ℤ) → (ℕ → ℤ)
  T x p = x (next m p) + u p

  iter : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  iter zero x = x
  iter (suc k) x = T (iter k x)

  -- After k steps: read along the cycle and accumulate.
  iter-formula : ∀ k x p → iter k x p ≡ x (nextⁱ k p) + Σ< k (λ j → u (nextⁱ j p))
  iter-formula zero x p = PE.sym (zeroʳ (x p))
    where zeroʳ : ∀ a → a + 0ℤ ≡ a
          zeroʳ = solve-∀
  iter-formula (suc k) x p = PE.trans (PE.cong (_+ u p) (iter-formula k x (next m p)))
    (PE.trans (assoc (x (nextⁱ k (next m p))) (Σ< k (λ j → u (nextⁱ j (next m p)))) (u p))
      (PE.cong₂ _+_ (PE.cong x (nextⁱ-suc k p))
        (PE.trans (PE.cong (_+ u p) (Σ<-cong-< k {f = λ i → u (nextⁱ i (next m p))} {g = λ i → u (nextⁱ (suc i) p)} (λ i _ → PE.cong u (nextⁱ-suc i p)))) (shift-sum k (λ j → u (nextⁱ j p))))))
    where assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
          assoc = solve-∀

  -- One lap shifts every coordinate by the cycle sum.
  return : ∀ x p → p ≤ m → iter (suc m) x p ≡ x p + S
  return x p le = PE.trans (iter-formula (suc m) x p) (PE.cong₂ _+_ (PE.cong x (nextⁱ-return p le)) (rotate p le))

  -- S = 0: every orbit is periodic with period dividing m+1.
  periodic : S ≡ 0ℤ → ∀ x p → p ≤ m → iter (suc m) x p ≡ x p
  periodic z x p le = PE.trans (return x p le) (PE.trans (PE.cong (λ t → x p + t) z) (zeroʳ (x p)))
    where zeroʳ : ∀ a → a + 0ℤ ≡ a
          zeroʳ = solve-∀

  -- k laps shift by k·S.
  drift : ∀ k x p → p ≤ m → iter (k *ₙ suc m) x p ≡ x p + (+ k) * S
  drift zero x p le = PE.sym (zero* (x p) S)
    where zero* : ∀ a s → a + (+ 0) * s ≡ a
          zero* = solve-∀
  drift (suc k) x p le = PE.trans (PE.cong (λ y → y p) (iter-compose (suc m) (k *ₙ suc m) x))
    (PE.trans (return (iter (k *ₙ suc m) x) p le)
      (PE.trans (PE.cong (_+ S) (drift k x p le))
        (PE.trans (assoc (x p) ((+ k) * S) S) (PE.cong (λ t → x p + t) (PE.sym (expand k S))))))
    where
    iter-compose : ∀ a b x → iter (a +ₙ b) x ≡ iter a (iter b x)
    iter-compose zero b x = PE.refl
    iter-compose (suc a) b x = PE.cong T (iter-compose a b x)
    assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
    assoc = solve-∀
    expand : ∀ k s → (+ suc k) * s ≡ (+ k) * s + s
    expand k s = PE.trans (PE.cong (λ t → (+ t) * s) (PE.sym (NP.+-comm k 1))) (PE.trans (PE.cong (_* s) (PE.sym (ZP.pos-+ k 1))) (PE.trans (ZP.*-distribʳ-+ s (+ k) (+ 1)) (PE.cong (λ t → (+ k) * s + t) (ZP.*-identityˡ s))))

  -- S ≠ 0: the laps are pairwise distinct, so the orbit is infinite.
  orbit-injective : ¬ (S ≡ 0ℤ) → ∀ x p → p ≤ m → ∀ k l →
    iter (k *ₙ suc m) x p ≡ iter (l *ₙ suc m) x p → k ≡ l
  orbit-injective nz x p le k l e = ZP.+-injective
    (ZP.*-cancelʳ-≡ (+ k) (+ l) S {{ℤ.≢-nonZero nz}}
      (cancelˡ (x p) _ _ (PE.trans (PE.sym (drift k x p le)) (PE.trans e (drift l x p le)))))
