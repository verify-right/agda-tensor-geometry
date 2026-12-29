{-# OPTIONS --safe --without-K #-}
-- The p-adic instance of `Arithmetic.MinorScoreConcave`.
--
-- For a prime p, take pw w = p^w and v the p-adic valuation, extended by v 0 = 0
-- (`NumberTheory.IntegerValuation`). The valuation laws needed by `Arithmetic.PrefixValuationBound` hold, as do
-- multiplicativity (`valuation-mul`, p prime) and v(p^w) = w. Hence, for integer column scores x with
-- x_j = M − e_j, the maximal k-minor scores D_k (when attained for k ≤ N ≤ min(m, n)) satisfy
--     D_k + D_{k+2} ≤ 2·D_{k+1}  for k + 2 ≤ N,
-- and the local profile l_k = D_{k+1} − D_k is nonincreasing on 0 ≤ k < N (`profile-nonincreasing`). Any
-- integer scores can be written in this form (`Arithmetic.ColumnScoreShift`).
-- This removes the decreasing-profile hypothesis of `Arithmetic.HingeComparison.hinge-compare` for the profile
-- of `Arithmetic.PrefixMatrixBound`.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.PrimeMinorScoreConcave (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; _-_; _^_; ≢-nonZero)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣-refl; ∣⇒∣ᵤ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
import NumberTheory.IntegerValuation q as IV
open import NumberTheory.Valuation q using (p)
import Arithmetic.MinorScoreConcave as MS

pw : ℕ → ℤ
pw w = (+ p) ^ w

vD : ∀ n → Dec (n ≡ + 0) → ℕ
vD n (yes _) = 0
vD n (no nz) = IV.valuation n {{≢-nonZero nz}}

v : ℤ → ℕ
v n = vD n (n ZP.≟ + 0)

v-nz : ∀ {n} (nz : n ≢ + 0) → v n ≡ IV.valuation n {{≢-nonZero nz}}
v-nz {n} nz = go (n ZP.≟ + 0)
  where
  go : (d : Dec (n ≡ + 0)) → vD n d ≡ IV.valuation n {{≢-nonZero nz}}
  go (yes z) = ⊥-elim (nz z)
  go (no _) = refl

pw-add : ∀ a b → pw (a + b) ≡ pw a ℤ.* pw b
pw-add a b = ZP.^-distribˡ-+-* (+ p) a b

pw-zero : pw 0 ≡ + 1
pw-zero = refl

pw-nz : ∀ w → pw w ≢ + 0
pw-nz w z = ℕ.≢-nonZero⁻¹ (p ℕ.^ w) {{NP.m^n≢0 p w}} (ZP.+-injective (trans (sym (IV.pos-^ w)) z))

pw-div : ∀ {w w′} → w ℕ.≤ w′ → pw w ∣ pw w′
pw-div {w} {w′} w≤w′ = divides ((+ p) ^ (w′ ℕ.∸ w))
  (trans (cong ((+ p) ^_) (sym (NP.m+[n∸m]≡n w≤w′)))
    (trans (ZP.^-distribˡ-+-* (+ p) w (w′ ℕ.∸ w)) (ZP.*-comm (pw w) ((+ p) ^ (w′ ℕ.∸ w)))))

zero-div : ∀ d → d ∣ + 0
zero-div d = divides (+ 0) (sym (ZP.*-zeroˡ d))

vdiv : ∀ n → pw (v n) ∣ n
vdiv n = go (n ZP.≟ + 0)
  where
  go : (d : Dec (n ≡ + 0)) → pw (vD n d) ∣ n
  go (yes z) = subst (pw 0 ∣_) (sym z) (zero-div (pw 0))
  go (no nz) = Equivalence.from (IV.divides⇔ n {{≢-nonZero nz}} _) NP.≤-refl

vmax : ∀ {n w} → n ≢ + 0 → pw w ∣ n → w ℕ.≤ v n
vmax {n} {w} nz h = subst (w ℕ.≤_) (sym (v-nz nz)) (Equivalence.to (IV.divides⇔ n {{≢-nonZero nz}} w) h)

v-mul : ∀ {a b} → a ≢ + 0 → b ≢ + 0 → v (a ℤ.* b) ≡ v a + v b
v-mul {a} {b} na nb = trans (v-nz nab) (trans (IV.valuation-mul pp a b {{≢-nonZero na}} {{≢-nonZero nb}})
  (sym (cong₂′ (v-nz na) (v-nz nb))))
  where
  nab : a ℤ.* b ≢ + 0
  nab z with ZP.i*j≡0⇒i≡0∨j≡0 a {b} z
  ... | inj₁ za = na za
  ... | inj₂ zb = nb zb
  cong₂′ : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x + y ≡ x′ + y′
  cong₂′ refl refl = refl

v-pw : ∀ w → v (pw w) ≡ w
v-pw w = trans (v-nz (pw-nz w)) (NP.≤-antisym upper lower)
  where
  nzw = ≢-nonZero (pw-nz w)
  lower : w ℕ.≤ IV.valuation (pw w) {{nzw}}
  lower = Equivalence.to (IV.divides⇔ (pw w) {{nzw}} w) ∣-refl
  upper : IV.valuation (pw w) {{nzw}} ℕ.≤ w
  vw = IV.valuation (pw w) {{nzw}}
  dv : p ℕ.^ vw ND.∣ p ℕ.^ w
  dv = subst₂ ND._∣_ (cong ℤ.∣_∣ (IV.pos-^ vw)) (cong ℤ.∣_∣ (IV.pos-^ w))
    (∣⇒∣ᵤ (Equivalence.from (IV.divides⇔ (pw w) {{nzw}} vw) NP.≤-refl))
  upper = NP.≮⇒≥ λ w<val → NP.<⇒≱ (NP.^-monoʳ-< p (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)) w<val) (ND.∣⇒≤ {{NP.m^n≢0 p w}} dv)

------------------------------------------------------------------------
-- The local profile

open import Data.Integer.Base using (_≤_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)

private
  lin : ∀ a b c → a ℤ.+ c ≤ b ℤ.+ b → c - b ≤ b - a
  lin a b c h = subst₂ _≤_ (l a b c) (r a b) (ZP.+-monoˡ-≤ (ℤ.- a ℤ.- b) h)
    where
    l : ∀ a b c → (a ℤ.+ c) ℤ.+ (ℤ.- a ℤ.- b) ≡ c - b
    l = solve-∀
    r : ∀ a b → (b ℤ.+ b) ℤ.+ (ℤ.- a ℤ.- b) ≡ b - a
    r = solve-∀

module Profile {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) (M : ℤ) (e : Fin n → ℕ) (ex : ∀ j → x j ≡ M - + e j)
  (N : ℕ) (N≤m : N ℕ.≤ m) (N≤n : N ℕ.≤ n) (D : ℕ → ℤ) where
  open MS pw v pw-div vdiv vmax pw-nz pw-zero pw-add v-pw v-mul A x M e ex using (IsMax; concave)

  -- If D_k is the maximal k-minor score for k ≤ N, the profile D_{k+1} − D_k is nonincreasing.
  module _ (mx : ∀ k → k ℕ.≤ N → IsMax k (D k)) where

    step : ∀ j → suc (suc j) ℕ.≤ N → D (suc (suc j)) - D (suc j) ≤ D (suc j) - D j
    step j s2 = lin (D j) (D (suc j)) (D (suc (suc j)))
      (concave (NP.≤-trans s2 N≤m) (NP.≤-trans s2 N≤n)
        (mx j (NP.≤-trans (NP.n≤1+n _) (NP.≤-trans (NP.n≤1+n _) s2))) (mx (suc j) (NP.≤-trans (NP.n≤1+n _) s2)) (mx (suc (suc j)) s2))

    chain : ∀ i d → suc (i + d) ℕ.≤ N → D (suc (i + d)) - D (i + d) ≤ D (suc i) - D i
    chain i zero le = subst (λ t → D (suc t) - D t ≤ D (suc i) - D i) (sym (NP.+-identityʳ i)) ZP.≤-refl
    chain i (suc d) le = ZP.≤-trans
      (subst (λ t → D (suc t) - D t ≤ D (suc (i + d)) - D (i + d)) (sym (NP.+-suc i d)) (step (i + d) (subst (λ t → suc t ℕ.≤ N) (NP.+-suc i d) le)))
      (chain i d (NP.≤-trans (NP.n≤1+n _) (subst (λ t → suc t ℕ.≤ N) (NP.+-suc i d) le)))

    profile-nonincreasing : ∀ {i j} → i ℕ.≤ j → suc j ℕ.≤ N → D (suc j) - D j ≤ D (suc i) - D i
    profile-nonincreasing {i} i≤j sj with NP.m≤n⇒∃[o]m+o≡n i≤j
    ... | d , refl = chain i d sj

v1 : v (+ 1) ≡ 0
v1 = trans (cong v (sym pw-zero)) (v-pw 0)
