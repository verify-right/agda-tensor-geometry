{-# OPTIONS --safe --without-K #-}
-- The Bruhat order compares pairings and distances of complete flags.
--
-- Two complete flags in a space of dimension n have a rank table R i j = dim (Fᵢ ∩ Gⱼ), which is the table of a
-- permutation (`Lattice.FlagTableRealization`, `Lattice.PermutationTable`), and
-- `Lattice.TableBruhat.table-criterion` says: u ≤B v in the Bruhat order exactly when the table of v is entrywise at
-- most the table of u. Complete flag tables all have the same margins, R i 0 + i ≡ n and R 0 j + j ≡ n, so
-- `Lattice.PairingMonotone.pair-monotone` applies to any two of them:
--     u ≤B v  ⇒  pair(table v) ≤ pair(table u)                                 (`bruhat-pair`)
-- for nondecreasing grades, and hence, for any squared distance of the polarized shape C(margins) − 2·pair
-- (`Lattice.Polarization.polarization`),
--     u ≤B v  ⇒  d²(u) ≤ d²(v)                                                 (`bruhat-distance`):
-- going up in the Bruhat order moves the two flags apart, and the relative position u = e (equal flags) is the closest.
-- This is the numerical half of the relative-position calculus: it compares tables, and says nothing about which
-- geometric configurations realize them.
-- Reference: A. Björner, F. Brenti, Combinatorics of Coxeter Groups, GTM 231, Theorem 2.1.5 (the tableau criterion,
-- as used in `Lattice.BruhatCriterion`); Hardy–Littlewood–Pólya, Inequalities, Theorem 368.
module Lattice.BruhatPairing where

open import Data.Nat.Base as ℕ using (ℕ; _≤_)
open import Data.Nat.Properties as NP using (+-cancelʳ-≡; ≤-trans; ≰⇒>; <⇒≤; _≤?_)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Lattice.PermutationTable using (Table; module Table)
open import Lattice.PairingMonotone using (pair; pair-monotone; Δ)

module _ {n : ℕ} {R R′ : ℕ → ℕ → ℕ} (T : Table n R) (T′ : Table n R′)
  -- the tables vanish outside the flag range (true for the counting tables of two complete flags)
  (zr : ∀ i j → n ≤ i → R i j ≡ 0) (zc : ∀ i j → n ≤ j → R i j ≡ 0)
  (zr′ : ∀ i j → n ≤ i → R′ i j ≡ 0) (zc′ : ∀ i j → n ≤ j → R′ i j ≡ 0)
  (γ δ : ℕ → ℤ) (hγ : ∀ i → 0ℤ ≤ᶻ Δ γ i) (hδ : ∀ j → 0ℤ ≤ᶻ Δ δ j) where

  private
    a b : ℕ → ℕ → ℤ
    a i j = + R i j
    b i j = + R′ i j

    -- Complete flag tables have equal margins.
    margin-row : ∀ i → i ≤ n → R i 0 ≡ R′ i 0
    margin-row i p = +-cancelʳ-≡ i (R i 0) (R′ i 0) (trans (Table.left T i p) (sym (Table.left T′ i p)))

    margin-col : ∀ j → j ≤ n → R 0 j ≡ R′ 0 j
    margin-col j p = +-cancelʳ-≡ j (R 0 j) (R′ 0 j) (trans (Table.top T j p) (sym (Table.top T′ j p)))

    row-eq : ∀ i → a i 0 ≡ b i 0
    row-eq i = go (i ≤? n)
      where
      go : Dec (i ≤ n) → a i 0 ≡ b i 0
      go (yes p) = cong +_ (margin-row i p)
      go (no np) = cong +_ (trans (zr i 0 (<⇒≤ (≰⇒> np))) (sym (zr′ i 0 (<⇒≤ (≰⇒> np)))))

    col-eq : ∀ j → a 0 j ≡ b 0 j
    col-eq j = go (j ≤? n)
      where
      go : Dec (j ≤ n) → a 0 j ≡ b 0 j
      go (yes p) = cong +_ (margin-col j p)
      go (no np) = cong +_ (trans (zc 0 j (<⇒≤ (≰⇒> np))) (sym (zc′ 0 j (<⇒≤ (≰⇒> np)))))

    far-row : ∀ j → a n j ≡ b n j
    far-row j = cong +_ (trans (zr n j NP.≤-refl) (sym (zr′ n j NP.≤-refl)))

    far-col : ∀ i → a i n ≡ b i n
    far-col i = cong +_ (trans (zc i n NP.≤-refl) (sym (zc′ i n NP.≤-refl)))

    -- The entrywise comparison extends past the flag range, where both tables vanish.
    everywhere : (∀ i j → i ≤ n → j ≤ n → R′ i j ≤ R i j) → ∀ i j → b i j ≤ᶻ a i j
    everywhere h i j = go (i ≤? n) (j ≤? n)
      where
      zero-both : ∀ {x y} → x ≡ 0 → y ≡ 0 → + x ≤ᶻ + y
      zero-both ex ey = ZP.≤-reflexive (cong +_ (trans ex (sym ey)))
      go : Dec (i ≤ n) → Dec (j ≤ n) → b i j ≤ᶻ a i j
      go (yes p) (yes q) = ℤ.+≤+ (h i j p q)
      go (no np) _ = zero-both (zr′ i j (<⇒≤ (≰⇒> np))) (zr i j (<⇒≤ (≰⇒> np)))
      go _ (no nq) = zero-both (zc′ i j (<⇒≤ (≰⇒> nq))) (zc i j (<⇒≤ (≰⇒> nq)))

  -- The Bruhat comparison of tables (`Lattice.TableBruhat.table-criterion`) compares pairings.
  bruhat-pair : (∀ i j → i ≤ n → j ≤ n → R′ i j ≤ R i j) → pair n n γ δ b ≤ᶻ pair n n γ δ a
  bruhat-pair h = pair-monotone n n γ δ a b col-eq row-eq far-row far-col hγ hδ (everywhere h)

  -- and reverses distances of the polarized shape C(margins) − 2·pair.
  bruhat-distance : (C : ℤ) → (∀ i j → i ≤ n → j ≤ n → R′ i j ≤ R i j) →
    C - (+ 2) * pair n n γ δ a ≤ᶻ C - (+ 2) * pair n n γ δ b
  bruhat-distance C h = ZP.+-monoʳ-≤ C (ZP.neg-mono-≤
    (ZP.≤-trans (ZP.≤-reflexive (comm (+ 2) (pair n n γ δ b)))
      (ZP.≤-trans (ZP.*-monoʳ-≤-nonNeg (+ 2) (bruhat-pair h)) (ZP.≤-reflexive (comm (pair n n γ δ a) (+ 2))))))
    where comm : ∀ x y → x * y ≡ y * x
          comm = solve-∀
