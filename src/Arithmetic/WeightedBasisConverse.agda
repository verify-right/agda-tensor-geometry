{-# OPTIONS --safe --without-K #-}
-- One-row exchanges are exactly the score comparisons with the replaced basis.
--
-- Let X be a basis with weights H and det X = p^(v_X)·u. For a row s with weight h_s and an index i, write
-- R = X[i := s] for the basis with row i replaced by s, and det R = D(X[i := s]) = p^(v_R)·r, p ∤ r. Then
--     score R ≤ score X   ⇔   h_s + v_X ≤ H i + v_R   ⇔   p^(h_s + v_X) ∣ p^(H i) · D(X[i := s]).
-- The right-hand divisibility is the entry (s, i) of `Arithmetic.WeightedBasisOptimal.Exchange`, so
-- `exchange-optimal` (all entries ⇒ global optimality) and this equivalence (global optimality ⇒ each
-- entry, taking the competitor R) together say: a basis is globally optimal iff no single-row exchange
-- improves its score.
module Arithmetic.WeightedBasisConverse where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Nat.Tactic.RingSolver as NS
open import Arithmetic.DeterminantBudget using (sumN)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.DeterminantValuation using (pw-+)
open import Arithmetic.WeightedBasisOptimal using (module Lemmas; exchange-optimal)
open import Arithmetic.WeightedBasis using (Exchange; replace)
import Function.Bundles
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open Lemmas using (val-le)

-- Weights with one entry replaced.
upd : ∀ {n} → (Fin n → ℕ) → Fin n → ℕ → Fin n → ℕ
upd {suc n} H fz h fz = h
upd {suc n} H fz h (fs k) = H (fs k)
upd {suc n} H (fs i) h fz = H fz
upd {suc n} H (fs i) h (fs k) = upd (λ j → H (fs j)) i h k

-- Σ upd H i h + H i = Σ H + h.
upd-sum : ∀ {n} (H : Fin n → ℕ) i h → sumN (upd H i h) + H i ≡ sumN H + h
upd-sum {suc n} H fz h = swap h (H fz) (sumN (λ k → H (fs k)))
  where
  swap : ∀ h a t → (h + t) + a ≡ (a + t) + h
  swap = NS.solve-∀
upd-sum {suc n} H (fs i) h =
  trans (NP.+-assoc (H fz) (sumN (upd (λ k → H (fs k)) i h)) (H (fs i)))
    (trans (cong (H fz +_) (upd-sum (λ k → H (fs k)) i h)) (sym (NP.+-assoc (H fz) (sumN (λ k → H (fs k))) h)))

private
  rearr₀ : ∀ a b c → (a ℤ.* b) ℤ.* c ≡ (b ℤ.* c) ℤ.* a
  rearr₀ = solve-∀

-- Valuation inequality ⇔ divisibility, for D = p^v·r with p ∤ r.
inequality⇔divides : ∀ {p} → Prime p → ∀ vR r → ¬ ℤ.+ p ∣ r → ∀ hs vX hi →
  (hs + vX ≤ hi + vR) ⇔ (pw p (hs + vX) ∣ pw p hi ℤ.* (pw p vR ℤ.* r))
inequality⇔divides {p} pp vR r nr hs vX hi = mk⇔ to from
  where
  merge : pw p hi ℤ.* (pw p vR ℤ.* r) ≡ pw p (hi + vR) ℤ.* r
  merge = trans (sym (ZP.*-assoc (pw p hi) (pw p vR) r)) (cong (ℤ._* r) (pw-+ p hi vR))
  to : hs + vX ≤ hi + vR → pw p (hs + vX) ∣ pw p hi ℤ.* (pw p vR ℤ.* r)
  to le with NP.m≤n⇒∃[o]m+o≡n le
  ... | o , eq = divides (pw p o ℤ.* r)
    (trans merge (trans (cong (λ e → pw p e ℤ.* r) (sym eq))
      (trans (cong (ℤ._* r) (sym (pw-+ p (hs + vX) o))) (rearr₀ (pw p (hs + vX)) (pw p o) r))))
  from : pw p (hs + vX) ∣ pw p hi ℤ.* (pw p vR ℤ.* r) → hs + vX ≤ hi + vR
  from d = val-le pp r nr (hs + vX) (hi + vR) (subst (pw p (hs + vX) ∣_) merge d)

-- The score of the replaced basis X[i := s] is at most the score of X exactly when the exchange inequality holds.
-- With S′ = Σ upd H i h and S = Σ H:  S′ + v_X ≤ S + v_R  ⇔  h + v_X ≤ H i + v_R,  since S′ + H i = S + h.
swap₃ : ∀ a b c → (a + b) + c ≡ (a + c) + b
swap₃ = NS.solve-∀

score⇔exchange : ∀ {n} (H : Fin n → ℕ) i h vX vR →
  (sumN (upd H i h) + vX ≤ sumN H + vR) ⇔ (h + vX ≤ H i + vR)
score⇔exchange H i h vX vR = mk⇔ to from
  where
  S′ = sumN (upd H i h)
  S = sumN H
  e : S′ + H i ≡ S + h
  e = upd-sum H i h
  lhs : (S′ + vX) + H i ≡ S + (h + vX)
  lhs = trans (swap₃ S′ vX (H i)) (trans (cong (_+ vX) e) (NP.+-assoc S h vX))
  rhs : (S + vR) + H i ≡ S + (H i + vR)
  rhs = trans (NP.+-assoc S vR (H i)) (cong (S +_) (NP.+-comm vR (H i)))
  to : S′ + vX ≤ S + vR → h + vX ≤ H i + vR
  to le = NP.+-cancelˡ-≤ S _ _ (subst₂ _≤_ lhs rhs (NP.+-monoˡ-≤ (H i) le))
  from : h + vX ≤ H i + vR → S′ + vX ≤ S + vR
  from le = NP.+-cancelʳ-≤ (H i) _ _ (subst₂ _≤_ (sym lhs) (sym rhs) (NP.+-monoʳ-≤ S le))

-- A basis none of whose single-row replacements improves the score is globally optimal.
-- (Conversely, taking the competitor X[i := s] in `exchange-optimal`'s conclusion gives each single-row inequality.)
one-row-optimal : ∀ {m p} → Prime p → (X C : Matrix (suc m) (suc m)) (HX HC : Fin (suc m) → ℕ) →
  ∀ vX u vC w → det X ≡ pw p vX ℤ.* u → ¬ ℤ.+ p ∣ u → det C ≡ pw p vC ℤ.* w → ¬ ℤ.+ p ∣ w →
  (∀ a i → replace X i (C a) ≡ ℤ.+ 0 ⊎
     Σ ℕ λ vR → Σ ℤ λ r → replace X i (C a) ≡ pw p vR ℤ.* r × ¬ ℤ.+ p ∣ r ×
       sumN (upd HX i (HC a)) + vX ≤ sumN HX + vR) →
  sumN HC + vX ≤ sumN HX + vC
one-row-optimal {p = p} pp X C HX HC vX u vC w dX nu dC nw step =
  exchange-optimal pp X C HX HC vX u vC w dX nu dC nw ex
  where
  ex : Exchange p X C HX HC vX
  ex a i with step a i
  ... | inj₁ z = inj₁ z
  ... | inj₂ (vR , r , eq , nr , le) = inj₂ (subst (λ t → pw p (HC a + vX) ∣ pw p (HX i) ℤ.* t) (sym eq)
      (Function.Bundles.Equivalence.to (inequality⇔divides pp vR r nr (HC a) vX (HX i))
        (Function.Bundles.Equivalence.to (score⇔exchange HX i (HC a) vX vR) le)))
