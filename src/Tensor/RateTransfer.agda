{-# OPTIONS --safe --without-K #-}
-- Modulus-free rate transfer from finite certificates (the cleared core of Thm 2.2).
--
-- Problem.  Let F be an admissible functional (`Tensor.AdmissibleFunctional`) and let
-- T be a tensor.  A rate statement  F̃(T) ≤ y  says "F_n(T^⊗n) ≤ (y+ε)^n for large n",
-- which is usually proved by Fekete's lemma or a convergence modulus.  Here the
-- statement is replaced by a ∀∃-free inequality between natural numbers.
--
-- Setting.  Write Bₙ for the n-th power of T, as an element of `Pow (k n)`.  A
-- *certificate family* with parameters (D, N, y) assigns to every n ≥ N a
-- decomposition  Bₙ ≈ Σᵢ αᵢ • Cᵢ  (αᵢ ≠ 0) with p(n) ≤ (n+1)^D terms and
-- F Cᵢ ≤ yⁿ for every term (typically Cᵢ = Sᵢ^⊗n with Sᵢ in a class where the rate is
-- at most y).  The decompositions are data; nothing here says that they exist.
--
-- Results.
--  * `F-bound`:  F Bₙ ≤ p(n)·yⁿ.
--  * `power-bound`:  F(Bₙ^⊗m) ≤ (p(n)·yⁿ)^m for all m (from `Tensor.CertificateTransfer`).
--  * `rate-comparison`:  if r^n ≤ F Bₙ for all n ≥ N' (r is a rate lower bound for F
--    along T), then r ≤ y.  This is `Arithmetic.OverheadElim.overhead-elim-bounded`:
--    the polynomial overhead (n+1)^D disappears, with no roots, limits or moduli.
--
-- Not assumed: Noetherianity, uniformity of D in the rank, any Fekete argument.  Not
-- proved: existence of the certificates, and the double-blocking step that derives the
-- per-term bound F Cᵢ ≤ yⁿ from a rate bound on the factors Sᵢ at a different block
-- length ℓᵢ.  That step needs permuting n-blocks and uses (iii); it is not part of this
-- module (see the corrected proof in the review report §C.4, source Chen–Yuan
-- arXiv:2611.28474v2 for the analogous overhead absorption).  The Sym^n term count
-- p(n) ≤ C(d+n−1, n) via `Arithmetic.SlotCount.slots≡choose` is a bound on `length`
-- supplied by the client, because it concerns the span dimension, not F.
--
-- Interface for reuse: `Certificates` takes only the term-count and per-term hypotheses;
-- clients with another source of overhead bound (e.g. CY-11) instantiate `P` and `D`.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.RateTransfer (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.CertificateTransfer A
open import Arithmetic.OverheadElim using (overhead-elim-bounded)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _^_)
open import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (z≤n)
open import Data.Nat.Properties using (_≤?_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (sym; trans)

------------------------------------------------------------------------
-- A certified combination bounds F itself

dec-bound : ∀ {k} {B : Pow k} {x} → Dec B x → F B ≤ x
dec-bound (term α C nz e) = ≤-reflexive (trans (F-cong e) (scale α C nz))
dec-bound (plus e d₁ d₂) =
  ≤-trans (≤-reflexive (F-cong e)) (≤-trans (add _ _) (+-mono-≤ (dec-bound d₁) (dec-bound d₂)))

-- With every term bounded by w, the mass is at most (number of terms) * w.
mass-bound : ∀ {k} (w : ℕ) (t : Term k) (ts : List (Term k)) →
  F (Term.factor t) ≤ w → All (λ u → F (Term.factor u) ≤ w) ts →
  mass t ts ≤ suc (length ts) * w
mass-bound w t [] ft [] = ≤-trans ft (≤-reflexive (sym (+-identityʳ w)))
mass-bound w t (u ∷ us) ft (fu ∷ fus) = +-mono-≤ ft (mass-bound w u us fu fus)

------------------------------------------------------------------------
-- Certificate families

-- Parameters: D (degree of the term count), N (start), y (target rate), and for each n a
-- block tensor B n.  For n ≥ N: a decomposition with p(n) = 1 + length ts ≤ (n+1)^D
-- terms, each of F-value at most yⁿ.
record Certificates {K : ℕ → ℕ} (B : ∀ n → Pow (K n)) (D N y : ℕ) : Set where
  field
    first : ∀ n → N ≤ n → Term (K n)
    rest  : ∀ n → N ≤ n → List (Term (K n))
    equation : ∀ n (h : N ≤ n) → B n ≈ combine (first n h) (rest n h)
    first-bound : ∀ n (h : N ≤ n) → F (Term.factor (first n h)) ≤ y ^ n
    rest-bound  : ∀ n (h : N ≤ n) → All (λ u → F (Term.factor u) ≤ y ^ n) (rest n h)
    count : ∀ n (h : N ≤ n) → suc (length (rest n h)) ≤ suc n ^ D

module _ {K : ℕ → ℕ} {B : ∀ n → Pow (K n)} {D N y : ℕ} (C : Certificates B D N y) where
  open Certificates C

  -- Number of terms and the resulting mass bound.
  mass≤ : ∀ n (h : N ≤ n) → mass (first n h) (rest n h) ≤ suc (length (rest n h)) * y ^ n
  mass≤ n h = mass-bound (y ^ n) (first n h) (rest n h) (first-bound n h) (rest-bound n h)

  -- F Bₙ ≤ p(n) yⁿ.
  F-bound : ∀ n (h : N ≤ n) → F (B n) ≤ suc (length (rest n h)) * y ^ n
  F-bound n h = ≤-trans (dec-bound (dec-list (first n h) (rest n h) (equation n h))) (mass≤ n h)

  -- F(Bₙ^⊗m) ≤ (p(n) yⁿ)^m.
  power-bound : ∀ n (h : N ≤ n) m → F (B n ⊗^ m) ≤ (suc (length (rest n h)) * y ^ n) ^ m
  power-bound n h m =
    ≤-trans (transfer-list (first n h) (rest n h) (equation n h) m)
            (^-monoˡ-≤ m (mass≤ n h))

  -- Rate comparison with the overhead eliminated: any r whose powers rⁿ lie below F Bₙ
  -- (n ≥ N′) satisfies r ≤ y.
  rate-comparison : ∀ r N′ → (∀ n → N′ ≤ n → r ^ n ≤ F (B n)) → r ≤ y
  rate-comparison r N′ lower =
    overhead-elim-bounded D (N + N′) (λ n → p n) r y bd cleared
    where
    p : ℕ → ℕ
    p n with N ≤? n
    ... | yes h = suc (length (rest n h))
    ... | no _  = 0
    bd : ∀ n → N + N′ ≤ n → p n ≤ suc n ^ D
    bd n le with N ≤? n
    ... | yes h = count n h
    ... | no ¬h = z≤n
    cleared : ∀ n → N + N′ ≤ n → r ^ n ≤ p n * y ^ n
    cleared n le with N ≤? n
    ... | yes h = ≤-trans (lower n (≤-trans (m≤n+m N′ N) le)) (F-bound n h)
    ... | no ¬h = ⊥-elim (¬h (≤-trans (m≤m+n N N′) le))
