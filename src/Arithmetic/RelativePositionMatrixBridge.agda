{-# OPTIONS --safe --without-K #-}
-- From Smith forms of integer matrices to the list-level relative-position triangle.
--
-- For a Smith derivation `sm` of A (`Integer.Smith`), let gₖ = `prefix sm k` be the product of its first
-- k invariant factors (the gcd of the k × k minors of A, `Integer.SmithDivisors`). For a prime p:
--   `val-prefix`        v_p(gₖ) = the sum of the first k entries of `SmithPAdic.profile`   (k ≤ number of factors);
--   `coP-reverse`       for a list l of length n, the sum of the k smallest entries of the decreasing list
--                       `reverse l` is the sum of the first k entries of the increasing list l;
--   `prefix-inequality` gₖ(A)·gₖ(B) ∣ gₖ(AB) (`Arithmetic.SmithProduct.prefix-mul`) gives, in valuations,
--                       the co-prefix inequality of `Arithmetic.RelativePositionTriangle.Triangle`;
--   `triangle-matrices` the `Triangle` certificate for the decreasing p-adic types of A, B and AB.
-- Assumptions: A, B, AB have full rank (as many invariant factors as rows; for A square this is det A ≠ 0)
-- and the total degrees add (v_p(det AB) = v_p(det A) + v_p(det B)). Both are hypotheses here.
-- The general discrete valuation ring case is not treated.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RelativePositionMatrixBridge (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; _∸_) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Properties using () renaming (_≤?_ to _≤?ₙ_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; drop; take; reverse)
import Data.List.Properties as LP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; +≤+) renaming (_≤_ to _≤ᶻ_)
open import Relation.Nullary using (yes; no)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; normal)
open import Integer.SmithPrefix using (prefix)
open import Arithmetic.Majorization using (P; T; T-++; split; P-++ˡ)
open import Arithmetic.Legendre using (P-full)
open import Arithmetic.RelativePositionTriangle using (coP; Triangle)
open import Arithmetic.SmithProduct using (prefix-mul)
open import Arithmetic.SmithPAdic q using (pivots; profile)
import NumberTheory.Valuation q as NV
import NumberTheory.IntegerValuation q as IV

------------------------------------------------------------------------
-- Lists: the k smallest entries of the reversed list

T-reverse : ∀ l → T (reverse l) ≡ T l
T-reverse [] = PE.refl
T-reverse (x ∷ xs) = PE.trans (PE.cong T (LP.unfold-reverse x xs))
  (PE.trans (T-++ (reverse xs) (x ∷ [])) (PE.trans (PE.cong₂ _+_ (T-reverse xs) (ZP.+-identityʳ x)) (ZP.+-comm (T xs) x)))

private
  cancel : ∀ a b → (a + b) - b ≡ a
  cancel = solve-∀

coP-reverse : ∀ l k → k ≤ₙ length l → coP (length l) k (reverse l) ≡ P k l
coP-reverse l k k≤n = PE.trans (PE.cong₂ _-_ (T-reverse l) tailP) (PE.trans (PE.cong (_- T (drop k l)) (PE.sym (split k l))) (cancel (P k l) (T (drop k l))))
  where
  lenD : length (reverse (drop k l)) ≡ length l ∸ k
  lenD = PE.trans (LP.length-reverse (drop k l)) (LP.length-drop k l)
  rev≡ : reverse l ≡ reverse (drop k l) ++ reverse (take k l)
  rev≡ = PE.trans (PE.cong reverse (PE.sym (LP.take++drop≡id k l))) (LP.reverse-++ (take k l) (drop k l))
  tailP : P (length l ∸ k) (reverse l) ≡ T (drop k l)
  tailP = PE.trans (PE.cong (P (length l ∸ k)) rev≡)
            (PE.trans (P-++ˡ′ (reverse (drop k l)) (reverse (take k l)) lenD)
              (PE.trans (P-full (length l ∸ k) (reverse (drop k l)) (NP.≤-reflexive lenD)) (T-reverse (drop k l))))
    where
    P-++ˡ′ : ∀ ys zs → length ys ≡ length l ∸ k → P (length l ∸ k) (ys ++ zs) ≡ P (length l ∸ k) ys
    P-++ˡ′ ys zs e = P-++ˡ (length l ∸ k) ys zs (NP.≤-reflexive (PE.sym e))

------------------------------------------------------------------------
-- Matrices: valuation of the prefix product

prof : ∀ {m n} {A : Matrix m n} → Smith A → List ℤ
prof sm = map +_ (profile sm)

length-prof : ∀ {m n} {A : Matrix m n} (sm : Smith A) → length (prof sm) ≡ length (pivots sm)
length-prof sm = PE.trans (LP.length-map +_ (profile sm)) (LP.length-map _ (pivots sm))

prefix-pos : ∀ {m n} {A : Matrix m n} (s : Smith A) k → k ≤ₙ length (pivots s) → 0 <ₙ prefix s k
prefix-pos s zero _ = s≤s z≤n
prefix-pos (no-rows _) (suc k) ()
prefix-pos (no-cols _) (suc k) ()
prefix-pos (zeros _ _) (suc k) ()
prefix-pos (pivot d _ _ _ s) (suc k) (s≤s h) = NP.*-mono-< {0} {suc d} {0} {prefix s k} (s≤s z≤n) (prefix-pos s k h)

val-one : NV.valuation 1 ≡ 0
val-one = NP.+-cancelˡ-≡ (NV.valuation 1) _ 0 (PE.trans (PE.sym (NV.valuation-mul pp 1 1)) (PE.sym (NP.+-identityʳ (NV.valuation 1))))

val-prefix : ∀ {m n} {A : Matrix m n} (s : Smith A) k (h : k ≤ₙ length (pivots s)) →
  + NV.valuation (prefix s k) {{ℕ.>-nonZero (prefix-pos s k h)}} ≡ P k (prof s)
val-prefix s zero h = PE.cong +_ val-one
val-prefix (no-rows _) (suc k) ()
val-prefix (no-cols _) (suc k) ()
val-prefix (zeros _ _) (suc k) ()
val-prefix (pivot d _ _ _ s) (suc k) (s≤s h) =
  PE.trans (PE.cong +_ (NV.valuation-mul pp (suc d) (prefix s k) {{_}} {{ℕ.>-nonZero (prefix-pos s k h)}}))
    (PE.trans (ZP.pos-+ (NV.valuation (suc d)) (NV.valuation (prefix s k) {{ℕ.>-nonZero (prefix-pos s k h)}})) (PE.cong (λ t → + NV.valuation (suc d) + t) (val-prefix s k h)))

------------------------------------------------------------------------
-- The co-prefix inequality and the Triangle certificate

private
  coP-≥ : ∀ n k l → n ≤ₙ k → coP n k l ≡ T l
  coP-≥ n k l n≤k = PE.trans (PE.cong (λ j → T l - P j l) (NP.m≤n⇒m∸n≡0 n≤k)) (ZP.+-identityʳ (T l))

  coP-rev : ∀ n k l → length l ≡ n → k ≤ₙ n → coP n k (reverse l) ≡ P k l
  coP-rev n k l PE.refl k≤n = coP-reverse l k k≤n

  pos-+′ : ∀ a b → + (a ℕ.+ b) ≡ + a + + b
  pos-+′ = ZP.pos-+

module _ {n} {A B : Matrix n n} (rA : Result A) (rB : Result B) (rAB : Result (A · B)) where
  private
    sA = normal rA
    sB = normal rB
    sC = normal rAB

  -- gₖ(A)·gₖ(B) ∣ gₖ(AB) in valuations: sums of the first k profile entries.
  prefix-inequality : length (pivots sA) ≡ n → length (pivots sB) ≡ n → length (pivots sC) ≡ n →
    ∀ k → k ≤ₙ n → P k (prof sA) + P k (prof sB) ≤ᶻ P k (prof sC)
  prefix-inequality hA hB hC k k≤n =
    PE.subst₂ _≤ᶻ_ eqL vC (+≤+ ineq)
    where
    pA = prefix sA k
    pB = prefix sB k
    pC = prefix sC k
    nzA : ℕ.NonZero pA
    nzB : ℕ.NonZero pB
    nzC : ℕ.NonZero pC
    nzA = ℕ.>-nonZero (prefix-pos sA k (PE.subst (k ≤ₙ_) (PE.sym hA) k≤n))
    nzB = ℕ.>-nonZero (prefix-pos sB k (PE.subst (k ≤ₙ_) (PE.sym hB) k≤n))
    nzC = ℕ.>-nonZero (prefix-pos sC k (PE.subst (k ≤ₙ_) (PE.sym hC) k≤n))
    vA : + NV.valuation pA {{nzA}} ≡ P k (prof sA)
    vA = val-prefix sA k (PE.subst (k ≤ₙ_) (PE.sym hA) k≤n)
    vB : + NV.valuation pB {{nzB}} ≡ P k (prof sB)
    vB = val-prefix sB k (PE.subst (k ≤ₙ_) (PE.sym hB) k≤n)
    vC : + NV.valuation pC {{nzC}} ≡ P k (prof sC)
    vC = val-prefix sC k (PE.subst (k ≤ₙ_) (PE.sym hC) k≤n)
    eqL : + (NV.valuation pA {{nzA}} ℕ.+ NV.valuation pB {{nzB}}) ≡ P k (prof sA) + P k (prof sB)
    eqL = PE.trans (pos-+′ (NV.valuation pA {{nzA}}) (NV.valuation pB {{nzB}})) (PE.cong₂ _+_ vA vB)
    mulv : IV.valuation (+ pA ℤ.* + pB) {{ZP.i*j≢0 (+ pA) (+ pB) {{nzA}} {{nzB}}}} ≡ NV.valuation pA {{nzA}} ℕ.+ NV.valuation pB {{nzB}}
    mulv = IV.valuation-mul pp (+ pA) (+ pB) {{nzA}} {{nzB}}
    dvd : IV.valuation (+ pA ℤ.* + pB) {{ZP.i*j≢0 (+ pA) (+ pB) {{nzA}} {{nzB}}}} ≤ₙ NV.valuation pC {{nzC}}
    dvd = IV.valuation-dvd (+ pA ℤ.* + pB) (+ pC) {{ZP.i*j≢0 (+ pA) (+ pB) {{nzA}} {{nzB}}}} {{nzC}} (prefix-mul rA rB rAB k k≤n k≤n)
    ineq : NV.valuation pA {{nzA}} ℕ.+ NV.valuation pB {{nzB}} ≤ₙ NV.valuation pC {{nzC}}
    ineq = PE.subst (λ x → x ≤ₙ NV.valuation pC {{nzC}}) mulv dvd

  -- The Triangle certificate: decreasing p-adic types of A, B and AB, given full rank and additive degree.
  triangle-matrices : length (pivots sA) ≡ n → length (pivots sB) ≡ n → length (pivots sC) ≡ n →
    T (prof sC) ≡ T (prof sA) + T (prof sB) →
    Triangle (reverse (prof sA)) (reverse (prof sB)) (reverse (prof sC))
  triangle-matrices hA hB hC deg = record
    { n = n
    ; lenx = PE.trans (LP.length-reverse (prof sA)) (PE.trans (length-prof sA) hA)
    ; leny = PE.trans (LP.length-reverse (prof sB)) (PE.trans (length-prof sB) hB)
    ; lenz = PE.trans (LP.length-reverse (prof sC)) (PE.trans (length-prof sC) hC)
    ; degree = PE.trans (T-reverse (prof sC)) (PE.trans deg (PE.sym (PE.cong₂ _+_ (T-reverse (prof sA)) (T-reverse (prof sB)))))
    ; co = co
    }
    where
    lA : length (prof sA) ≡ n
    lA = PE.trans (length-prof sA) hA
    lB : length (prof sB) ≡ n
    lB = PE.trans (length-prof sB) hB
    lC : length (prof sC) ≡ n
    lC = PE.trans (length-prof sC) hC
    co : ∀ k → coP n k (reverse (prof sA)) + coP n k (reverse (prof sB)) ≤ᶻ coP n k (reverse (prof sC))
    co k with k ≤?ₙ n
    ... | yes k≤n = PE.subst₂ _≤ᶻ_ (PE.sym (PE.cong₂ _+_ (coP-rev n k (prof sA) lA k≤n) (coP-rev n k (prof sB) lB k≤n)))
                      (PE.sym (coP-rev n k (prof sC) lC k≤n)) (prefix-inequality hA hB hC k k≤n)
    ... | no k>n = PE.subst₂ _≤ᶻ_ (PE.sym (PE.cong₂ _+_ (coP-≥ n k (reverse (prof sA)) n≤k) (coP-≥ n k (reverse (prof sB)) n≤k)))
                      (PE.sym (coP-≥ n k (reverse (prof sC)) n≤k))
                      (PE.subst₂ _≤ᶻ_ (PE.cong₂ _+_ (PE.sym (T-reverse (prof sA))) (PE.sym (T-reverse (prof sB)))) (PE.sym (T-reverse (prof sC)))
                         (ZP.≤-reflexive (PE.sym deg)))
      where n≤k = NP.<⇒≤ (NP.≰⇒> k>n)
