{-# OPTIONS --safe --without-K #-}
-- Weight condition for tensors killed by the raising and lowering operators.
--
-- For letters i, j ∈ {1..a} the operator e_{ij} on (ℤ^a)^{⊗d} replaces one letter j by i, summed
-- over the positions. On coefficient functions x : Word a d → ℤ (convention of
-- `Tensor.DeterminantTensor`: g e_j = Σ_i g(i,j) e_i, so the matrix unit E_{ij} acts by)
--     (e_{ij} x)(w) = Σ_{p : w_p = i} x(w[p ↦ j])                       (`E`, by recursion on w).
-- `cnt i w` is the number of positions p with w_p = i.
-- Results:
--   * `E-lin`:      e_{ij} is additive and commutes with scalars;
--   * `h-formula`:  (e_{ij} e_{ji} − e_{ji} e_{ij}) x (w) = (cnt_i w − cnt_j w) · x(w), by induction on the
--     first letter of w (the cross terms cancel and no assumption on i, j is needed);
--   * `weight-balanced`: if e_{ij} x = 0 and e_{ji} x = 0 pointwise, then x(w) ≠ 0 forces
--     cnt_i w = cnt_j w; `weight-balanced-all` states this for all pairs of letters at once, so x is
--     supported on words in which all letters occur equally often. (That the common count is k when
--     d = k·a follows from Σ_i cnt_i w = d; this summation is not formalized.)
-- Characteristic. The coefficient ring is ℤ, which has characteristic 0 and no zero divisors; this
-- is the use of char 0 in the weight argument: (cnt_i − cnt_j)·x(w) = 0 implies cnt_i = cnt_j when
-- x(w) ≠ 0. Over a field of characteristic p the same identity gives only
-- cnt_i ≡ cnt_j (mod p), which is equality when p > d. That version is not formalized here.
-- Not proved here: that an SL-fixed tensor satisfies e_{ij} x = 0 (the t-derivative of the
-- transvection action; it needs the polynomial identity argument of I-Ker) and the torus form of
-- the weight condition.
-- Source: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here); the commutator
-- [e_{ij}, e_{ji}] = h_{ij} is the standard sl₂-triple relation, see Humphreys, Introduction to
-- Lie Algebras and Representation Theory, §7.
module Tensor.InvariantWeight where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _*_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Integer.Base as ZB using (ℤ; +_; _+_; _-_)
import Data.Integer.Properties as Z
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Base R.semiring using (I)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Tensor.WordBasis using (Word; I-diag; I-off)
open import Tensor.SLAction using (Tensor)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

------------------------------------------------------------------------
-- The operators

E : ∀ {a d} → Fin a → Fin a → Tensor a d → Tensor a d
E {d = zero} i j x [] = + 0
E {d = suc d} i j x (c ∷ w) = I c i ⊗ x (j ∷ w) + E i j (λ w′ → x (c ∷ w′)) w

cnt : ∀ {a d} → Fin a → Word a d → ℤ
cnt i [] = + 0
cnt i (c ∷ w) = I c i + cnt i w

E-nil : ∀ {a} (i j : Fin a) (x : Tensor a 0) → E i j x [] ≡ + 0
E-nil i j x = refl

E-cong : ∀ {a d} (i j : Fin a) {x y : Tensor a d} → (∀ w → x w ≡ y w) → ∀ w → E i j x w ≡ E i j y w
E-cong {d = zero} i j e [] = refl
E-cong {d = suc d} i j {x} {y} e (c ∷ w) =
  cong₂ _+_ (cong (I c i ⊗_) (e (j ∷ w))) (E-cong i j (λ w′ → e (c ∷ w′)) w)

E-lin : ∀ {a d} (i j : Fin a) (s : ℤ) (x z : Tensor a d) (w : Word a d) →
  E i j (λ w′ → s ⊗ x w′ + z w′) w ≡ s ⊗ E i j x w + E i j z w
E-lin {d = zero} i j s x z [] = sym (cong₂ _+_ (trans (cong (s ⊗_) (E-nil i j x)) (Z.*-zeroʳ s)) (E-nil i j z))
E-lin {d = suc d} i j s x z (c ∷ w) =
  trans (cong (λ r → I c i ⊗ (s ⊗ x (j ∷ w) + z (j ∷ w)) + r) (E-lin i j s (λ w′ → x (c ∷ w′)) (λ w′ → z (c ∷ w′)) w))
    (solve 6 (λ ci s xj zj ex ez → ci :* (s :* xj :+ zj) :+ (s :* ex :+ ez) := s :* (ci :* xj :+ ex) :+ (ci :* zj :+ ez))
       refl (I c i) s (x (j ∷ w)) (z (j ∷ w)) (E i j (λ w′ → x (c ∷ w′)) w) (E i j (λ w′ → z (c ∷ w′)) w))

-- Kronecker delta selects the letter
δ-select : ∀ {a} (c i : Fin a) (x : Fin a → ℤ) → I c i ⊗ x i ≡ I c i ⊗ x c
δ-select c i x with c ≟ i
... | yes refl = refl
... | no ne = trans (cong (_⊗ x i) (I-off ne)) (sym (cong (_⊗ x c) (I-off ne)))

------------------------------------------------------------------------
-- [e_ij, e_ji] = cnt_i − cnt_j

h-formula : ∀ {a d} (i j : Fin a) (x : Tensor a d) (w : Word a d) →
  E i j (E j i x) w - E j i (E i j x) w ≡ (cnt i w - cnt j w) ⊗ x w
h-formula {d = zero} i j x [] = sym (Z.*-zeroˡ (x []))
h-formula {a} {suc d} i j x (c ∷ w) =
  trans (cong₂ _-_ A B) (trans step (trans (cong₂ _+_
    (cong₂ _-_ (δ-select c i (λ l → x (l ∷ w))) (δ-select c j (λ l → x (l ∷ w)))) (h-formula i j y w)) final))
  where
  y : Tensor a d
  y w′ = x (c ∷ w′)
  ci cj xi xj xc cI cJ : ℤ
  ci = I c i
  cj = I c j
  xi = x (i ∷ w)
  xj = x (j ∷ w)
  xc = x (c ∷ w)
  cI = cnt i w
  cJ = cnt j w
  Ej Ei R1 R2 : ℤ
  Ej = E j i (λ w′ → x (j ∷ w′)) w
  Ei = E i j (λ w′ → x (i ∷ w′)) w
  R1 = E i j (E j i y) w
  R2 = E j i (E i j y) w
  A : E i j (E j i x) (c ∷ w) ≡ ci ⊗ ((+ 1) ⊗ xi + Ej) + (cj ⊗ Ei + R1)
  A = trans (cong (λ r → ci ⊗ (I j j ⊗ xi + Ej) + r) (E-lin i j cj (λ w′ → x (i ∷ w′)) (E j i y) w))
        (cong (λ t → ci ⊗ (t ⊗ xi + Ej) + (cj ⊗ Ei + R1)) (I-diag j))
  B : E j i (E i j x) (c ∷ w) ≡ cj ⊗ ((+ 1) ⊗ xj + Ei) + (ci ⊗ Ej + R2)
  B = trans (cong (λ r → cj ⊗ (I i i ⊗ xj + Ei) + r) (E-lin j i ci (λ w′ → x (j ∷ w′)) (E i j y) w))
        (cong (λ t → cj ⊗ (t ⊗ xj + Ei) + (ci ⊗ Ej + R2)) (I-diag i))
  step : (ci ⊗ ((+ 1) ⊗ xi + Ej) + (cj ⊗ Ei + R1)) - (cj ⊗ ((+ 1) ⊗ xj + Ei) + (ci ⊗ Ej + R2))
       ≡ (ci ⊗ xi - cj ⊗ xj) + (R1 - R2)
  step = solve 8 (λ ci cj xi xj Ej Ei R1 R2 →
            (ci :* (con (+ 1) :* xi :+ Ej) :+ (cj :* Ei :+ R1)) :+ :- (cj :* (con (+ 1) :* xj :+ Ei) :+ (ci :* Ej :+ R2))
              := (ci :* xi :+ :- (cj :* xj)) :+ (R1 :+ :- R2)) refl ci cj xi xj Ej Ei R1 R2
  final : (ci ⊗ xc - cj ⊗ xc) + (cI - cJ) ⊗ xc ≡ ((ci + cI) - (cj + cJ)) ⊗ xc
  final = solve 5 (λ ci cj cI cJ xc → (ci :* xc :+ :- (cj :* xc)) :+ (cI :+ :- cJ) :* xc := ((ci :+ cI) :+ :- (cj :+ cJ)) :* xc) refl ci cj cI cJ xc

------------------------------------------------------------------------
-- Weight condition

E-zero : ∀ {a d} (i j : Fin a) (w : Word a d) → E i j (λ _ → + 0) w ≡ + 0
E-zero {d = zero} i j [] = refl
E-zero {d = suc d} i j (c ∷ w) = trans (cong (λ r → (I c i ⊗ (+ 0)) + r) (E-zero i j w)) (cong (λ t → t + (+ 0)) (Z.*-zeroʳ (I c i)))

-- x killed by e_ij and e_ji ⇒ x(w) = 0 or cnt_i w = cnt_j w
weight-balanced : ∀ {a d} (i j : Fin a) (x : Tensor a d) →
  (∀ w → E i j x w ≡ + 0) → (∀ w → E j i x w ≡ + 0) →
  ∀ w → ¬ x w ≡ + 0 → cnt i w ≡ cnt j w
weight-balanced i j x ei ej w nz with Z.i*j≡0⇒i≡0∨j≡0 (cnt i w - cnt j w) (trans (sym (h-formula i j x w)) h0)
  where
  h0 : E i j (E j i x) w - E j i (E i j x) w ≡ + 0
  h0 = trans (cong₂ _-_ (trans (E-cong i j ej w) (E-zero i j w)) (trans (E-cong j i ei w) (E-zero j i w))) refl
... | inj₁ d0 = Z.i-j≡0⇒i≡j (cnt i w) (cnt j w) d0
... | inj₂ x0 = ⊥-elim (nz x0)

-- all pairs of letters
weight-balanced-all : ∀ {a d} (x : Tensor a d) →
  (∀ i j w → E i j x w ≡ + 0) → ∀ i j w → ¬ x w ≡ + 0 → cnt i w ≡ cnt j w
weight-balanced-all x e i j = weight-balanced i j x (e i j) (e j i)
