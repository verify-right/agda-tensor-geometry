{-# OPTIONS --safe --without-K #-}
-- The leading word of a tensor killed by e_ij, j < i.
--
-- Let x be an integer tensor of order d over the letters 0, …, a−1 and e_ij x = 0 for some j < i (`Tensor.InvariantWeight`).
-- Suppose that cnt_i(q) − cnt_j(q) = μ for all words q with x(q) ≠ 0. Let w be the lexicographically least word with x(w) ≠ 0.
-- Results:
--   * `adjoint`: ⟨e_ij x, y⟩ = ⟨x, e_ji y⟩ for the standard inner product on words;
--   * `highest-weight-nonneg`: μ ≥ 0 if x ≠ 0;
--   * `leading-prefix`: μ ≥ (number of i) − (number of j) in every prefix of w. For μ = 0 this is the lattice condition
--     #i ≤ #j on prefixes.
-- Proof of the second: e_ij e_ji x = μ·x by [e_ij, e_ji] = cnt_i − cnt_j, so 0 ≤ ‖e_ji x‖² = ⟨x, e_ij e_ji x⟩ = μ‖x‖².
-- Proof of the third, by induction on the word: write w = c∷w′ and x_c(q) = x(c∷q). Then
-- 0 = (e_ij x)(c∷q) = δ_ci·x(j∷q) + (e_ij x_c)(q). If c = i the first term vanishes, because j∷q precedes i∷w′. So x_c is
-- killed by e_ij, w′ is its leading word, and its weight is μ − (δ_ci − δ_cj).
--
-- The inner-product argument uses the order of ℤ and does not transfer to positive characteristic.
-- Reference: J. E. Humphreys, Introduction to Lie Algebras and Representation Theory, §7.2 (weights of a maximal vector for sl₂).
module Tensor.InvariantLeadingWord where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; _<_)
open import Data.Fin.Properties using (_≟_; <-irrefl)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Integer.Base as ZB using (ℤ; +_; _+_; _-_; _≤_)
import Data.Integer.Properties as Z
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Base R.semiring using (I; delta-right)
open import Matrix.Determinant Z.+-*-commutativeRing using (box; box-cong; box-scale)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Algebra.SelectedSum using (sum-nonneg; selected-sum)
open import Arithmetic.KaramataEquality using (0≤i*i)
open import Arithmetic.LatticeWord using (letter; pre; pre-zero)
open import Arithmetic.SpechtLeading using (_<ˡ_; here; there)
open import Tensor.WordBasis using (Word; inner; I-diag; I-off)
open import Tensor.SLAction using (Tensor)
open import Tensor.InvariantWeight using (E; cnt; E-cong; E-zero; h-formula)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

------------------------------------------------------------------------
-- e_ij and e_ji are adjoint

-- Word sums are additive.
box-+ : ∀ {a d} (F G : Word a d → ℤ) → box {d = d} (λ w → F w + G w) ≡ box {d = d} F + box {d = d} G
box-+ {d = zero} F G = refl
box-+ {a} {suc d} F G = trans (sum-cong-≋ {a} (λ c → box-+ (λ q → F (c ∷ q)) (λ q → G (c ∷ q))))
  (∑-distrib-+ (λ c → box {d = d} (λ q → F (c ∷ q))) (λ c → box {d = d} (λ q → G (c ∷ q))))

private
  -- Σ_c δ_ci ⟨u, y_c⟩ = ⟨u, y_i⟩
  pick : ∀ {a d} (i : Fin a) (u : Tensor a d) (y : Fin a → Tensor a d) →
    sum (λ c → box {d = d} (λ q → I c i ⊗ (u q ⊗ y c q))) ≡ inner u (y i)
  pick {a} {d} i u y = trans (sum-cong-≋ {a} (λ c → trans (box-scale {d = d} (I c i) (λ q → u q ⊗ y c q)) (Z.*-comm (I c i) _)))
    (delta-right i (λ c → inner u (y c)))

adjoint : ∀ {a d} (i j : Fin a) (x y : Tensor a d) → inner (E i j x) y ≡ inner x (E j i y)
adjoint {d = zero} i j x y = sym (Z.*-zeroʳ (x []))
adjoint {a} {suc d} i j x y = trans left (sym right)
  where
  xₛ yₛ : Fin a → Tensor a d
  xₛ c q = x (c ∷ q)
  yₛ c q = y (c ∷ q)
  rest : ℤ
  rest = sum (λ c → inner (xₛ c) (E j i (yₛ c)))
  left : inner (E i j x) y ≡ inner (xₛ j) (yₛ i) + rest
  left = trans (sum-cong-≋ {a} (λ c → trans (box-cong {d = d} (λ q → solve 4 (λ δ s e t → (δ :* s :+ e) :* t := δ :* (s :* t) :+ e :* t)
             refl (I c i) (xₛ j q) (E i j (xₛ c) q) (yₛ c q)))
           (box-+ {d = d} (λ q → I c i ⊗ (xₛ j q ⊗ yₛ c q)) (λ q → E i j (xₛ c) q ⊗ yₛ c q))))
    (trans (∑-distrib-+ (λ c → box {d = d} (λ q → I c i ⊗ (xₛ j q ⊗ yₛ c q))) (λ c → inner (E i j (xₛ c)) (yₛ c)))
      (cong₂ _+_ (pick i (xₛ j) yₛ) (sum-cong-≋ {a} (λ c → adjoint i j (xₛ c) (yₛ c)))))
  right : inner x (E j i y) ≡ inner (xₛ j) (yₛ i) + rest
  right = trans (sum-cong-≋ {a} (λ c → trans (box-cong {d = d} (λ q → solve 4 (λ δ s e t → t :* (δ :* s :+ e) := δ :* (s :* t) :+ t :* e)
              refl (I c j) (yₛ i q) (E j i (yₛ c) q) (xₛ c q)))
            (box-+ {d = d} (λ q → I c j ⊗ (yₛ i q ⊗ xₛ c q)) (λ q → xₛ c q ⊗ E j i (yₛ c) q))))
    (trans (∑-distrib-+ (λ c → box {d = d} (λ q → I c j ⊗ (yₛ i q ⊗ xₛ c q))) (λ c → inner (xₛ c) (E j i (yₛ c))))
      (cong (_+ rest) (trans (pick j (yₛ i) xₛ) (box-cong {d = d} (λ q → Z.*-comm (yₛ i q) (xₛ j q))))))

------------------------------------------------------------------------
-- Sums of nonnegative terms over words

box-nonneg : ∀ {a d} (F : Word a d → ℤ) → (∀ w → + 0 ≤ F w) → + 0 ≤ box {d = d} F
box-nonneg {d = zero} F nn = nn []
box-nonneg {d = suc d} F nn = sum-nonneg _ (λ c → box-nonneg (λ q → F (c ∷ q)) (λ q → nn (c ∷ q)))

-- One term is at most the sum.
box-term : ∀ {a d} (F : Word a d → ℤ) → (∀ w → + 0 ≤ F w) → ∀ w → F w ≤ box {d = d} F
box-term {d = zero} F nn [] = Z.≤-refl
box-term {a} {suc d} F nn (c ∷ w) = Z.≤-trans (box-term (λ q → F (c ∷ q)) (λ q → nn (c ∷ q)) w)
  (subst (_≤ sum G) (Z.+-identityʳ (G c)) (selected-sum {1} (λ _ → c) (λ { {zero} {zero} _ → refl }) G G-nonneg))
  where
  G : Fin a → ℤ
  G b = box {d = d} (λ q → F (b ∷ q))
  G-nonneg : ∀ b → + 0 ≤ G b
  G-nonneg b = box-nonneg (λ q → F (b ∷ q)) (λ q → nn (b ∷ q))

norm-positive : ∀ {a d} (x : Tensor a d) (w : Word a d) → ¬ x w ≡ + 0 → + 0 ZB.< inner x x
norm-positive {d = d} x w nz = Z.<-≤-trans square (box-term (λ q → x q ⊗ x q) (λ q → 0≤i*i (x q)) w)
  where
  square : + 0 ZB.< x w ⊗ x w
  square = Z.≤∧≢⇒< (0≤i*i (x w)) (λ e → zero-square (Z.i*j≡0⇒i≡0∨j≡0 (x w) (sym e)))
    where
    zero-square : _ → _
    zero-square (inj₁ e) = nz e
    zero-square (inj₂ e) = nz e

------------------------------------------------------------------------
-- The weight of a killed tensor is nonnegative

HasWeight : ∀ {a d} → Fin a → Fin a → ℤ → Tensor a d → Set
HasWeight i j μ x = ∀ q → ¬ x q ≡ + 0 → cnt i q - cnt j q ≡ μ

highest-weight-nonneg : ∀ {a d} (i j : Fin a) (μ : ℤ) (x : Tensor a d) → (∀ q → E i j x q ≡ + 0) → HasWeight i j μ x →
  ∀ w → ¬ x w ≡ + 0 → + 0 ≤ μ
highest-weight-nonneg {a} {d} i j μ x killed weight w nz =
  Z.*-cancelʳ-≤-pos (+ 0) μ (inner x x) {{ZB.positive (norm-positive x w nz)}}
    (subst (+ 0 ≤_) norm (box-nonneg (λ q → E j i x q ⊗ E j i x q) (λ q → 0≤i*i (E j i x q))))
  where
  scaled : ∀ q → (cnt i q - cnt j q) ⊗ x q ≡ μ ⊗ x q
  scaled q with x q Z.≟ + 0
  ... | yes z = trans (cong ((cnt i q - cnt j q) ⊗_) z) (trans (Z.*-zeroʳ (cnt i q - cnt j q)) (sym (trans (cong (μ ⊗_) z) (Z.*-zeroʳ μ))))
  ... | no ne = cong (_⊗ x q) (weight q ne)
  eigen : ∀ q → E i j (E j i x) q ≡ μ ⊗ x q
  eigen q = trans (sym (trans (cong (λ r → E i j (E j i x) q - r) (trans (E-cong j i killed q) (E-zero j i q))) (Z.+-identityʳ _)))
    (trans (h-formula i j x q) (scaled q))
  norm : inner (E j i x) (E j i x) ≡ μ ⊗ inner x x
  norm = trans (adjoint j i x (E j i x))
    (trans (box-cong {d = d} (λ q → trans (cong (x q ⊗_) (eigen q)) (solve 2 (λ s m → s :* (m :* s) := m :* (s :* s)) refl (x q) μ)))
      (box-scale {d = d} μ (λ q → x q ⊗ x q)))

------------------------------------------------------------------------
-- Prefixes of the leading word

letter-I : ∀ {a} (c r : Fin a) → + letter c r ≡ I c r
letter-I c r with c ≟ r
... | yes refl = sym (I-diag c)
... | no ne = sym (I-off ne)

leading-prefix : ∀ {a d} (i j : Fin a) → j < i → (μ : ℤ) (x : Tensor a d) → (∀ q → E i j x q ≡ + 0) → HasWeight i j μ x →
  ∀ w → ¬ x w ≡ + 0 → (∀ u → u <ˡ w → x u ≡ + 0) → ∀ n → + 0 ≤ μ - (+ pre i w n - + pre j w n)
leading-prefix i j j<i μ x killed weight w nz least zero =
  subst (+ 0 ≤_) (sym (trans (cong₂ (λ p q → μ - (+ p - + q)) (pre-zero i w) (pre-zero j w)) (Z.+-identityʳ μ)))
    (highest-weight-nonneg i j μ x killed weight w nz)
leading-prefix i j j<i μ x killed weight [] nz least (suc n) =
  subst (+ 0 ≤_) (sym (Z.+-identityʳ μ)) (highest-weight-nonneg i j μ x killed weight [] nz)
leading-prefix {a} {suc d} i j j<i μ x killed weight (c ∷ w) nz least (suc n) =
  subst (+ 0 ≤_) regroup
    (leading-prefix i j j<i (μ - (I c i - I c j)) xc killed′ weight′ w nz (λ u u<w → least (c ∷ u) (there u<w)) n)
  where
  xc : Tensor a d
  xc q = x (c ∷ q)
  first : ∀ q → I c i ⊗ x (j ∷ q) ≡ + 0
  first q with c ≟ i
  ... | yes refl = trans (cong (I c c ⊗_) (least (j ∷ q) (here j<i))) (Z.*-zeroʳ (I c c))
  ... | no ne = trans (cong (_⊗ x (j ∷ q)) (I-off ne)) (Z.*-zeroˡ (x (j ∷ q)))
  killed′ : ∀ q → E i j xc q ≡ + 0
  killed′ q = trans (sym (trans (cong (_+ E i j xc q) (first q)) (Z.+-identityˡ _))) (killed (c ∷ q))
  weight′ : HasWeight i j (μ - (I c i - I c j)) xc
  weight′ q ne = trans (solve 4 (λ s t p r → p :+ :- r := ((s :+ p) :+ :- (t :+ r)) :+ :- (s :+ :- t)) refl (I c i) (I c j) (cnt i q) (cnt j q))
    (cong (_- (I c i - I c j)) (weight (c ∷ q) ne))
  regroup : (μ - (I c i - I c j)) - (+ pre i w n - + pre j w n) ≡ μ - (+ (letter c i ℕ.+ pre i w n) - + (letter c j ℕ.+ pre j w n))
  regroup = trans (solve 5 (λ m s t p r → (m :+ :- (s :+ :- t)) :+ :- (p :+ :- r) := m :+ :- ((s :+ p) :+ :- (t :+ r))) refl
                     μ (I c i) (I c j) (+ pre i w n) (+ pre j w n))
    (cong₂ (λ s t → μ - ((s + + pre i w n) - (t + + pre j w n))) (sym (letter-I c i)) (sym (letter-I c j)))
