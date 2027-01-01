{-# OPTIONS --safe --without-K #-}
-- Score-compatible row shears preserve the scored minor profile of a rational matrix.
--
-- Setting as in `Arithmetic.RationalMinorMultiplier`: a discrete valuation v on ℚ, row scores h,
-- column scores g, t ∈ ℕ, and the score sc(M; I, J) = Σ h(I a) + Σ g(J b) − t·v(det M_{I,J}).
-- The shear E = elem d s c (d ≠ s) adds c times row s to row d:
--     (E·A) i j = A i j + [i = d]·c·A s j                                    (`shear-apply`).
-- Condition (`Compatible`): if c ≠ 0 then h d ≤ h s + t·v(c). This is the condition met by the
-- clearing shears of a maximal-pivot elimination step.
-- Results.
--   * `shear-entry`: a compatible shear satisfies the entry condition with unchanged row scores.
--   * `shear-forward`: every nonzero minor (I, J) of E·A is dominated by a nonzero minor (K, J) of A.
--   * `shear-back`: every nonzero minor (I, J) of A is dominated by a nonzero minor (K, J) of E·A.
--   Together: D_k(E·A) = D_k(A) for every k, with feasibility of k preserved.
-- Proof. `shear-forward` is `left-reach` for E. The inverse shear elem d s (−c) is compatible as well,
-- since v(−c) = v(c), and elem d s (−c)·(E·A) = A pointwise (`shear-cancel`, using I s d = 0), so
-- `left-reach` for the inverse gives `shear-back`.
-- Column shears are the transposed statement (`Arithmetic.RationalMinorMultiplier.right-reach`).
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Q
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; _+_; _-_; _*_; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
module Arithmetic.RationalShearInvariance
  (v : (x : ℚ) → .(x ≢ 0ℚ) → ℤ)
  (v-mul : ∀ x y (nx : x ≢ 0ℚ) (ny : y ≢ 0ℚ) (nxy : x Q.* y ≢ 0ℚ) → v (x Q.* y) nxy ≡ v x nx + v y ny)
  (v-ultra : ∀ x y (nx : x ≢ 0ℚ) (ny : y ≢ 0ℚ) (ns : x Q.+ y ≢ 0ℚ) → ∀ w → w ≤ v x nx → w ≤ v y ny → w ≤ v (x Q.+ y) ns)
  where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
import Data.Integer.Properties as ZP
import Data.Rational.Properties as QP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (inj₁; inj₂) renaming (_⊎_ to _⊎′_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing)
  using (Matrix; _·_; sum; sum-cong-≋; delta-left; *-distribˡ-sum) renaming (I to idM)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing)
  using (∑-distrib-+)
open import Matrix.Determinant QP.+-*-commutativeRing using (det; det-cong)
open import Ring.IntegerSolver QP.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; :-_)
open import Arithmetic.RationalMinorMultiplier v v-mul v-ultra
  using (ΣF; score; v-cong; v-one; EntryCond; LeftReach; left-reach)

------------------------------------------------------------------------
-- The identity matrix.

idM-self : ∀ {n} (i : Fin n) → idM i i ≡ 1ℚ
idM-self fz = refl
idM-self (fs i) = idM-self i

idM-off : ∀ {n} {i j : Fin n} → ¬ i ≡ j → idM i j ≡ 0ℚ
idM-off {i = fz} {fz} ne = ⊥-elim (ne refl)
idM-off {i = fz} {fs j} ne = refl
idM-off {i = fs i} {fz} ne = refl
idM-off {i = fs i} {fs j} ne = idM-off (λ e → ne (cong fs e))

------------------------------------------------------------------------
-- The shear and its action.

elem : ∀ {m} → Fin m → Fin m → ℚ → Matrix m m
elem d s c i j = idM i j Q.+ idM i d Q.* (c Q.* idM s j)

shear-apply : ∀ {m n} (d s : Fin m) (c : ℚ) (A : Matrix m n) i j →
  (elem d s c · A) i j ≡ A i j Q.+ (idM i d Q.* c) Q.* A s j
shear-apply d s c A i j =
  trans (sum-cong-≋ (λ l → split (idM i l) (idM i d) c (idM s l) (A l j)))
    (trans (∑-distrib-+ (λ l → idM i l Q.* A l j) (λ l → (idM i d Q.* c) Q.* (idM s l Q.* A l j)))
      (cong₂ Q._+_ (delta-left i (λ l → A l j))
        (trans (sym (*-distribˡ-sum (idM i d Q.* c) (λ l → idM s l Q.* A l j)))
          (cong ((idM i d Q.* c) Q.*_) (delta-left s (λ l → A l j))))))
  where
  split : ∀ a u c b x → (a Q.+ u Q.* (c Q.* b)) Q.* x ≡ a Q.* x Q.+ (u Q.* c) Q.* (b Q.* x)
  split = solve 5 (λ a u c b x → (a :+ u :* (c :* b)) :* x := a :* x :+ (u :* c) :* (b :* x)) refl

shear-cancel : ∀ {m n} (d s : Fin m) (c : ℚ) (A : Matrix m n) → ¬ s ≡ d → ∀ i j →
  (elem d s (Q.- c) · (elem d s c · A)) i j ≡ A i j
shear-cancel d s c A sd i j =
  trans (shear-apply d s (Q.- c) (elem d s c · A) i j)
    (trans (cong₂ (λ x y → x Q.+ (idM i d Q.* (Q.- c)) Q.* y) (shear-apply d s c A i j) (shear-apply d s c A s j))
      (trans (cong (λ z → (A i j Q.+ (idM i d Q.* c) Q.* A s j) Q.+ (idM i d Q.* (Q.- c)) Q.* (A s j Q.+ (z Q.* c) Q.* A s j)) (idM-off sd))
        (cancel (A i j) (idM i d) c (A s j) (A s j))))
  where
  cancel : ∀ a u c x y → (a Q.+ (u Q.* c) Q.* x) Q.+ (u Q.* (Q.- c)) Q.* (x Q.+ (0ℚ Q.* c) Q.* y) ≡ a
  cancel a u c x y = trans (cong (λ z → (a Q.+ (u Q.* c) Q.* x) Q.+ (u Q.* (Q.- c)) Q.* (x Q.+ z Q.* y)) (QP.*-zeroˡ c))
    (trans (cong (λ z → (a Q.+ (u Q.* c) Q.* x) Q.+ (u Q.* (Q.- c)) Q.* (x Q.+ z)) (QP.*-zeroˡ y))
      (trans (cong (λ z → (a Q.+ (u Q.* c) Q.* x) Q.+ (u Q.* (Q.- c)) Q.* z) (QP.+-identityʳ x))
        (r a u c x)))
    where
    r : ∀ a u c x → (a Q.+ (u Q.* c) Q.* x) Q.+ (u Q.* (Q.- c)) Q.* x ≡ a
    r = solve 4 (λ a u c x → (a :+ (u :* c) :* x) :+ (u :* (:- c)) :* x := a) refl

------------------------------------------------------------------------
-- Valuation of −c and of 1.

private
  neg1 : ℚ
  neg1 = Q.- 1ℚ
  n1≢0 : neg1 ≢ 0ℚ
  n1≢0 ()
  1≢0 : 1ℚ ≢ 0ℚ
  1≢0 ()

  double-zero : ∀ a → a + a ≡ 0ℤ → a ≡ 0ℤ
  two : ∀ a → + 2 * a ≡ a + a
  two = solve-∀

  double-zero a e with ZP.i*j≡0⇒i≡0∨j≡0 (+ 2) {a} (trans (two a) e)
  ... | inj₁ ()
  ... | inj₂ z = z

  v-neg1 : v neg1 n1≢0 ≡ 0ℤ
  v-neg1 = double-zero _ (trans (sym (v-mul neg1 neg1 n1≢0 n1≢0 1≢0)) (v-one 1≢0))

neg≢0 : ∀ {c} → c ≢ 0ℚ → Q.- c ≢ 0ℚ
neg≢0 {c} nc e = nc (QP.neg-injective {c} {0ℚ} e)

private
  neg-as : ∀ c → neg1 Q.* c ≡ Q.- c
  neg-as c = trans (sym (QP.neg-distribˡ-* 1ℚ c)) (cong Q.-_ (QP.*-identityˡ c))

v-neg : ∀ c (nc : c ≢ 0ℚ) → v (Q.- c) (neg≢0 nc) ≡ v c nc
v-neg c nc = trans (v-cong (sym (neg-as c)) (neg≢0 nc) nm)
  (trans (v-mul neg1 c n1≢0 nc nm) (trans (cong (_+ v c nc) v-neg1) (ZP.+-identityˡ _)))
  where
  nm : neg1 Q.* c ≢ 0ℚ
  nm e = neg≢0 nc (trans (sym (neg-as c)) e)

------------------------------------------------------------------------
-- Compatible shears satisfy the entry condition.

Compatible : ∀ {m} → ℕ → (Fin m → ℤ) → Fin m → Fin m → ℚ → Set
Compatible t h d s c = (nc : c ≢ 0ℚ) → h d ≤ h s + + t * v c nc

private
  zero-prod : ∀ u c b → u ≡ 0ℚ ⊎′ b ≡ 0ℚ → u Q.* (c Q.* b) ≡ 0ℚ
  zero-prod u c b (inj₁ refl) = QP.*-zeroˡ (c Q.* b)
  zero-prod u c b (inj₂ refl) = trans (cong (u Q.*_) (QP.*-zeroʳ c)) (QP.*-zeroʳ u)

  diag-ok : ∀ t (x : ℤ) e (ne : e ≢ 0ℚ) → e ≡ 1ℚ → x ≤ x + + t * v e ne
  diag-ok t x e ne refl = ZP.≤-reflexive (sym (trans (cong (λ z → x + + t * z) (v-one ne))
    (trans (cong (λ z → x + z) (ZP.*-zeroʳ (+ t))) (ZP.+-identityʳ x))))

shear-entry : ∀ {m} t (h : Fin m → ℤ) (d s : Fin m) (c : ℚ) → ¬ d ≡ s → Compatible t h d s c →
  EntryCond t h h (elem d s c)
shear-entry t h d s c ds comp i j nz with i ≟ j
... | yes refl = diag-ok t (h i) _ nz (trans (cong₂ Q._+_ (idM-self i) (zero-prod (idM i d) c (idM s i) small))
                    (QP.+-identityʳ 1ℚ))
  where
  small : idM i d ≡ 0ℚ ⊎′ idM s i ≡ 0ℚ
  small with i ≟ d
  ... | yes refl = inj₂ (idM-off (λ e → ds (sym e)))
  ... | no id = inj₁ (idM-off id)
... | no ij with i ≟ d | j ≟ s
...   | yes refl | yes refl = subst (λ z → h i ≤ h j + + t * z) (v-cong (sym entry) nc nz) (comp nc)
  where
  entry : elem i j c i j ≡ c
  entry = trans (cong₂ Q._+_ (idM-off ij) (cong₂ Q._*_ (idM-self i) (cong (c Q.*_) (idM-self j))))
    (trans (QP.+-identityˡ _) (trans (QP.*-identityˡ _) (QP.*-identityʳ c)))
  nc : c ≢ 0ℚ
  nc e = nz (trans entry e)
...   | yes refl | no js = ⊥-elim (nz (trans (cong₂ Q._+_ (idM-off ij) (zero-prod (idM i i) c (idM s j) (inj₂ (idM-off (λ e → js (sym e))))))
                              (QP.+-identityˡ 0ℚ)))
...   | no id | _ = ⊥-elim (nz (trans (cong₂ Q._+_ (idM-off ij) (zero-prod (idM i d) c (idM s j) (inj₁ (idM-off id))))
                              (QP.+-identityˡ 0ℚ)))

------------------------------------------------------------------------
-- Invariance.

shear-forward : ∀ {m n k} t (h : Fin m → ℤ) (g : Fin n → ℤ) (d s : Fin m) (c : ℚ) (A : Matrix m n) →
  ¬ d ≡ s → Compatible t h d s c →
  (I : Fin k → Fin m) (J : Fin k → Fin n) (nz : det (λ a b → (elem d s c · A) (I a) (J b)) ≢ 0ℚ) →
  LeftReach t h h g (elem d s c · A) A I J nz
shear-forward t h g d s c A ds comp = left-reach t h h g (elem d s c) A (shear-entry t h d s c ds comp)

shear-back : ∀ {m n k} t (h : Fin m → ℤ) (g : Fin n → ℤ) (d s : Fin m) (c : ℚ) (A : Matrix m n) →
  ¬ d ≡ s → Compatible t h d s c →
  (I : Fin k → Fin m) (J : Fin k → Fin n) (nz : det (λ a b → A (I a) (J b)) ≢ 0ℚ) →
  LeftReach t h h g A (elem d s c · A) I J nz
shear-back t h g d s c A ds comp I J nz = finish
  (left-reach t h h g (elem d s (Q.- c)) (elem d s c · A) (shear-entry t h d s (Q.- c) ds comp′) I J nz′)
  where
  B = elem d s (Q.- c) · (elem d s c · A)
  eq : det (λ a b → B (I a) (J b)) ≡ det (λ a b → A (I a) (J b))
  eq = det-cong (λ a b → shear-cancel d s c A (λ e → ds (sym e)) (I a) (J b))
  nz′ : det (λ a b → B (I a) (J b)) ≢ 0ℚ
  nz′ e = nz (trans (sym eq) e)
  comp′ : Compatible t h d s (Q.- c)
  comp′ nc′ = subst (λ z → h d ≤ h s + + t * z) (sym (trans (v-cong refl nc′ (neg≢0 nc)) (v-neg c nc))) (comp nc)
    where
    nc : c ≢ 0ℚ
    nc e = nc′ (trans (cong Q.-_ e) refl)
  finish : LeftReach t h h g B (elem d s c · A) I J nz′ → LeftReach t h h g A (elem d s c · A) I J nz
  finish (K , nK , le) = K , nK , subst (_≤ score t h g (elem d s c · A) K J nK)
    (cong (λ z → ΣF (λ a → h (I a)) + ΣF (λ b → g (J b)) - + t * z) (v-cong eq nz′ nz)) le
