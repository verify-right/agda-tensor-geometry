{-# OPTIONS --safe --without-K #-}
-- Finite two-site client of the weighted-minor and prefix calculus.
--
-- Site restriction. Two binary sites, splits A, B and C = A xor B, with lines
-- (1,0), (0,1), (1,1). Every pair is a lattice basis (absolute determinant 1).
-- This is not an unrestricted rank family, a product formula, or a real integral.
--
-- Result (`finite-two-site-response`). On the undilated grades (3,3) against the
-- local grades (3,2), with valuation budget V₂ = 1:
--   * the greedy profile satisfies l_k ≤ g_k and the prefix loss is at most V
--     (`profile-≤-g`, `rank-deficient-prefix`), by `PrefixProfileBound`, which is
--     the bound `PrefixMatrixBound.Greedy.profile-≤-g` specialises;
--   * one positive clearing factor 2, fed to `WeightedPrefixAbel.weighted-prefix`
--     through `PrefixProfileBound.weighted-upper`, bounds the weighted slope defect;
--   * the same grades, and no second base, satisfy the hinge comparison and one
--     nonnegative hinge transfer (`HingeFunctional`);
--   * base q = 2/1 serves every pair of integer grades (`one-base`), the cleared
--     form of q^j − q^i ≤ (j − i) q^j (1 − 1/q);
--   * the scalar pivot loss 2¹ divides the determinant 2 (`product-divides`);
--   * the empty profile is equality;
--   * one integer noise per split cannot realise a tied frame whose two noises differ
--     (`tied-scalar-noise-fails`).
-- The exponential row hypothesis is instantiated by this integer budget V. Log 2 is
-- not used. No normal-convergence claim.
-- Source: Murota, Discrete Convex Analysis, §5.2; Apostol, Mathematical Analysis,
-- 2nd ed., Thm. 8.27. The two-site shapes are the finite fragment recorded for
-- gln 9924a353b, GaussianModel, without that development's analytic hypotheses.
module Arithmetic.FiniteMinorClient where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; ∣_∣; 0ℤ; +≤+)
  renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_; _-_ to _-ᶻ_; _≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.List.Base using (_∷_; [])
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Nat.Divisibility using (_∣_; divides; 1∣_)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Finite.SumZ using (sumZ)
open import Arithmetic.WeightedMinorComparison using (module Comparison)
open import Arithmetic.PrefixProfileBound as PP using (weighted-upper; l≤g; prefix-bound)
open import Arithmetic.HingeFunctional using (hinge-dominates; transfer; Phi)
open import Arithmetic.HingeComparison using (hinge)

------------------------------------------------------------------------
-- Lines of the three splits. C is A xor B.

lineA lineB lineC : ℤ × ℤ
lineA = (+ 1 , + 0)
lineB = (+ 0 , + 1)
lineC = (+ 1 , + 1)

det2 : ℤ × ℤ → ℤ × ℤ → ℤ
det2 (x , y) (u , v) = x *ᶻ v -ᶻ y *ᶻ u

xor-pair : Bool × Bool
xor-pair = (true xor false , false xor true)

xor-split : xor-pair ≡ (true , true)
xor-split = refl

-- Two-line lift: every pair of lines has absolute determinant 1.
two-line-bases : (∣ det2 lineA lineB ∣ ≡ 1)
               × (∣ det2 lineB lineC ∣ ≡ 1)
               × (∣ det2 lineC lineA ∣ ≡ 1)
two-line-bases = refl , refl , refl

------------------------------------------------------------------------
-- One scalar noise per split. Tied pair-sums force the three noises equal.

private
  cancel-β : ∀ α β γ → (α +ᶻ β) -ᶻ (β +ᶻ γ) ≡ α -ᶻ γ
  cancel-β = solve-∀

  cancel-γ : ∀ β γ α → (β +ᶻ γ) -ᶻ (γ +ᶻ α) ≡ β -ᶻ α
  cancel-γ = solve-∀

  α≡γ : ∀ {α β γ} → α +ᶻ β ≡ β +ᶻ γ → α ≡ γ
  α≡γ {α} {β} {γ} e =
    ZP.i-j≡0⇒i≡j α γ
      (trans (sym (cancel-β α β γ))
        (trans (cong (_-ᶻ (β +ᶻ γ)) e) (ZP.+-inverseʳ (β +ᶻ γ))))

  β≡α : ∀ {α β γ} → β +ᶻ γ ≡ γ +ᶻ α → β ≡ α
  β≡α {α} {β} {γ} e =
    ZP.i-j≡0⇒i≡j β α
      (trans (sym (cancel-γ β γ α))
        (trans (cong (_-ᶻ (γ +ᶻ α)) e) (ZP.+-inverseʳ (γ +ᶻ α))))

-- Tied profiles give α ≡ β and β ≡ γ.
forces-equal : ∀ {α β γ} → α +ᶻ β ≡ β +ᶻ γ → β +ᶻ γ ≡ γ +ᶻ α → α ≡ β × β ≡ γ
forces-equal e1 e2 = sym (β≡α e2) , trans (β≡α e2) (α≡γ e1)

-- Negative statement. No integer noises make the three pair-sums equal and keep
-- the two noises of a frame distinct.
tied-scalar-noise-fails :
  ¬ Σ ℤ (λ α → Σ ℤ (λ β → Σ ℤ (λ γ →
      (α +ᶻ β ≡ β +ᶻ γ) × (β +ᶻ γ ≡ γ +ᶻ α) × (α ≢ β))))
tied-scalar-noise-fails (α , β , γ , e1 , e2 , ne) = ne (proj₁ (forces-equal e1 e2))

------------------------------------------------------------------------
-- Undilated grades g = (3,3), local profile from D = (0,3,5), budget V₂ = 1.
-- Prefix loss Σ (g − l) ≤ V is the rational form of the perturbation inequality,
-- with the exponential budget replaced by V (log 2 is not introduced).

D g V : ℕ → ℤ
D zero = + 0
D (suc zero) = + 3
D (suc (suc _)) = + 5
g zero = + 3
g (suc zero) = + 3
g (suc (suc _)) = + 0
V zero = + 0
V (suc zero) = + 0
V (suc (suc _)) = + 1

D0 : D 0 ≡ 0ℤ
D0 = refl

V0 : V 0 ≡ 0ℤ
V0 = refl

step : ∀ k → k < 2 → D (suc k) ≤ᶻ D k +ᶻ g k
step zero _ = ZP.≤-refl
step (suc zero) _ = +≤+ (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
step (suc (suc _)) (s≤s (s≤s ()))

lower : ∀ k → k ≤ 2 → sumZ k g -ᶻ V k ≤ᶻ D k
lower zero _ = ZP.≤-refl
lower (suc zero) _ = ZP.≤-refl
lower (suc (suc zero)) _ = ZP.≤-refl
lower (suc (suc (suc _))) (s≤s (s≤s ()))

profile-≤-g : ∀ k → k < 2 → D (suc k) -ᶻ D k ≤ᶻ g k
profile-≤-g = l≤g 2 D g V D0 V0 step lower

-- Rank may be deficient: the budget V₂ is positive, and the prefix loss is still ≤ V.
rank-deficient-prefix : ∀ k → k ≤ 2 →
  sumZ k g -ᶻ sumZ k (λ j → D (suc j) -ᶻ D j) ≤ᶻ V k
rank-deficient-prefix k k≤ = proj₂ (prefix-bound 2 D g V D0 V0 step lower k k≤)

-- One common positive clearing factor. The weight is constant 2, hence decreasing.
w : ℕ → ℤ
w _ = + 2

w-desc : ∀ j → j < 2 → w (suc j) ≤ᶻ w j
w-desc _ _ = ZP.≤-refl

w-end : 0ℤ ≤ᶻ w 2
w-end = +≤+ z≤n

-- Slope defect after clearing. Not an existence theorem for a rank family.
cleared-slope : sumZ 2 (λ j → w j *ᶻ (g j -ᶻ (D (suc j) -ᶻ D j)))
              ≤ᶻ sumZ 2 (λ j → w j *ᶻ (V (suc j) -ᶻ V j))
cleared-slope = weighted-upper 2 D g V D0 V0 step lower w 2 NP.≤-refl w-desc w-end

empty-profile : sumZ 0 (λ j → w j *ᶻ (g j -ᶻ (D (suc j) -ᶻ D j)))
              ≡ sumZ 0 (λ j → w j *ᶻ (V (suc j) -ᶻ V j))
empty-profile = refl

------------------------------------------------------------------------
-- One base on these undilated grades: hinge comparison, then one knot.

lam mu : ℕ → ℤ
lam zero = + 3
lam (suc zero) = + 3
lam (suc (suc _)) = + 0
mu zero = + 3
mu (suc zero) = + 2
mu (suc (suc _)) = + 0

lam-dec : ∀ {i j} → i ≤ j → lam j ≤ᶻ lam i
lam-dec {zero} {zero} _ = ZP.≤-refl
lam-dec {zero} {suc zero} _ = ZP.≤-refl
lam-dec {zero} {suc (suc _)} _ = +≤+ z≤n
lam-dec {suc zero} {zero} ()
lam-dec {suc zero} {suc zero} _ = ZP.≤-refl
lam-dec {suc zero} {suc (suc _)} _ = +≤+ z≤n
lam-dec {suc (suc _)} {zero} ()
lam-dec {suc (suc _)} {suc zero} (s≤s ())
lam-dec {suc (suc _)} {suc (suc _)} _ = ZP.≤-refl

mu-dec : ∀ {i j} → i ≤ j → mu j ≤ᶻ mu i
mu-dec {zero} {zero} _ = ZP.≤-refl
mu-dec {zero} {suc zero} _ = +≤+ (s≤s (s≤s z≤n))
mu-dec {zero} {suc (suc _)} _ = +≤+ z≤n
mu-dec {suc zero} {zero} ()
mu-dec {suc zero} {suc zero} _ = ZP.≤-refl
mu-dec {suc zero} {suc (suc _)} _ = +≤+ z≤n
mu-dec {suc (suc _)} {zero} ()
mu-dec {suc (suc _)} {suc zero} (s≤s ())
mu-dec {suc (suc _)} {suc (suc _)} _ = ZP.≤-refl

grade-dom : ∀ k → k ≤ 2 → sumZ k mu ≤ᶻ sumZ k lam
grade-dom zero _ = ZP.≤-refl
grade-dom (suc zero) _ = ZP.≤-refl
grade-dom (suc (suc zero)) _ = +≤+ (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
grade-dom (suc (suc (suc _))) (s≤s (s≤s ()))

-- A single comparison of hinges. The base is not changed with the knot.
supporting-line : ∀ h → hinge mu h mu-dec 2 ≤ᶻ hinge lam h lam-dec 2
supporting-line = hinge-dominates lam mu lam-dec mu-dec 2 grade-dom

one-knot : sumZ 2 (λ i → Phi (+ 0) ((1 , + 0) ∷ []) (mu i))
         ≤ᶻ sumZ 2 (λ i → Phi (+ 0) ((1 , + 0) ∷ []) (lam i))
one-knot = transfer lam mu 2 supporting-line (+ 0) ((1 , + 0) ∷ [])

------------------------------------------------------------------------
-- Same base q = 2/1 on every pair of integer exponents, not a second base.
-- Cleared form of q^j − q^i ≤ (j − i) q^j (1 − 1/q).

pow-gap : ∀ m → 2 * (2 ^ m ∸ 1) ≤ m * 2 ^ m
pow-gap zero = NP.≤-refl
pow-gap (suc zero) = NP.≤-refl
pow-gap (suc (suc m)) =
  NP.≤-trans (NP.*-monoʳ-≤ 2 (NP.m∸n≤m (2 ^ suc (suc m)) 1))
             (NP.*-monoˡ-≤ (2 ^ suc (suc m)) (s≤s (s≤s (z≤n {m}))))

one-base : ∀ i j → i ≤ j → 2 * (2 ^ j ∸ 2 ^ i) ≤ (j ∸ i) * 2 ^ j
one-base i j i≤j =
  NP.≤-trans (NP.≤-reflexive (trans (cong (2 *_) split) (sym (NP.*-assoc 2 (2 ^ m ∸ 1) (2 ^ i)))))
    (NP.≤-trans (NP.*-monoˡ-≤ (2 ^ i) (pow-gap m))
      (NP.≤-reflexive (trans (NP.*-assoc m (2 ^ m) (2 ^ i)) (cong (m *_) (sym expj)))))
  where
  m = j ∸ i
  expj : 2 ^ j ≡ 2 ^ m * 2 ^ i
  expj = trans (cong (2 ^_) (sym (NP.m∸n+n≡m i≤j))) (NP.^-distribˡ-+-* 2 m i)
  split : 2 ^ j ∸ 2 ^ i ≡ (2 ^ m ∸ 1) * 2 ^ i
  split = trans (cong (_∸ 2 ^ i) expj)
    (trans (cong (2 ^ m * 2 ^ i ∸_) (sym (NP.*-identityˡ (2 ^ i))))
      (sym (NP.*-distribʳ-∸ (2 ^ i) (2 ^ m) 1)))

-- Smith-section weights W_j = A^(j−L) B^(U−j) at A = 2, B = 1, L = 0, U = 2.
-- One positive ratio. The forward-difference expansion holds on this interval.
W ΔW : ℕ → ℕ
W j = 2 ^ j * 1 ^ (2 ∸ j)
ΔW j = W (suc j) ∸ W j

weight-expansion : ∀ j → j ≤ 2 →
  W j ≡ W 0 + ΔW 0 * j + (ΔW 1 ∸ ΔW 0) * (j ∸ 1)
weight-expansion zero _ = refl
weight-expansion (suc zero) _ = refl
weight-expansion (suc (suc zero)) _ = refl
weight-expansion (suc (suc (suc _))) (s≤s (s≤s ()))

------------------------------------------------------------------------
-- Scalar weighted pivot: scores (3,0) on columns of sizes 2 and 1.
-- J₀ = 3, Δ₂ = 2, loss exponent 1, and 2¹ divides 2.

x : Bool → ℤ
x true = + 3
x false = + 0

d : Bool → ℕ
d true = 2
d false = 1

v : ℕ → ℕ → ℕ
v p n with p NP.≟ 2 | n NP.≟ 2
... | yes _ | yes _ = 1
... | _ | _ = 0

vdiv : ∀ B p → p ^ v p (d B) ∣ d B
vdiv true p with p NP.≟ 2
... | yes refl = divides 1 refl
... | no _ = 1∣ 2
vdiv false p with p NP.≟ 2
... | yes refl = 1∣ 1
... | no _ = 1∣ 1

open Comparison x d v vdiv

two-prime : Prime 2
two-prime = from-yes (prime? 2)

-- Loss e₂ = J₀ − Δ₂ = 1, and 2¹ divides the scored column's determinant.
pivot-divides : 2 ^ 1 * 1 ∣ d true
pivot-divides = product-divides {B = true} (λ _ → + 2) (λ _ → 1) (two-prime ∷ []) ([] ∷ []) refl
  ((refl , +≤+ (s≤s (s≤s z≤n))) ∷ [])

-- The whole finite response: bases, the noise obstruction, the cleared slope defect,
-- one supporting line, one base, and the pivot divisibility.
finite-two-site-response :
  (∣ det2 lineA lineB ∣ ≡ 1) × (∣ det2 lineB lineC ∣ ≡ 1) × (∣ det2 lineC lineA ∣ ≡ 1)
  × (xor-pair ≡ (true , true))
  × (¬ Σ ℤ (λ α → Σ ℤ (λ β → Σ ℤ (λ γ →
        (α +ᶻ β ≡ β +ᶻ γ) × (β +ᶻ γ ≡ γ +ᶻ α) × (α ≢ β)))))
  × (∀ k → k < 2 → D (suc k) -ᶻ D k ≤ᶻ g k)
  × (∀ k → k ≤ 2 → sumZ k g -ᶻ sumZ k (λ j → D (suc j) -ᶻ D j) ≤ᶻ V k)
  × (sumZ 2 (λ j → w j *ᶻ (g j -ᶻ (D (suc j) -ᶻ D j)))
      ≤ᶻ sumZ 2 (λ j → w j *ᶻ (V (suc j) -ᶻ V j)))
  × (sumZ 0 (λ j → w j *ᶻ (g j -ᶻ (D (suc j) -ᶻ D j)))
      ≡ sumZ 0 (λ j → w j *ᶻ (V (suc j) -ᶻ V j)))
  × (∀ h → hinge mu h mu-dec 2 ≤ᶻ hinge lam h lam-dec 2)
  × (sumZ 2 (λ i → Phi (+ 0) ((1 , + 0) ∷ []) (mu i))
      ≤ᶻ sumZ 2 (λ i → Phi (+ 0) ((1 , + 0) ∷ []) (lam i)))
  × (∀ i j → i ≤ j → 2 * (2 ^ j ∸ 2 ^ i) ≤ (j ∸ i) * 2 ^ j)
  × (∀ j → j ≤ 2 → W j ≡ W 0 + ΔW 0 * j + (ΔW 1 ∸ ΔW 0) * (j ∸ 1))
  × (2 ^ 1 * 1 ∣ d true)
finite-two-site-response =
  proj₁ two-line-bases , proj₁ (proj₂ two-line-bases) , proj₂ (proj₂ two-line-bases)
  , xor-split , tied-scalar-noise-fails , profile-≤-g , rank-deficient-prefix
  , cleared-slope , empty-profile , supporting-line , one-knot , one-base , weight-expansion
  , pivot-divides
