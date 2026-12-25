{-# OPTIONS --safe --without-K #-}
-- Clearing by (1 − T)^L: the signed binomial multiplier and the finite Laurent residual.
--
-- On coefficient sequences ℤ → ℤ, multiplication by 1 − T is the backward
-- difference Δ f s = f s − f (s − 1) (`FermionKernel.Δ`). Hence multiplication
-- by (1 − T)^L is `iterate Δ L`, and
--
--   Δ^L f s = Σ_{a=0}^{L} multiplier L a · f (s − a),   multiplier L a = (−1)^a C(L,a)
--
-- (`iterate-Δ-sum`; the binomial theorem is `FiniteDifference.Δ^-formula`).
-- Padding with zero terms gives any H ≥ L (`iterate-Δ-sum-pad`).
--
-- A Laurent residual P is a finite list of (degree, coefficient) pairs. The
-- coefficient of Q·P at s is `act P f s = Σ_{(t,c)∈P} f (s − t) · c`, where f is the
-- coefficient sequence of Q. Clearing commutes with the action
-- (`iterate-act`), and Δ^L f s reads f only on the window s − a, 0 ≤ a ≤ L
-- (`iterate-Δ-agree`). So if two truncated coefficient sequences agree with
-- numerator-scaled kernels on the finite window of P (`Agree`, the explicit
-- replacement of the Lean filter "eventually in N"), then
--
--   partial pole order k ≤ L:  Δ^L (act P p) s − Δ^L (act P q) s = 0     (`clear-partial`)
--   one pole left, k = L + 1:  … = a · Σ_{(t,c)∈P} c                    (`clear-full`).
--
-- `agree-from-cut` turns a cutoff function into `Agree` for all N ≥ `bound`.
--
-- Source: constructive counterparts of `iterate_kernelDifference_eq_sum`,
-- `iterate_kernelDifference_eq_fin_sum`, `coeff_clear_pow_multiplier`
-- (WickMultiplier.lean) and `laurentAction`, `coeff_clear_pow`,
-- `eventually_coeff_clear_residual`, `iterate_kernelDifference_const_mul`,
-- `laurentAction_const_mul`, `eventually_coeff_clear_partial`,
-- `eventually_coeff_clear_full` (WickClear.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickMultiplier.lean
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickClear.lean
-- A Laurent polynomial is its coefficient function, so `coeff_clear_pow` holds by
-- definition of Δ; the cutoff N and the filter `atTop` become the hypothesis `Agree`.
module Arithmetic.FermionClear where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; -_; _*_; _^_; 0ℤ; 1ℤ; -1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
import Relation.Binary
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≗_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Probability.FixedWeight using (choose; choose-above)
open import Arithmetic.FermionKernel using (F; R; Δ; partial-cancellation; full-delta)
open import Polynomial.BoundedSum ℤP.+-*-commutativeRing using (sumN; sumN-cong; sumN-zero)
open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid ℤP.+-*-commutativeRing) using () renaming (_×_ to _×ℤ_)
import Arithmetic.WeightedPolynomial as WP
import Arithmetic.FiniteDifference ℤP.+-*-commutativeRing as FD

open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:*_; _:=_)

------------------------------------------------------------------------
-- The signed binomial multiplier

multiplier : ℕ → ℕ → ℤ
multiplier L a = -1ℤ ^ a * + choose L a

private
  choose≡ : ∀ n k → choose n k ≡ WP.choose n k
  choose≡ n zero = refl
  choose≡ zero (suc k) = refl
  choose≡ (suc n) (suc k) = cong₂ ℕ._+_ (choose≡ n k) (choose≡ n (suc k))

  sgn≡ : ∀ a → FD.sgn a ≡ -1ℤ ^ a
  sgn≡ zero = refl
  sgn≡ (suc a) = trans (cong -_ (sgn≡ a))
    (solve 1 (λ x → :- x := (:- con 1ℤ) :* x) refl (-1ℤ ^ a))

  ×1≡ : ∀ n → (n ×ℤ 1ℤ) ≡ + n
  ×1≡ zero = refl
  ×1≡ (suc n) = trans (cong (λ x → 1ℤ + x) (×1≡ n)) (sym (ℤP.pos-+ 1 n))

  Δ≗ : ∀ f s → FD.Δ f s ≡ Δ f s
  Δ≗ f s = cong (λ x → f s - f x) (ℤP.+-comm -1ℤ s)

  Δ-cong : ∀ {g h} → g ≗ h → Δ g ≗ Δ h
  Δ-cong e s = cong₂ _-_ (e s) (e (s - 1ℤ))

  iterate-suc : ∀ L f → iterate Δ f (suc L) ≗ Δ (iterate Δ f L)
  iterate-suc zero    f s = refl
  iterate-suc (suc L) f = iterate-suc L (Δ f)

  iter≗ : ∀ L f → FD.Δ^ L f ≗ iterate Δ f L
  iter≗ zero f s = refl
  iter≗ (suc L) f s = trans (Δ≗ (FD.Δ^ L f) s) (trans (Δ-cong (iter≗ L f) s) (sym (iterate-suc L f s)))

------------------------------------------------------------------------
-- Δ^L is the multiplier convolution

summand : ℕ → (ℤ → ℤ) → ℤ → ℕ → ℤ
summand L f s a = multiplier L a * f (s - + a)

-- Lean `iterate_kernelDifference_eq_sum` and `coeff_clear_pow_multiplier`.
iterate-Δ-sum : ∀ L f s → iterate Δ f L s ≡ sumN (suc L) (summand L f s)
iterate-Δ-sum L f s = trans (sym (iter≗ L f s)) (trans (FD.Δ^-formula L f s)
  (sumN-cong (suc L) (λ a _ → term≡ a)))
  where
  term≡ : ∀ a → FD.term L f s a ≡ summand L f s a
  term≡ a = cong₂ _*_
    (cong₂ _*_ (sgn≡ a) (trans (×1≡ (WP.choose L a)) (cong +_ (sym (choose≡ L a)))))
    (cong f (FD.↓≡- s a))

private
  multiplier-above : ∀ L a → L < a → multiplier L a ≡ 0ℤ
  multiplier-above L a L<a = trans (cong (λ n → -1ℤ ^ a * + n) (choose-above L a L<a)) (ℤP.*-zeroʳ (-1ℤ ^ a))

  -- Terms beyond the L-th vanish, so extra summands do not change the sum.
  pad : ∀ L o f s →
        sumN (o ℕ.+ suc L) (summand L f s) ≡
        sumN (suc L) (summand L f s)
  pad L zero    f s = refl
  pad L (suc o) f s =
    trans (cong₂ _+_ (pad L o f s)
                     (trans (cong (_* f (s - + (o ℕ.+ suc L))) (multiplier-above L (o ℕ.+ suc L) (ℕP.m≤n+m (suc L) o)))
                            (ℤP.*-zeroˡ (f (s - + (o ℕ.+ suc L))))))
          (ℤP.+-identityʳ _)

-- Lean `iterate_kernelDifference_eq_fin_sum`: sum to any H ≥ L.
iterate-Δ-sum-pad : ∀ {L H} → L ≤ H → ∀ f s →
  iterate Δ f L s ≡ sumN (suc H) (summand L f s)
iterate-Δ-sum-pad {L} {H} L≤H f s with ℕP.m≤n⇒∃[o]m+o≡n L≤H
... | o , refl = trans (iterate-Δ-sum L f s)
  (sym (trans (cong (λ n → sumN n (summand L f s)) (trans (cong suc (ℕP.+-comm L o)) (sym (ℕP.+-suc o L))))
              (pad L o f s)))

------------------------------------------------------------------------
-- A finite Laurent residual acting on coefficient sequences

-- (degree, coefficient) pairs of a Laurent polynomial P.
Residual : Set
Residual = List (ℤ × ℤ)

-- Coefficient of Q · P at s, where f is the coefficient sequence of Q
-- (Lean `laurentAction`, `laurentAction_coeff`).
act : Residual → (ℤ → ℤ) → ℤ → ℤ
act []            f s = 0ℤ
act ((t , c) ∷ P) f s = f (s - t) * c + act P f s

-- The sum of the coefficients of P.
sumC : Residual → ℤ
sumC []            = 0ℤ
sumC ((t , c) ∷ P) = c + sumC P

private
  iterate-cong : ∀ L {f g} → f ≗ g → iterate Δ f L ≗ iterate Δ g L
  iterate-cong zero    e = e
  iterate-cong (suc L) e = iterate-cong L (Δ-cong e)

  act-ext : ∀ P {f g} → f ≗ g → ∀ s → act P f s ≡ act P g s
  act-ext []            e s = refl
  act-ext ((t , c) ∷ P) e s = cong₂ _+_ (cong (_* c) (e (s - t))) (act-ext P e s)

  lin : ∀ x y c a b → (x * c + a) - (y * c + b) ≡ (x - y) * c + (a - b)
  lin = solve 5 (λ x y c a b → ((x :* c) :+ a) :- ((y :* c) :+ b) := ((x :- y) :* c) :+ (a :- b)) refl

-- Δ commutes with the action of a residual.
act-Δ : ∀ P f → Δ (act P f) ≗ act P (Δ f)
act-Δ []            f s = refl
act-Δ ((t , c) ∷ P) f s =
  trans (cong₂ (λ u v → (f (s - t) * c + act P f s) - (f u * c + v)) shift refl)
  (trans (lin (f (s - t)) (f ((s - t) - 1ℤ)) c (act P f s) (act P f (s - 1ℤ)))
         (cong (λ d → (f (s - t) - f ((s - t) - 1ℤ)) * c + d) (act-Δ P f s)))
  where
  shift : (s - 1ℤ) - t ≡ (s - t) - 1ℤ
  shift = solve 2 (λ x y → (x :- con 1ℤ) :- y := (x :- y) :- con 1ℤ) refl s t

-- Clearing commutes with the action (Lean `eventually_coeff_clear_residual`, exact part).
iterate-act : ∀ L P f → iterate Δ (act P f) L ≗ act P (iterate Δ f L)
iterate-act zero    P f s = refl
iterate-act (suc L) P f s =
  trans (iterate-cong L (act-Δ P f) s) (iterate-act L P (Δ f) s)

-- Δ^L f s reads f only on the window s, s − 1, …, s − L.
iterate-Δ-agree : ∀ L {f g} s → (∀ a → a ≤ L → f (s - + a) ≡ g (s - + a)) →
                  iterate Δ f L s ≡ iterate Δ g L s
iterate-Δ-agree L {f} {g} s e = trans (iterate-Δ-sum L f s)
  (trans (sumN-cong (suc L) (λ a a<1+L → cong (multiplier L a *_) (e a (ℕP.≤-pred a<1+L))))
         (sym (iterate-Δ-sum L g s)))

-- Lean `iterate_kernelDifference_const_mul`.
iterate-const : ∀ a L f → iterate Δ (λ s → a * f s) L ≗ λ s → a * iterate Δ f L s
iterate-const a zero    f s = refl
iterate-const a (suc L) f s =
  trans (iterate-cong L (λ s′ → solve 3 (λ x y z → x :* y :- x :* z := x :* (y :- z)) refl a (f s′) (f (s′ - 1ℤ))) s)
        (iterate-const a L (Δ f) s)

-- Lean `laurentAction_const_mul`.
act-const : ∀ a P f s → act P (λ s′ → a * f s′) s ≡ a * act P f s
act-const a []            f s = sym (ℤP.*-zeroʳ a)
act-const a ((t , c) ∷ P) f s = trans (cong (λ v → a * f (s - t) * c + v) (act-const a P f s))
  (solve 4 (λ x y z w → x :* y :* z :+ x :* w := x :* (y :* z :+ w)) refl a (f (s - t)) c (act P f s))

-- Agreement of two sequences on the window of every residual degree.
Agree : ℕ → Residual → ℤ → (ℤ → ℤ) → (ℤ → ℤ) → Set
Agree L P s f g = All (λ { (t , _) → ∀ a → a ≤ L → f ((s - t) - + a) ≡ g ((s - t) - + a) }) P

private
  act-agree : ∀ L P {f g} s → Agree L P s f g →
              act P (iterate Δ f L) s ≡ act P (iterate Δ g L) s
  act-agree L []            s []       = refl
  act-agree L ((t , c) ∷ P) s (e ∷ es) =
    cong₂ _+_ (cong (_* c) (iterate-Δ-agree L (s - t) e)) (act-agree L P s es)

  act-sub : ∀ P f g s → act P f s - act P g s ≡ act P (λ s′ → f s′ - g s′) s
  act-sub []            f g s = refl
  act-sub ((t , c) ∷ P) f g s = trans (lin (f (s - t)) (g (s - t)) c (act P f s) (act P g s))
    (cong (λ d → (f (s - t) - g (s - t)) * c + d) (act-sub P f g s))

  mul-sub : ∀ a x y → a * x - a * y ≡ a * (x - y)
  mul-sub = solve 3 (λ a x y → a :* x :- a :* y := a :* (x :- y)) refl

-- The cleared difference of two truncated products with a common residual, in terms of
-- the cleared kernels (Lean `eventually_coeff_clear_residual_const_mul`, subtracted).
clear-diff : ∀ L P a f g p q s → Agree L P s p (λ s′ → a * f s′) → Agree L P s q (λ s′ → a * g s′) →
  iterate Δ (act P p) L s - iterate Δ (act P q) L s ≡
  a * act P (λ s′ → iterate Δ f L s′ - iterate Δ g L s′) s
clear-diff L P a f g p q s hp hq =
  trans (cong₂ _-_ (side p f hp) (side q g hq))
  (trans (mul-sub a (act P (iterate Δ f L) s) (act P (iterate Δ g L) s))
         (cong (a *_) (act-sub P (iterate Δ f L) (iterate Δ g L) s)))
  where
  side : ∀ p f → Agree L P s p (λ s′ → a * f s′) → iterate Δ (act P p) L s ≡ a * act P (iterate Δ f L) s
  side p f h = trans (iterate-act L P p s)
    (trans (act-agree L P s h)
      (trans (act-ext P (iterate-const a L f) s) (act-const a P (iterate Δ f L) s)))

-- Lean `eventually_coeff_clear_partial`: pole order k ≤ L cancels.
clear-partial : ∀ {L k} → k ≤ L → ∀ P a p q s →
  Agree L P s p (λ s′ → a * F k s′) → Agree L P s q (λ s′ → a * R k s′) →
  iterate Δ (act P p) L s - iterate Δ (act P q) L s ≡ 0ℤ
clear-partial {L} {k} k≤L P a p q s hp hq =
  trans (clear-diff L P a (F k) (R k) p q s hp hq)
  (trans (cong (a *_) (trans (act-ext P (λ s′ → trans (cong (_- iterate Δ (R k) L s′) (partial-cancellation L k k≤L s′))
                                                          (ℤP.+-inverseʳ (iterate Δ (R k) L s′))) s)
                              (act-zero P s)))
         (ℤP.*-zeroʳ a))
  where
  act-zero : ∀ P s → act P (λ _ → 0ℤ) s ≡ 0ℤ
  act-zero []            s = refl
  act-zero ((t , c) ∷ P) s = cong₂ _+_ (ℤP.*-zeroˡ c) (act-zero P s)

-- Lean `eventually_coeff_clear_full`: one pole left gives a · Σ c.
clear-full : ∀ {L} P a p q s →
  Agree L P s p (λ s′ → a * F (suc L) s′) → Agree L P s q (λ s′ → a * R (suc L) s′) →
  iterate Δ (act P p) L s - iterate Δ (act P q) L s ≡ a * sumC P
clear-full {L} P a p q s hp hq =
  trans (clear-diff L P a (F (suc L)) (R (suc L)) p q s hp hq)
  (cong (a *_) (trans (act-ext P (full-delta L) s) (act-one P s)))
  where
  act-one : ∀ P s → act P (λ _ → 1ℤ) s ≡ sumC P
  act-one []            s = refl
  act-one ((t , c) ∷ P) s = cong₂ _+_ (ℤP.*-identityˡ c) (act-one P s)

------------------------------------------------------------------------
-- Explicit cutoffs
--
-- Lean states coefficientwise stabilization as `∀ᶠ N in atTop`. Here a cutoff function
-- `cut` says that the truncation `p N` agrees with `g` at s′ from N ≥ cut s′ on.
-- Then `Agree` holds for all N ≥ `bound`, the maximum of `cut` over the finite window.

private
  _⊔_ = ℕ._⊔_

-- Largest cutoff on x, x − 1, …, x − L.
window : (ℤ → ℕ) → ℕ → ℤ → ℕ
window cut zero    x = cut x
window cut (suc L) x = window cut L x ⊔ cut (x - + suc L)

-- Largest cutoff on the windows of all degrees of P at s.
bound : (ℤ → ℕ) → ℕ → Residual → ℤ → ℕ
bound cut L []            s = 0
bound cut L ((t , c) ∷ P) s = window cut L (s - t) ⊔ bound cut L P s

private
  window-ok : ∀ cut L x N → window cut L x ℕ.≤ N → ∀ a → a ≤ L → cut (x - + a) ℕ.≤ N
  window-ok cut zero    x N w zero    z≤n = subst (λ y → cut y ℕ.≤ N) (sym (ℤP.+-identityʳ x)) w
  window-ok cut (suc L) x N w a       a≤   with ℕP.<-cmp a (suc L)
  ... | Relation.Binary.tri< a<L _ _ = window-ok cut L x N (ℕP.≤-trans (ℕP.m≤m⊔n _ _) w) a (ℕP.≤-pred a<L)
  ... | Relation.Binary.tri≈ _ refl _ = ℕP.≤-trans (ℕP.m≤n⊔m _ _) w
  ... | Relation.Binary.tri> _ _ L<a = ⊥-elim (ℕP.<⇒≱ L<a a≤)

-- Above `bound`, truncations agree with the kernel on the whole window.
agree-from-cut : ∀ cut L P s (p : ℕ → ℤ → ℤ) (g : ℤ → ℤ) →
  (∀ s′ N → cut s′ ℕ.≤ N → p N s′ ≡ g s′) → ∀ N → bound cut L P s ℕ.≤ N → Agree L P s (p N) g
agree-from-cut cut L []            s p g h N b = []
agree-from-cut cut L ((t , c) ∷ P) s p g h N b =
  (λ a a≤ → h _ N (window-ok cut L (s - t) N (ℕP.≤-trans (ℕP.m≤m⊔n _ _) b) a a≤))
  ∷ agree-from-cut cut L P s p g h N (ℕP.≤-trans (ℕP.m≤n⊔m _ _) b)
