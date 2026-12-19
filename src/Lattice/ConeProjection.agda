{-# OPTIONS --safe --without-K #-}
-- Projection certificates on an integral apartment.
--
-- A point p of a set C ⊆ ℤⁿ is a *closest point* to x if ‖x − p‖² ≤ ‖x − y‖² for every y ∈ C. The variational
-- inequality
--     ⟪ x − p , y − p ⟫ ≤ 0   for all y ∈ C                                                            (`VI`)
-- is a certificate for this: it implies minimality (`vi⇒closest`), it determines p uniquely (`vi-unique`), and two
-- such projections move no faster than their sources (`firm`, firm nonexpansiveness). When C is a cone — closed under
-- doubling and containing 0 — the certificate also gives the two identities Cornut uses,
--     ⟪ x − p , p ⟫ = 0        (`cone-orthogonal`)        ⟪ x , y ⟫ ≤ ⟪ p , y ⟫ for y ∈ C   (`cone-bound`).
--
-- Everything here is proved with ring identities and the order of ℤ only: no division, no square roots, no
-- completeness. So the statements hold verbatim over any ordered commutative ring, and a projection found by any means
-- (for example by the pool-adjacent-violators algorithm on the decreasing chamber) can be certified by checking one
-- inequality per generator of C.
--
-- Not proved here: the converse (a closest point satisfies the variational inequality), which needs a dense order —
-- over ℤ it is false, since one cannot scale the test direction down. Also not proved: Cauchy–Schwarz, hence the
-- unsquared nonexpansiveness ‖p − p′‖ ≤ ‖x − x′‖; `firm` is the ring-only sharpening of it.
-- Reference: C. Cornut, "Mazur's Inequality and Laffaille's Theorem", the metric projection onto a closed convex cone
-- in an apartment; the variational inequality is the standard characterization (Hilbert projection theorem).
module Lattice.ConeProjection where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _-_; _*_; -_; 0ℤ; _≤_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ using (sumZ; sumZ-cong; sumZ-add; sumZ-scale; sumZ-sub)

-- Vectors are functions on indices; only the first n values are used.
Vec : Set
Vec = ℕ → ℤ

infixl 6 _⊖_
_⊖_ : Vec → Vec → Vec
(x ⊖ y) i = x i - y i

private
  nonneg-sq : ∀ x → 0ℤ ≤ x → 0ℤ ≤ x * x
  nonneg-sq x h = ZP.≤-trans (ℤ.+≤+ ℕ.z≤n)
    (ZP.≤-reflexive (PE.trans (ZP.pos-* ℤ.∣ x ∣ ℤ.∣ x ∣) (PE.cong₂ _*_ e e)))
    where e : + ℤ.∣ x ∣ ≡ x
          e = ZP.0≤i⇒+∣i∣≡i h

  square-nonneg : ∀ x → 0ℤ ≤ x * x
  square-nonneg x = [ nonneg-sq x , neg ]′ (ZP.≤-total 0ℤ x)
    where
    neg : x ≤ 0ℤ → 0ℤ ≤ x * x
    neg h = ZP.≤-trans (nonneg-sq (- x) (ZP.neg-mono-≤ h)) (ZP.≤-reflexive (r x))
      where r : ∀ a → (- a) * (- a) ≡ a * a
            r = solve-∀

  square-zero : ∀ x → x * x ≡ 0ℤ → x ≡ 0ℤ
  square-zero (+ zero) e = PE.refl
  square-zero (+ suc m) ()
  square-zero -[1+ m ] ()

  sumZ-nonneg : ∀ n f → (∀ i → i <ₙ n → 0ℤ ≤ f i) → 0ℤ ≤ sumZ n f
  sumZ-nonneg zero f h = ZP.≤-refl
  sumZ-nonneg (suc n) f h = ZP.≤-trans (ZP.≤-reflexive (PE.sym (ZP.+-identityʳ 0ℤ)))
    (ZP.+-mono-≤ (sumZ-nonneg n f (λ i lt → h i (NP.m<n⇒m<1+n lt))) (h n (NP.n<1+n n)))

  -- A sum of nonnegative terms vanishes only if every term does.
  sumZ-zero : ∀ n f → (∀ i → i <ₙ n → 0ℤ ≤ f i) → sumZ n f ≡ 0ℤ → ∀ i → i <ₙ n → f i ≡ 0ℤ
  sumZ-zero (suc n) f h e i lt = pick (NP.m<1+n⇒m<n∨m≡n lt)
    where
    sub : ∀ j → j <ₙ n → 0ℤ ≤ f j
    sub j lt′ = h j (NP.m<n⇒m<1+n lt′)
    last : f n ≡ 0ℤ
    last = ZP.≤-antisym (ZP.≤-trans (ZP.≤-reflexive (PE.sym (ZP.+-identityˡ (f n))))
      (ZP.≤-trans (ZP.+-monoˡ-≤ (f n) (sumZ-nonneg n f sub)) (ZP.≤-reflexive e)))
      (h n (NP.n<1+n n))
    init : sumZ n f ≡ 0ℤ
    init = ZP.≤-antisym (ZP.≤-trans (ZP.≤-reflexive (PE.sym (ZP.+-identityʳ (sumZ n f))))
      (ZP.≤-trans (ZP.+-monoʳ-≤ (sumZ n f) (ZP.≤-reflexive (PE.sym last))) (ZP.≤-reflexive e)))
      (sumZ-nonneg n f sub)
    pick : (i <ₙ n) ⊎ (i ≡ n) → f i ≡ 0ℤ
    pick (inj₁ lt′) = sumZ-zero n f sub init i lt′
    pick (inj₂ PE.refl) = last

module _ (n : ℕ) where

  -- The inner product and the squared norm.
  ⟪_,_⟫ : Vec → Vec → ℤ
  ⟪ x , y ⟫ = sumZ n (λ i → x i * y i)

  ‖_‖² : Vec → ℤ
  ‖ x ‖² = ⟪ x , x ⟫

  norm-nonneg : ∀ x → 0ℤ ≤ ‖ x ‖²
  norm-nonneg x = sumZ-nonneg n _ (λ i _ → square-nonneg (x i))

  -- A vanishing norm means a vanishing vector, on the range that is used.
  norm-zero : ∀ x → ‖ x ‖² ≡ 0ℤ → ∀ i → i <ₙ n → x i ≡ 0ℤ
  norm-zero x e i lt = square-zero (x i) (sumZ-zero n _ (λ j _ → square-nonneg (x j)) e i lt)

  -- Bilinearity, in the forms used below.
  ⟪⟫-comm : ∀ x y → ⟪ x , y ⟫ ≡ ⟪ y , x ⟫
  ⟪⟫-comm x y = sumZ-cong n (λ i _ → ZP.*-comm (x i) (y i))

  ⟪⟫-subˡ : ∀ x y z → ⟪ x ⊖ y , z ⟫ ≡ ⟪ x , z ⟫ - ⟪ y , z ⟫
  ⟪⟫-subˡ x y z = PE.trans (sumZ-cong n (λ i _ → dist (x i) (y i) (z i))) (sumZ-sub n _ _)
    where dist : ∀ a b c → (a - b) * c ≡ a * c - b * c
          dist = solve-∀

  ⟪⟫-subʳ : ∀ x y z → ⟪ x , y ⊖ z ⟫ ≡ ⟪ x , y ⟫ - ⟪ x , z ⟫
  ⟪⟫-subʳ x y z = PE.trans (⟪⟫-comm x (y ⊖ z))
    (PE.trans (⟪⟫-subˡ y z x) (PE.cong₂ _-_ (⟪⟫-comm y x) (⟪⟫-comm z x)))

  -- The polarization identity for the squared distance.
  expand : ∀ a b → ‖ a ⊖ b ‖² ≡ (‖ a ‖² - (+ 2) * ⟪ a , b ⟫) + ‖ b ‖²
  expand a b = PE.trans (sumZ-cong n (λ i _ → term (a i) (b i)))
    (PE.trans (sumZ-add n (λ i → a i * a i - (+ 2) * (a i * b i)) (λ i → b i * b i))
      (PE.cong (_+ ‖ b ‖²) (PE.trans (sumZ-sub n (λ i → a i * a i) (λ i → (+ 2) * (a i * b i)))
        (PE.cong (λ t → ‖ a ‖² - t) (sumZ-scale n (+ 2) (λ i → a i * b i))))))
    where term : ∀ p q → (p - q) * (p - q) ≡ (p * p - (+ 2) * (p * q)) + q * q
          term = solve-∀

  -- Rewriting a difference through a base point.
  through : ∀ x y p → ‖ x ⊖ y ‖² ≡ ‖ (x ⊖ p) ⊖ (y ⊖ p) ‖²
  through x y p = sumZ-cong n (λ i _ → shift (x i) (y i) (p i))
    where shift : ∀ a b c → (a - b) * (a - b) ≡ ((a - c) - (b - c)) * ((a - c) - (b - c))
          shift = solve-∀

  ------------------------------------------------------------------------
  -- The variational inequality as a certificate

  -- C is a set of points; `VI x p` says p is a projection certificate for x.
  VI : (Vec → Set) → Vec → Vec → Set
  VI C x p = ∀ y → C y → ⟪ x ⊖ p , y ⊖ p ⟫ ≤ 0ℤ

  -- A certified point is a closest point.
  vi⇒closest : ∀ (C : Vec → Set) x p → VI C x p → ∀ y → C y → ‖ x ⊖ p ‖² ≤ ‖ x ⊖ y ‖²
  vi⇒closest C x p vi y cy = ZP.≤-trans bound (ZP.≤-reflexive (PE.sym (PE.trans (through x y p) (expand (x ⊖ p) (y ⊖ p)))))
    where
    drop : 0ℤ ≤ - ((+ 2) * ⟪ x ⊖ p , y ⊖ p ⟫)
    drop = ZP.neg-mono-≤ (ZP.≤-trans (ZP.*-monoˡ-≤-nonNeg (+ 2) (vi y cy)) (ZP.≤-reflexive (ZP.*-zeroʳ (+ 2))))
    step₁ : ‖ x ⊖ p ‖² ≤ ‖ x ⊖ p ‖² - (+ 2) * ⟪ x ⊖ p , y ⊖ p ⟫
    step₁ = ZP.≤-trans (ZP.≤-reflexive (PE.sym (ZP.+-identityʳ ‖ x ⊖ p ‖²))) (ZP.+-monoʳ-≤ ‖ x ⊖ p ‖² drop)
    bound : ‖ x ⊖ p ‖² ≤ (‖ x ⊖ p ‖² - (+ 2) * ⟪ x ⊖ p , y ⊖ p ⟫) + ‖ y ⊖ p ‖²
    bound = ZP.≤-trans (ZP.≤-trans step₁ (ZP.≤-reflexive (PE.sym (ZP.+-identityʳ mid))))
      (ZP.+-monoʳ-≤ mid (norm-nonneg (y ⊖ p)))
      where mid = ‖ x ⊖ p ‖² - (+ 2) * ⟪ x ⊖ p , y ⊖ p ⟫

  -- Two certified points for the same x agree.
  vi-unique : ∀ (C : Vec → Set) x p q → C p → C q → VI C x p → VI C x q → ∀ i → i <ₙ n → p i ≡ q i
  vi-unique C x p q cp cq vp vq i lt = PE.sym (ZP.i-j≡0⇒i≡j _ _ (norm-zero (q ⊖ p) vanishes i lt))
    where
    split : ‖ q ⊖ p ‖² ≡ ⟪ x ⊖ p , q ⊖ p ⟫ - ⟪ x ⊖ q , q ⊖ p ⟫
    split = PE.trans (sumZ-cong n (λ j _ → ring (x j) (p j) (q j))) (sumZ-sub n _ _)
      where ring : ∀ a b c → (c - b) * (c - b) ≡ (a - b) * (c - b) - (a - c) * (c - b)
            ring = solve-∀
    flipped : - ⟪ x ⊖ q , p ⊖ q ⟫ ≡ ⟪ x ⊖ q , q ⊖ p ⟫
    flipped = PE.trans (PE.cong (-_) (PE.sym (ZP.*-identityˡ _)))
      (PE.trans (ZP.neg-distribˡ-* (+ 1) _)
        (PE.trans (PE.sym (sumZ-scale n (- (+ 1)) (λ j → (x j - q j) * (p j - q j))))
          (sumZ-cong n (λ j _ → ring (x j) (p j) (q j)))))
      where ring : ∀ a b c → - (+ 1) * ((a - c) * (b - c)) ≡ (a - c) * (c - b)
            ring = solve-∀
    nonneg₂ : 0ℤ ≤ ⟪ x ⊖ q , q ⊖ p ⟫
    nonneg₂ = ZP.≤-trans (ZP.neg-mono-≤ (vq p cp)) (ZP.≤-reflexive flipped)
    vanishes : ‖ q ⊖ p ‖² ≡ 0ℤ
    vanishes = ZP.≤-antisym
      (ZP.≤-trans (ZP.≤-reflexive split) (ZP.+-mono-≤ (vp q cq) (ZP.neg-mono-≤ nonneg₂)))
      (norm-nonneg (q ⊖ p))

  -- Firm nonexpansiveness: certified projections move no further than their sources, in the squared form that needs
  -- no Cauchy–Schwarz.
  firm : ∀ (C : Vec → Set) x p x′ p′ → C p → C p′ → VI C x p → VI C x′ p′ →
    ‖ p ⊖ p′ ‖² ≤ ⟪ x ⊖ x′ , p ⊖ p′ ⟫
  firm C x p x′ p′ cp cp′ vp vp′ = ZP.i-j≤0⇒i≤j (ZP.≤-trans (ZP.≤-reflexive combine) pair≤0)
    where
    pair≤0 : ⟪ x ⊖ p , p′ ⊖ p ⟫ + ⟪ x′ ⊖ p′ , p ⊖ p′ ⟫ ≤ 0ℤ
    pair≤0 = ZP.≤-trans (ZP.+-mono-≤ (vp p′ cp′) (vp′ p cp)) (ZP.≤-reflexive (ZP.+-identityʳ 0ℤ))
    combine : ‖ p ⊖ p′ ‖² - ⟪ x ⊖ x′ , p ⊖ p′ ⟫ ≡ ⟪ x ⊖ p , p′ ⊖ p ⟫ + ⟪ x′ ⊖ p′ , p ⊖ p′ ⟫
    combine = PE.trans (PE.sym (sumZ-sub n (λ i → (p i - p′ i) * (p i - p′ i)) (λ i → (x i - x′ i) * (p i - p′ i))))
      (PE.trans (sumZ-cong n (λ i _ → ring (x i) (x′ i) (p i) (p′ i)))
        (sumZ-add n (λ i → (x i - p i) * (p′ i - p i)) (λ i → (x′ i - p′ i) * (p i - p′ i))))
      where ring : ∀ a a′ b b′ → (b - b′) * (b - b′) - (a - a′) * (b - b′)
                   ≡ (a - b) * (b′ - b) + (a′ - b′) * (b - b′)
            ring = solve-∀

  ------------------------------------------------------------------------
  -- Cones: the two identities of the projection

  -- A cone here only needs 0 and closure under doubling.
  module _ (C : Vec → Set) (zeroC : C (λ _ → 0ℤ)) (doubleC : ∀ y → C y → C (λ i → y i + y i)) where

    cone-orthogonal : ∀ x p → C p → VI C x p → ⟪ x ⊖ p , p ⟫ ≡ 0ℤ
    cone-orthogonal x p cp vi = ZP.≤-antisym upper lower
      where
      upper : ⟪ x ⊖ p , p ⟫ ≤ 0ℤ
      upper = ZP.≤-trans (ZP.≤-reflexive (PE.sym (sumZ-cong n (λ i _ → r (x i) (p i))))) (vi _ (doubleC p cp))
        where r : ∀ a b → (a - b) * ((b + b) - b) ≡ (a - b) * b
              r = solve-∀
      lower : 0ℤ ≤ ⟪ x ⊖ p , p ⟫
      lower = ZP.≤-trans (ZP.neg-mono-≤ at-zero) (ZP.≤-reflexive (ZP.neg-involutive _))
        where
        negeq : - ⟪ x ⊖ p , p ⟫ ≡ ⟪ x ⊖ p , (λ _ → 0ℤ) ⊖ p ⟫
        negeq = PE.trans (PE.cong (-_) (PE.sym (ZP.*-identityˡ _)))
          (PE.trans (ZP.neg-distribˡ-* (+ 1) _)
            (PE.trans (PE.sym (sumZ-scale n (- (+ 1)) (λ i → (x i - p i) * p i)))
              (sumZ-cong n (λ i _ → r (x i) (p i)))))
          where r : ∀ a b → - (+ 1) * ((a - b) * b) ≡ (a - b) * (0ℤ - b)
                r = solve-∀
        at-zero : - ⟪ x ⊖ p , p ⟫ ≤ 0ℤ
        at-zero = ZP.≤-trans (ZP.≤-reflexive negeq) (vi (λ _ → 0ℤ) zeroC)

    cone-bound : ∀ x p → C p → VI C x p → ∀ y → C y → ⟪ x , y ⟫ ≤ ⟪ p , y ⟫
    cone-bound x p cp vi y cy = ZP.i-j≤0⇒i≤j (ZP.≤-trans (ZP.≤-reflexive (PE.sym (⟪⟫-subˡ x p y))) step)
      where
      step : ⟪ x ⊖ p , y ⟫ ≤ 0ℤ
      step = ZP.≤-trans (ZP.≤-reflexive eq) (vi y cy)
        where
        eq : ⟪ x ⊖ p , y ⟫ ≡ ⟪ x ⊖ p , y ⊖ p ⟫
        eq = PE.sym (PE.trans (⟪⟫-subʳ (x ⊖ p) y p)
          (PE.trans (PE.cong (λ t → ⟪ x ⊖ p , y ⟫ - t) (cone-orthogonal x p cp vi)) (ZP.+-identityʳ _)))
