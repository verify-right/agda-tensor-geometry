{-# OPTIONS --safe --without-K #-}
-- Degree and valuation bounds on polynomial products over a commutative ring.
--
-- `Deg n F`  : the coefficients of F above t^n vanish (deg F ≤ n).
-- `Low j F`  : the coefficients of F below t^j vanish (t^j ∣ F).
-- Products add the bounds (`Deg-*`, `Low-*`), powers multiply them (`Deg-pw`, `Low-pw`), and the extreme
-- coefficient of a product is the product of the extreme coefficients (`top-*`, `top-pw`, `low-*`, `low-pw`).
-- Equalities are coefficientwise (`_≈ₚ_`), as in `Polynomial.ListRing.Propositional`.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
module Arithmetic.PolynomialBounds {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Polynomial.ListRing.Propositional isRing
open import Arithmetic.HomogeneousSubstitution isRing using (pw; pw-+; Deg; Deg-tl; Deg0-const)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityˡ; +-identityʳ; zeroˡ; zeroʳ) renaming (*-identityˡ to *-idˡ)
import Ring.IntegerSolver Ring as S
open S using (_:=_; _:+_; _:*_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n; _≤_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)

-- c ^ k in the coefficient ring.
_^_ : A → ℕ → A
c ^ zero = 1#
c ^ suc k = c * (c ^ k)

Low : ℕ → Poly → Set
Low j F = ∀ i → i <ₙ j → coeff F i ≡ 0#

Deg-mono : ∀ {n n′ F} → n ≤ n′ → Deg n F → Deg n′ F
Deg-mono le d i n′<i = d i (NP.≤-<-trans le n′<i)

Low-mono : ∀ {j j′ F} → j′ ≤ j → Low j F → Low j′ F
Low-mono le l i i<j′ = l i (NP.<-≤-trans i<j′ le)

Deg-cong : ∀ {n F G} → F ≈ₚ G → Deg n F → Deg n G
Deg-cong e d i n<i = trans (sym (at e i)) (d i n<i)

Low-cong : ∀ {j F G} → F ≈ₚ G → Low j F → Low j G
Low-cong e l i i<j = trans (sym (at e i)) (l i i<j)

------------------------------------------------------------------------
-- Upper bounds.

-- A scalar multiple of G has the degree of G.
Deg-scale : ∀ {m} a G → Deg m G → Deg m (a · G)
Deg-scale a G d i m<i = trans (coeff-· a G i) (trans (cong (a *_) (d i m<i)) (zeroʳ a))

Deg-* : ∀ n m F G → Deg n F → Deg m G → Deg (n +ₙ m) (F *ₚ G)
Deg-* zero m F G dF dG = Deg-cong (≈-sym fg≈) (Deg-scale (hd F) G dG)
  where
  fg≈ : F *ₚ G ≈ₚ hd F · G
  fg≈ = ≈-trans (*-congˡ G (Deg0-const {F} dF)) (≈-trans (*-comm (const (hd F)) G) (*-const G (hd F)))
Deg-* (suc n) m F G dF dG i lt = trans (at (*-congˡ G (split F)) i)
  (trans (coeff-+ (hd F · G) (0# ∷ tl F *ₚ G) i) (trans (cong₂ _+_ first (second i lt)) (+-identityˡ 0#)))
  where
  first : coeff (hd F · G) i ≡ 0#
  first = trans (coeff-· (hd F) G i) (trans (cong (hd F *_) (dG i (NP.≤-<-trans (NP.m≤n+m m (suc n)) lt))) (zeroʳ (hd F)))
  second : ∀ i → suc n +ₙ m <ₙ i → coeff (0# ∷ tl F *ₚ G) i ≡ 0#
  second (suc i′) (s≤s lt′) = Deg-* n m (tl F) G (Deg-tl {n} {F} dF) dG i′ lt′

Deg-pw : ∀ d k F → Deg d F → Deg (k *ₙ d) (pw F k)
Deg-pw d zero F dF (suc i) lt = refl
Deg-pw d (suc k) F dF = Deg-* d (k *ₙ d) F (pw F k) dF (Deg-pw d k F dF)

-- Leading coefficient of a product.
top-* : ∀ n m F G → Deg n F → Deg m G → coeff (F *ₚ G) (n +ₙ m) ≡ coeff F n * coeff G m
top-* zero m F G dF dG = trans (at (*-congˡ G (Deg0-const {F} dF)) m)
  (trans (at (*-comm (const (hd F)) G) m) (trans (at (*-const G (hd F)) m) (trans (coeff-· (hd F) G m) refl)))
top-* (suc n) m F G dF dG = trans (at (*-congˡ G (split F)) (suc (n +ₙ m)))
  (trans (coeff-+ (hd F · G) (0# ∷ tl F *ₚ G) (suc (n +ₙ m)))
    (trans (cong₂ _+_ first (trans (top-* n m (tl F) G (Deg-tl {n} {F} dF) dG) (cong (_* coeff G m) (coeff-tl F n)))) (+-identityˡ _)))
  where
  first : coeff (hd F · G) (suc (n +ₙ m)) ≡ 0#
  first = trans (coeff-· (hd F) G (suc (n +ₙ m)))
    (trans (cong (hd F *_) (dG (suc (n +ₙ m)) (s≤s (NP.m≤n+m m n)))) (zeroʳ (hd F)))

top-pw : ∀ d k F → Deg d F → coeff (pw F k) (k *ₙ d) ≡ coeff F d ^ k
top-pw d zero F dF = refl
top-pw d (suc k) F dF = trans (top-* d (k *ₙ d) F (pw F k) dF (Deg-pw d k F dF)) (cong (coeff F d *_) (top-pw d k F dF))

------------------------------------------------------------------------
-- Lower bounds.

Low-* : ∀ {j} q F → Low j F → Low j (q *ₚ F)
Low-* [] F l i lt = refl
Low-* {j} (a ∷ q) F l i lt = trans (coeff-*-cons a q F i)
  (trans (cong₂ _+_ (trans (cong (a *_) (l i lt)) (zeroʳ a)) (tail i lt)) (+-identityˡ 0#))
  where
  tail : ∀ i → i <ₙ j → coeff (0# ∷ q *ₚ F) i ≡ 0#
  tail zero lt = refl
  tail (suc i′) lt = Low-* q F l i′ (NP.<-trans (NP.n<1+n i′) lt)

-- (0 ∷ q) · G is t · (q · G).
Low-shift : ∀ {j} q G → Low j G → Low (suc j) ((0# ∷ q) *ₚ G)
Low-shift q G l zero lt = trans (at (shift-* q G) zero) refl
Low-shift q G l (suc i) (s≤s lt) = trans (at (shift-* q G) (suc i)) (Low-* q G l i lt)

Low-pw : ∀ q k → Low k (pw (0# ∷ q) k)
Low-pw q zero i ()
Low-pw q (suc k) = Low-shift q (pw (0# ∷ q) k) (Low-pw q k)

-- The lowest coefficient of a product above a vanishing range.
low-* : ∀ {k} q S → Low k S → coeff (q *ₚ S) k ≡ hd q * coeff S k
low-* [] S l = sym (zeroˡ _)
low-* {zero} (a ∷ q) S l = trans (coeff-*-cons a q S zero) (trans (+-identityʳ _) refl)
low-* {suc k} (a ∷ q) S l = trans (coeff-*-cons a q S (suc k))
  (trans (cong (a * coeff S (suc k) +_) (Low-* q S l k (s≤s NP.≤-refl))) (+-identityʳ _))

-- t-power shift: the coefficient k of (t·q)ᵏ · G is (q₀)ᵏ G₀.
low-pw : ∀ q k G → coeff (pw (0# ∷ q) k *ₚ G) k ≡ hd q ^ k * hd G
low-pw q zero G = trans (at (*-identityˡ G) zero) (sym (*-idˡ (hd G)))
low-pw q (suc k) G = trans (at (*-assoc′) (suc k))
  (trans (at (shift-* q (pw (0# ∷ q) k *ₚ G)) (suc k))
    (trans (low-* q (pw (0# ∷ q) k *ₚ G) lowS)
      (trans (cong (hd q *_) (low-pw q k G)) (S.solve 3 (λ x y z → x :* (y :* z) := x :* y :* z) refl (hd q) (hd q ^ k) (hd G)))))
  where
  *-assoc′ : ((0# ∷ q) *ₚ pw (0# ∷ q) k) *ₚ G ≈ₚ (0# ∷ q) *ₚ (pw (0# ∷ q) k *ₚ G)
  *-assoc′ = *-assoc (0# ∷ q) (pw (0# ∷ q) k) G
  lowS : Low k (pw (0# ∷ q) k *ₚ G)
  lowS = Low-cong (*-comm G (pw (0# ∷ q) k)) (Low-* G (pw (0# ∷ q) k) (Low-pw q k))
