{-# OPTIONS --safe --without-K #-}
-- Symmetric powers of a 2×2 matrix: the coefficient matrix of binary form substitution.
--
-- A = [a b; c d] acts on binary forms of degree n by x ↦ a·x + c·y, y ↦ b·x + d·y. Dehomogenising at
-- t = y/x, the monomial xⁿ⁻ʲyʲ becomes tʲ and its image is
--     ℓxⁿ⁻ʲ · ℓyʲ,     ℓx = a + c·t,  ℓy = b + d·t.
-- `sym n A` is the (n+1)×(n+1) matrix whose column j holds the coefficients of that polynomial
-- (row i = coefficient of tⁱ). Over any commutative ring:
--   sym n A = A for n = 1, and A = [1 1; 0 1] gives Pascal's triangle (`Arithmetic.SymmetricPowerExample`);
--   `sym-id`  : sym n I = I;
--   `sym-comp`: sym n (A·B) = sym n A · sym n B;
--   `sym-inverse`: if A·B = I then sym n A · sym n B = I.
-- The composition law follows from the multiplicativity of the substitution H of
-- `Arithmetic.HomogeneousSubstitution` applied to U = ℓx A, V = ℓy A: the column j of sym n B is the
-- polynomial Σₖ (sym n B)ₖⱼ tᵏ, its image is Σₖ (sym n B)ₖⱼ · column k of (sym n A), and the image of
-- ℓx B ⁿ⁻ʲ ℓy B ʲ is ℓx(AB)ⁿ⁻ʲ ℓy(AB)ʲ because H sends ℓx B to ℓx (AB) and ℓy B to ℓy (AB).
-- Reference for Symⁿ: W. Fulton and J. Harris, Representation Theory, GTM 129, §6.1 (symmetric powers).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SymmetricPower {c ℓ} (Ring : CommutativeRing c ℓ) where

import Relation.Binary.PropositionalEquality as ≡
open import Polynomial.ListRing Ring
open import Arithmetic.HomogeneousSubstitution Ring
open import Arithmetic.PolynomialBounds Ring
open CommutativeRing Ring using (Carrier; _+_; _*_; 0#; 1#; _≈_; refl; trans)
  renaming (+-cong to +ᴿ-cong)
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix; sum; sum-cong-≋; _≋_; I) renaming (_·_ to _⊙_)
open import Arithmetic.CoefficientSum Ring public using (psum) renaming (coeff-sum to coeff-psum)
open import Arithmetic.SquarePolySum Ring public using (psum-cong; psum-mul)
import Ring.IntegerSolver Ring as S
import Ring.IntegerSolver polyRing as P
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n; _≤_) renaming (_+_ to _+ₙ_; _∸_ to _∸ₙ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Unit.Base using (⊤)
open import Matrix.Category using (category)
open import Shape.Category using (IsCategory; IsFunctorial; F-inverse)
open CommutativeRing Ring using (+-identityˡ; zeroʳ) renaming (*-comm to *ᴿ-comm)

------------------------------------------------------------------------
-- Definition.

lin : Carrier → Carrier → Poly
lin p q = p ∷ q ∷ []

ℓx ℓy : Matrix 2 2 → Poly
ℓx M = lin (M fz fz) (M (fs fz) fz)
ℓy M = lin (M fz (fs fz)) (M (fs fz) (fs fz))

-- Column j of Symⁿ M.
column : ℕ → Matrix 2 2 → ℕ → Poly
column n M j = pw (ℓx M) (n ∸ₙ j) *ₚ pw (ℓy M) j

sym : ∀ n → Matrix 2 2 → Matrix (suc n) (suc n)
sym n M i j = coeff (column n M (toℕ j)) (toℕ i)

------------------------------------------------------------------------
-- Finite sums of polynomials, and the coefficient formula for the substitution.

coeff-const* : ∀ x F i → coeff (const x *ₚ F) i ≈ x * coeff F i
coeff-const* x F i = trans (at (*-comm (const x) F) i) (trans (at (*-const F x) i) (coeff-· x F i))

module _ (U V : Poly) where

  -- H n P = Σ_{k ≤ n} Pₖ Uⁿ⁻ᵏ Vᵏ.
  H-expand : ∀ n P → H U V n P ≈ₚ psum {suc n} (λ k → const (coeff P (toℕ k)) *ₚ (pw U (n ∸ₙ toℕ k) *ₚ pw V (toℕ k)))
  H-expand zero P = P.solve 1 (λ x → x P.:= x P.:* (P.con (+ 1) P.:* P.con (+ 1)) P.:+ P.con (+ 0)) ≈-refl (const (hd P))
  H-expand (suc n) P = begin
    H U V (suc n) P
      ≈⟨ +-cong ≈-refl (*-congʳ V (H-expand n (tl P))) ⟩
    const (hd P) *ₚ pw U (suc n) +ₚ V *ₚ psum g
      ≈⟨ +-cong ≈-refl (psum-mul V g) ⟩
    const (hd P) *ₚ pw U (suc n) +ₚ psum {suc n} (λ k → V *ₚ g k)
      ≈⟨ +-cong first (psum-cong {suc n} pointwise) ⟩
    const (coeff P 0) *ₚ (pw U (suc n) *ₚ pw V 0) +ₚ psum {suc n} (λ k → const (coeff P (suc (toℕ k))) *ₚ (pw U (n ∸ₙ toℕ k) *ₚ pw V (suc (toℕ k)))) ∎
    where
    open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
    g : Fin (suc n) → Poly
    g k = const (coeff (tl P) (toℕ k)) *ₚ (pw U (n ∸ₙ toℕ k) *ₚ pw V (toℕ k))
    first : const (hd P) *ₚ pw U (suc n) ≈ₚ const (coeff P 0) *ₚ (pw U (suc n) *ₚ pw V 0)
    first = P.solve 2 (λ x w → x P.:* w P.:= x P.:* (w P.:* P.con (+ 1))) ≈-refl (const (hd P)) (pw U (suc n))
    pointwise : ∀ k → V *ₚ g k ≈ₚ const (coeff P (suc (toℕ k))) *ₚ (pw U (n ∸ₙ toℕ k) *ₚ pw V (suc (toℕ k)))
    pointwise k = ≈-trans
      (P.solve 4 (λ v c u w → v P.:* (c P.:* (u P.:* w)) P.:= c P.:* (u P.:* (v P.:* w))) ≈-refl
         V (const (coeff (tl P) (toℕ k))) (pw U (n ∸ₙ toℕ k)) (pw V (toℕ k)))
      (*-congˡ (pw U (n ∸ₙ toℕ k) *ₚ (V *ₚ pw V (toℕ k))) (const-cong (coeff-tl P (toℕ k))))

  coeff-H : ∀ n P i → coeff (H U V n P) i
    ≈ sum {suc n} (λ k → coeff P (toℕ k) * coeff (pw U (n ∸ₙ toℕ k) *ₚ pw V (toℕ k)) i)
  coeff-H n P i = trans (at (H-expand n P) i) (trans (coeff-psum {suc n} f i) (sum-cong-≋ {suc n} term))
    where
    f : Fin (suc n) → Poly
    f k = const (coeff P (toℕ k)) *ₚ (pw U (n ∸ₙ toℕ k) *ₚ pw V (toℕ k))
    term : ∀ k → coeff (f k) i ≈ coeff P (toℕ k) * coeff (pw U (n ∸ₙ toℕ k) *ₚ pw V (toℕ k)) i
    term k = coeff-const* (coeff P (toℕ k)) (pw U (n ∸ₙ toℕ k) *ₚ pw V (toℕ k)) i

------------------------------------------------------------------------
-- The substitution sends ℓx B to ℓx (A·B) and ℓy B to ℓy (A·B).

pw-cong : ∀ {F G} k → F ≈ₚ G → pw F k ≈ₚ pw G k
pw-cong zero e = ≈-refl
pw-cong (suc k) e = *-cong e (pw-cong k e)

Deg-lin : ∀ p q → Deg 1 (lin p q)
Deg-lin p q zero ()
Deg-lin p q (suc zero) (s≤s ())
Deg-lin p q (suc (suc i)) _ = refl

Deg-pw₁ : ∀ k F → Deg 1 F → Deg k (pw F k)
Deg-pw₁ k F d = Deg-mono {k ℕ.* 1} {k} {pw F k} (NP.≤-reflexive (NP.*-identityʳ k)) (Deg-pw 1 k F d)

H-pw : ∀ U V k F → Deg 1 F → H U V k (pw F k) ≈ₚ pw (H U V 1 F) k
H-pw U V zero F d = ≈-refl
H-pw U V (suc k) F d = ≈-trans (mult U V 1 k F (pw F k) d dpw) (*-congʳ (H U V 1 F) (H-pw U V k F d))
  where
  dpw : Deg k (pw F k)
  dpw = Deg-pw₁ k F d

H1-lin : ∀ U V p q → H U V 1 (lin p q) ≈ₚ const p *ₚ U +ₚ const q *ₚ V
H1-lin U V p q = P.solve 4 (λ cp u v cq → cp P.:* (u P.:* P.con (+ 1)) P.:+ v P.:* cq P.:= cp P.:* u P.:+ cq P.:* v)
  ≈-refl (const p) U V (const q)

-- Coefficients of a combination of the two linear forms of A.
combo : ∀ p q (A : Matrix 2 2) i → coeff (const p *ₚ ℓx A +ₚ const q *ₚ ℓy A) i ≈ p * coeff (ℓx A) i + q * coeff (ℓy A) i
combo p q A i = trans (coeff-+ (const p *ₚ ℓx A) (const q *ₚ ℓy A) i) (+ᴿ-cong (coeff-const* p (ℓx A) i) (coeff-const* q (ℓy A) i))

ℓ∘x : ∀ (A B : Matrix 2 2) → H (ℓx A) (ℓy A) 1 (ℓx B) ≈ₚ ℓx (A ⊙ B)
ℓ∘x A B = ≈-trans (H1-lin (ℓx A) (ℓy A) (B fz fz) (B (fs fz) fz)) (coeffs go)
  where
  go : ∀ i → coeff (const (B fz fz) *ₚ ℓx A +ₚ const (B (fs fz) fz) *ₚ ℓy A) i ≈ coeff (ℓx (A ⊙ B)) i
  go i = trans (combo _ _ A i) (fin i)
    where
    fin : ∀ i → B fz fz * coeff (ℓx A) i + B (fs fz) fz * coeff (ℓy A) i ≈ coeff (ℓx (A ⊙ B)) i
    fin zero = S.solve 4 (λ p a q b → p S.:* a S.:+ q S.:* b S.:= a S.:* p S.:+ (b S.:* q S.:+ S.con (+ 0))) refl
      (B fz fz) (A fz fz) (B (fs fz) fz) (A fz (fs fz))
    fin (suc zero) = S.solve 4 (λ p a q b → p S.:* a S.:+ q S.:* b S.:= a S.:* p S.:+ (b S.:* q S.:+ S.con (+ 0))) refl
      (B fz fz) (A (fs fz) fz) (B (fs fz) fz) (A (fs fz) (fs fz))
    fin (suc (suc i)) = trans (+ᴿ-cong (zeroʳ _) (zeroʳ _)) (+-identityˡ 0#)

ℓ∘y : ∀ (A B : Matrix 2 2) → H (ℓx A) (ℓy A) 1 (ℓy B) ≈ₚ ℓy (A ⊙ B)
ℓ∘y A B = ≈-trans (H1-lin (ℓx A) (ℓy A) (B fz (fs fz)) (B (fs fz) (fs fz))) (coeffs go)
  where
  go : ∀ i → coeff (const (B fz (fs fz)) *ₚ ℓx A +ₚ const (B (fs fz) (fs fz)) *ₚ ℓy A) i ≈ coeff (ℓy (A ⊙ B)) i
  go i = trans (combo _ _ A i) (fin i)
    where
    fin : ∀ i → B fz (fs fz) * coeff (ℓx A) i + B (fs fz) (fs fz) * coeff (ℓy A) i ≈ coeff (ℓy (A ⊙ B)) i
    fin zero = S.solve 4 (λ p a q b → p S.:* a S.:+ q S.:* b S.:= a S.:* p S.:+ (b S.:* q S.:+ S.con (+ 0))) refl
      (B fz (fs fz)) (A fz fz) (B (fs fz) (fs fz)) (A fz (fs fz))
    fin (suc zero) = S.solve 4 (λ p a q b → p S.:* a S.:+ q S.:* b S.:= a S.:* p S.:+ (b S.:* q S.:+ S.con (+ 0))) refl
      (B fz (fs fz)) (A (fs fz) fz) (B (fs fz) (fs fz)) (A (fs fz) (fs fz))
    fin (suc (suc i)) = trans (+ᴿ-cong (zeroʳ _) (zeroʳ _)) (+-identityˡ 0#)

------------------------------------------------------------------------
-- Composition.

-- Image of the pure power product under substitution.
product-comp : ∀ (A B : Matrix 2 2) k j →
  pw (ℓx (A ⊙ B)) k *ₚ pw (ℓy (A ⊙ B)) j ≈ₚ H (ℓx A) (ℓy A) (k +ₙ j) (pw (ℓx B) k *ₚ pw (ℓy B) j)
product-comp A B k j = ≈-sym (≈-trans
  (mult (ℓx A) (ℓy A) k j (pw (ℓx B) k) (pw (ℓy B) j) (dpw (ℓx B) (Deg-lin _ _)) (dpw (ℓy B) (Deg-lin _ _)))
  (*-cong (≈-trans (H-pw (ℓx A) (ℓy A) k (ℓx B) (Deg-lin _ _)) (pw-cong k (ℓ∘x A B)))
          (≈-trans (H-pw (ℓx A) (ℓy A) j (ℓy B) (Deg-lin _ _)) (pw-cong j (ℓ∘y A B)))))
  where
  dpw : ∀ {k} F → Deg 1 F → Deg k (pw F k)
  dpw {k} F d = Deg-pw₁ k F d

column-comp : ∀ n (A B : Matrix 2 2) j → j ≤ n → column n (A ⊙ B) j ≈ₚ H (ℓx A) (ℓy A) n (column n B j)
column-comp n A B j j≤n = ≈-trans (product-comp A B (n ∸ₙ j) j) (cast (NP.m∸n+n≡m j≤n))
  where
  cast : ∀ {N N′} → N ≡.≡ N′ → H (ℓx A) (ℓy A) N (column n B j) ≈ₚ H (ℓx A) (ℓy A) N′ (column n B j)
  cast ≡.refl = ≈-refl

-- Symⁿ(A·B) = Symⁿ A · Symⁿ B.
sym-comp : ∀ n (A B : Matrix 2 2) → sym n (A ⊙ B) ≋ sym n A ⊙ sym n B
sym-comp n A B i j = trans (at (column-comp n A B (toℕ j) (FP.toℕ≤pred[n] j)) (toℕ i))
  (trans (coeff-H (ℓx A) (ℓy A) n (column n B (toℕ j)) (toℕ i)) (sum-cong-≋ {suc n} (λ k → *ᴿ-comm (sym n B k j) (sym n A i k))))

------------------------------------------------------------------------
-- Identity.

-- (1 + 0·t) is the constant 1, so its powers are 1.
pw-one : ∀ k → pw (lin 1# 0#) k ≈ₚ const 1#
pw-one zero = ≈-refl
pw-one (suc k) = ≈-trans (*-cong lin-one (pw-one k)) (*-identityˡ (const 1#))
  where
  lin-one : lin 1# 0# ≈ₚ const 1#
  lin-one = coeffs go
    where
    go : ∀ i → coeff (lin 1# 0#) i ≈ coeff (const 1#) i
    go zero = refl
    go (suc zero) = refl
    go (suc (suc i)) = refl

-- X · q has the coefficients of q moved up one place.
X-shift-lin : ∀ q → lin 0# 1# *ₚ q ≈ₚ 0# ∷ q
X-shift-lin q = ≈-trans (shift-* (1# ∷ []) q) (cons-cong refl (*-identityˡ q))

-- (tʲ)ᵢ = δᵢⱼ.
pw-X : ∀ {m} (i j : Fin m) → coeff (pw (lin 0# 1#) (toℕ j)) (toℕ i) ≈ I i j
pw-X fz fz = refl
pw-X fz (fs j) = at (X-shift-lin (pw (lin 0# 1#) (toℕ j))) zero
pw-X (fs i) fz = refl
pw-X (fs i) (fs j) = trans (at (X-shift-lin (pw (lin 0# 1#) (toℕ j))) (suc (toℕ i))) (pw-X i j)

sym-id : ∀ n → sym n (I {2}) ≋ I {suc n}
sym-id n i j = trans (at (≈-trans (*-cong (pw-one (n ∸ₙ toℕ j)) ≈-refl) (*-identityˡ (pw (lin 0# 1#) (toℕ j)))) (toℕ i)) (pw-X i j)

------------------------------------------------------------------------
-- Congruence in the matrix.

sym-cong : ∀ n {M N : Matrix 2 2} → (∀ i j → M i j ≈ N i j) → ∀ i j → sym n M i j ≈ sym n N i j
sym-cong n {M} {N} e i j = at (*-cong (pw-cong (n ∸ₙ toℕ j) lx) (pw-cong (toℕ j) ly)) (toℕ i)
  where
  lin-cong : ∀ {p p′ q q′} → p ≈ p′ → q ≈ q′ → lin p q ≈ₚ lin p′ q′
  lin-cong ep eq = cons-cong ep (cons-cong eq ≈-refl)
  lx : ℓx M ≈ₚ ℓx N
  lx = lin-cong (e fz fz) (e (fs fz) fz)
  ly : ℓy M ≈ₚ ℓy N
  ly = lin-cong (e fz (fs fz)) (e (fs fz) (fs fz))

------------------------------------------------------------------------
-- Symⁿ is a homomorphism from the monoid of 2×2 matrices to that of (n+1)×(n+1) matrices, that is, a
-- functor between categories with one object. It therefore preserves one-sided inverses.

sym-functor : ∀ n → IsFunctorial {Obj = ⊤} {Hom = λ _ _ → Matrix 2 2} {Obj′ = ℕ} {Hom′ = Matrix} {F₀ = λ _ → suc n}
  _≋_ I _⊙_ _≋_ I _⊙_ (sym n)
sym-functor n = record { F-cong = sym-cong n ; F-id = sym-id n ; F-⨾ = sym-comp n }

sym-inverse : ∀ n (A B : Matrix 2 2) → (A ⊙ B) ≋ I → (sym n A ⊙ sym n B) ≋ I
sym-inverse n = F-inverse (IsCategory.isEquivalence (category (CommutativeRing.commutativeSemiring Ring))) (sym-functor n)
