{-# OPTIONS --safe --without-K #-}
-- Triangular symmetric powers and their determinants.
--
-- For A = [a b; c d] over a commutative ring, with E(n) = 0 + 1 + … + n:
--   c = 0 :  Symⁿ A is upper triangular with diagonal entries aⁿ⁻ʲ dʲ   (`upper-vanish`, `diag-upper`),
--   b = 0 :  Symⁿ A is lower triangular with the same diagonal           (`lower-vanish`, `diag-lower`),
--   in both cases det Symⁿ A = (a·d)^E(n)                                 (`det-upper`, `det-lower`).
-- Reasons: if c = 0 then ℓx = a is constant, so column j has degree ≤ j; if b = 0 then ℓy = d·t, so
-- column j is divisible by tʲ. The product of the diagonal is Πⱼ aⁿ⁻ʲ dʲ = a^E(n) d^E(n), since both
-- exponent lists run through 0, …, n.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
module Arithmetic.SymmetricPowerTriangular {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

import Relation.Binary.PropositionalEquality as Eq
open import Algebra.Bundles using (CommutativeRing)
open import Polynomial.ListRing.Propositional isRing
open import Arithmetic.HomogeneousSubstitution isRing using (pw; Deg; Deg-tl; Deg0-const)
open import Arithmetic.PolynomialBounds isRing
open import Arithmetic.SymmetricPower isRing renaming (sym to Sym)
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix)
open import Matrix.Determinant.Triangular Ring using (upper; lower; prod; prod-cong)
open import Matrix.Determinant Ring using (det)
import Ring.IntegerSolver Ring as S
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n) renaming (_+_ to _+ₙ_; _∸_ to _∸ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Integer.Base using (+_)
open import Data.List.Base using ([]; _∷_)
open CommutativeRing Ring using (+-identityʳ; +-identityˡ; zeroʳ) renaming (*-comm to *ᴿ-comm; *-identityˡ to *ᴿ-idˡ)

-- E(n) = 0 + 1 + … + n.
E : ℕ → ℕ
E zero = 0
E (suc n) = suc n +ₙ E n

------------------------------------------------------------------------
-- Powers in the ring.

^-+ : ∀ x p q → x ^ (p +ₙ q) ≡ x ^ p * x ^ q
^-+ x zero q = sym (*ᴿ-idˡ _)
^-+ x (suc p) q = trans (cong (x *_) (^-+ x p q)) (S.solve 3 (λ x u v → x S.:* (u S.:* v) S.:= x S.:* u S.:* v) refl x (x ^ p) (x ^ q))

^-* : ∀ x y m → (x * y) ^ m ≡ x ^ m * y ^ m
^-* x y zero = sym (*ᴿ-idˡ _)
^-* x y (suc m) = trans (cong ((x * y) *_) (^-* x y m))
  (S.solve 4 (λ x y u v → x S.:* y S.:* (u S.:* v) S.:= x S.:* u S.:* (y S.:* v)) refl x y (x ^ m) (y ^ m))
  -- (x y)(xᵐ yᵐ) = (x xᵐ)(y yᵐ), with the left-hand side first normalised by the solver.

prod-scale : ∀ {m} x (f : Fin m → A) → prod (λ j → x * f j) ≡ x ^ m * prod f
prod-scale {zero} x f = sym (*ᴿ-idˡ 1#)
prod-scale {suc m} x f = trans (cong (x * f fz *_) (prod-scale x (λ j → f (fs j))))
  (S.solve 4 (λ x f₀ u p → x S.:* f₀ S.:* (u S.:* p) S.:= x S.:* u S.:* (f₀ S.:* p)) refl x (f fz) (x ^ m) (prod (λ j → f (fs j))))

-- Πⱼ aⁿ⁻ʲ dʲ = (a d)^E(n).
diag-prod : ∀ n a d → prod {suc n} (λ j → a ^ (n ∸ₙ toℕ j) * d ^ toℕ j) ≡ (a * d) ^ E n
diag-prod zero a d = S.solve 0 (S.con (+ 1) S.:* S.con (+ 1) S.:* S.con (+ 1) S.:= S.con (+ 1)) refl
diag-prod (suc n) a d = trans (cong₂ _*_ refl rest)
  (trans tidy (trans (cong (_* (a * d) ^ E n) (sym (^-* a d (suc n)))) (sym (^-+ (a * d) (suc n) (E n)))))
  where
  g : Fin (suc n) → A
  g j = a ^ (n ∸ₙ toℕ j) * d ^ toℕ j
  shifted : Fin (suc n) → A
  shifted j = a ^ (n ∸ₙ toℕ j) * d ^ suc (toℕ j)
  pointwise : ∀ j → shifted j ≡ d * g j
  pointwise j = S.solve 3 (λ u v d → u S.:* (d S.:* v) S.:= d S.:* (u S.:* v)) refl (a ^ (n ∸ₙ toℕ j)) (d ^ toℕ j) d
  rest : prod {suc n} shifted ≡ d ^ suc n * (a * d) ^ E n
  rest = trans (prod-cong {suc n} {shifted} {λ j → d * g j} pointwise)
           (trans (prod-scale {suc n} d g) (cong (d ^ suc n *_) (diag-prod n a d)))
  -- the first factor of the product is a^(n+1)·d⁰ = a^(n+1)·1.
  tidy : a ^ suc n * 1# * (d ^ suc n * (a * d) ^ E n) ≡ (a ^ suc n * d ^ suc n) * (a * d) ^ E n
  tidy = S.solve 3 (λ x y z → x S.:* S.con (+ 1) S.:* (y S.:* z) S.:= x S.:* y S.:* z) refl (a ^ suc n) (d ^ suc n) ((a * d) ^ E n)

------------------------------------------------------------------------
-- Vanishing.

Deg-lin₀ : ∀ p q → q ≡ 0# → Deg 0 (lin p q)
Deg-lin₀ p q e zero ()
Deg-lin₀ p q e (suc zero) (s≤s z≤n) = e
Deg-lin₀ p q e (suc (suc i)) _ = refl

-- The degree of column j is at most j when c = 0.
upper-vanish : ∀ n (M : Matrix 2 2) → M (fs fz) fz ≡ 0# → ∀ (i j : Fin (suc n)) → toℕ j <ₙ toℕ i → Sym n M i j ≡ 0#
upper-vanish n M c0 i j lt = Deg-mono {k ℕ.* 0 +ₙ toℕ j ℕ.* 1} {toℕ j} {column n M (toℕ j)} (NP.≤-reflexive eq) deg (toℕ i) lt
  where
  k = n ∸ₙ toℕ j
  eq : k ℕ.* 0 +ₙ toℕ j ℕ.* 1 ≡ toℕ j
  eq = trans (cong₂ _+ₙ_ (NP.*-zeroʳ k) (NP.*-identityʳ (toℕ j))) refl
  deg : Deg (k ℕ.* 0 +ₙ toℕ j ℕ.* 1) (column n M (toℕ j))
  deg = Deg-* (k ℕ.* 0) (toℕ j ℕ.* 1) (pw (ℓx M) k) (pw (ℓy M) (toℕ j))
          (Deg-pw 0 k (ℓx M) (Deg-lin₀ _ _ c0)) (Deg-pw 1 (toℕ j) (ℓy M) (Deg-lin _ _))

-- Column j is divisible by tʲ when b = 0.
lower-vanish : ∀ n (M : Matrix 2 2) → M fz (fs fz) ≡ 0# → ∀ (i j : Fin (suc n)) → toℕ i <ₙ toℕ j → Sym n M i j ≡ 0#
lower-vanish n M b0 i j lt = Low-* (pw (ℓx M) (n ∸ₙ toℕ j)) (pw (ℓy M) (toℕ j)) low (toℕ i) lt
  where
  ℓy≈ : ℓy M ≈ₚ (0# ∷ (M (fs fz) (fs fz) ∷ []))
  ℓy≈ = cons-cong b0 ≈-refl
  low : Low (toℕ j) (pw (ℓy M) (toℕ j))
  low = Low-cong (pw-cong (toℕ j) (≈-sym ℓy≈)) (Low-pw (M (fs fz) (fs fz) ∷ []) (toℕ j))

------------------------------------------------------------------------
-- Diagonal.

low0-pw : ∀ F k → coeff (pw F k) 0 ≡ coeff F 0 ^ k
low0-pw F zero = refl
low0-pw F (suc k) = trans (at (*-congˡ (pw F k) (split F)) 0) (trans (coeff-*-cons (hd F) (tl F) (pw F k) 0)
  (trans (cong₂ _+_ (cong (hd F *_) (low0-pw F k)) refl) (+-identityʳ _)))

diag-upper : ∀ n (M : Matrix 2 2) → M (fs fz) fz ≡ 0# → ∀ (j : Fin (suc n)) → Sym n M j j ≡ M fz fz ^ (n ∸ₙ toℕ j) * M (fs fz) (fs fz) ^ toℕ j
diag-upper n M c0 j = trans (cong (coeff (column n M (toℕ j))) (Eq.sym eq))
  (trans (top-* (k ℕ.* 0) (toℕ j ℕ.* 1) (pw (ℓx M) k) (pw (ℓy M) (toℕ j))
            (Deg-pw 0 k (ℓx M) (Deg-lin₀ _ _ c0)) (Deg-pw 1 (toℕ j) (ℓy M) (Deg-lin _ _)))
    (cong₂ _*_ (top-pw 0 k (ℓx M) (Deg-lin₀ _ _ c0)) (top-pw 1 (toℕ j) (ℓy M) (Deg-lin _ _))))
  where
  k = n ∸ₙ toℕ j
  eq : k ℕ.* 0 +ₙ toℕ j ℕ.* 1 ≡ toℕ j
  eq = trans (cong₂ _+ₙ_ (NP.*-zeroʳ k) (NP.*-identityʳ (toℕ j))) refl

diag-lower : ∀ n (M : Matrix 2 2) → M fz (fs fz) ≡ 0# → ∀ (j : Fin (suc n)) → Sym n M j j ≡ M fz fz ^ (n ∸ₙ toℕ j) * M (fs fz) (fs fz) ^ toℕ j
diag-lower n M b0 j = trans (at (*-comm (pw (ℓx M) k) (pw (ℓy M) (toℕ j))) (toℕ j))
  (trans (at (*-congˡ (pw (ℓx M) k) (pw-cong (toℕ j) ℓy≈)) (toℕ j))
    (trans (low-pw (M (fs fz) (fs fz) ∷ []) (toℕ j) (pw (ℓx M) k))
      (trans (cong (λ x → (M (fs fz) (fs fz)) ^ toℕ j * x) (low0-pw (ℓx M) k)) (*ᴿ-comm _ _))))
  where
  k = n ∸ₙ toℕ j
  ℓy≈ : ℓy M ≈ₚ (0# ∷ (M (fs fz) (fs fz) ∷ []))
  ℓy≈ = cons-cong b0 ≈-refl

------------------------------------------------------------------------
-- Determinants.

det-upper : ∀ n (M : Matrix 2 2) → M (fs fz) fz ≡ 0# → det (Sym n M) ≡ (M fz fz * M (fs fz) (fs fz)) ^ E n
det-upper n M c0 = trans (upper (Sym n M) (λ i j lt → upper-vanish n M c0 i j lt))
  (trans (prod-cong {suc n} (diag-upper n M c0)) (diag-prod n (M fz fz) (M (fs fz) (fs fz))))

det-lower : ∀ n (M : Matrix 2 2) → M fz (fs fz) ≡ 0# → det (Sym n M) ≡ (M fz fz * M (fs fz) (fs fz)) ^ E n
det-lower n M b0 = trans (lower (Sym n M) (λ i j lt → lower-vanish n M b0 i j lt))
  (trans (prod-cong {suc n} (diag-lower n M b0)) (diag-prod n (M fz fz) (M (fs fz) (fs fz))))
