{-# OPTIONS --safe --without-K #-}
-- Forests and the integral inverse of their reduced incidence matrix.
--
-- A forest is built from the empty forest by two moves:
--   `isolated`  adds a new component root (its row of the reduced incidence matrix is deleted),
--   `leaf F v`  adds a new non-root vertex joined by one new edge to an old vertex v
--               (`nothing` = a root, `just w` = the old non-root vertex w).
-- Cycles are unrepresentable.  The reduced signed incidence matrix has rows = non-root
-- vertices and columns = edges, so it is square; `leaf` adjoins the block-triangular step
--
--       ⎡ 1  0 ⎤            ⎡  1     0 ⎤
--  A′ = ⎣ c  A ⎦ ,   A′⁻¹ = ⎣ −L c   L ⎦ ,   L = A⁻¹,   c = −e_w  or  0.
--
-- Theorems: `inc F · inv F ≋ I`, `inv F · inc F ≋ I`, and `det (inc F)` is a unit.
-- Reference: Schrijver, Theory of Linear and Integer Programming §19.1
-- (incidence matrices of directed graphs are totally unimodular).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.ForestIncidence {c ℓ} (CR : CommutativeRing c ℓ) where

open CommutativeRing CR hiding (zero)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_,_)
open import Matrix.Base semiring
  using (Matrix; _≋_; _·_; I; sum; sum-cong-≋; sum-zero; delta-left; ·-assoc; ·-cong; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Relation.Binary.Reasoning.Setoid setoid
import Matrix.Determinant CR as Det

private variable m : ℕ

------------------------------------------------------------------------
-- Block step

-- [ 1 0 ; c A ] and its inverse [ 1 0 ; −L c , L ].
step : Matrix m m → Matrix m 1 → Matrix (ℕ.suc m) (ℕ.suc m)
step A c zero zero = 1#
step A c zero (suc j) = 0#
step A c (suc i) zero = c i zero
step A c (suc i) (suc j) = A i j

step⁻¹ : Matrix m m → Matrix m 1 → Matrix (ℕ.suc m) (ℕ.suc m)
step⁻¹ L c zero zero = 1#
step⁻¹ L c zero (suc j) = 0#
step⁻¹ L c (suc i) zero = - (L · c) i zero
step⁻¹ L c (suc i) (suc j) = L i j

private
  sum-0* : ∀ {n} (f : Fin n → Carrier) → sum (λ l → 0# * f l) ≈ 0#
  sum-0* {n} f = trans (sum-cong-≋ {n} (λ l → zeroˡ (f l))) (sum-zero n)

  sum-neg : ∀ {n} (f : Fin n → Carrier) → sum (λ l → - f l) ≈ - sum f
  sum-neg {ℕ.zero} f = sym -0#≈0#
    where open import Algebra.Properties.Ring ring using (-0#≈0#)
  sum-neg {ℕ.suc n} f = trans (+-cong refl (sum-neg (λ l → f (suc l)))) (⁻¹-∙-comm (f zero) _)
    where open import Algebra.Properties.AbelianGroup +-abelianGroup using (⁻¹-∙-comm)

  mul-neg : ∀ a b → a * (- b) ≈ - (a * b)
  mul-neg a b = sym (-‿distribʳ-* a b)
    where open import Algebra.Properties.Ring ring using (-‿distribʳ-*)

step-right : {A L : Matrix m m} (c : Matrix m 1) → A · L ≋ I → step A c · step⁻¹ L c ≋ I
step-right {L = L} c e zero zero = trans (+-cong (*-identityˡ _) (sum-0* (λ l → - (L · c) l zero))) (+-identityʳ 1#)
step-right {L = L} c e zero (suc j) = trans (+-cong (zeroʳ _) (sum-0* (λ l → L l j))) (+-identityʳ 0#)
step-right {A = A} {L} c e (suc i) zero = begin
  c i zero * 1# + sum (λ l → A i l * - (L · c) l zero)
    ≈⟨ +-cong (*-identityʳ _) (trans (sum-cong-≋ (λ l → mul-neg (A i l) ((L · c) l zero))) (sum-neg (λ l → A i l * (L · c) l zero))) ⟩
  c i zero + - ((A · (L · c)) i zero)
    ≈⟨ +-congˡ (-‿cong (trans (sym (·-assoc A L c i zero))
         (trans (·-cong {B = c} {B′ = c} e (λ _ _ → refl) i zero) (delta-left i (λ l → c l zero))))) ⟩
  c i zero + - c i zero
    ≈⟨ -‿inverseʳ _ ⟩
  0# ∎
step-right {A = A} {L} c e (suc i) (suc j) = trans (+-cong (zeroʳ _) (e i j)) (+-identityˡ _)

step-left : {A L : Matrix m m} (c : Matrix m 1) → L · A ≋ I → step⁻¹ L c · step A c ≋ I
step-left c e zero zero = trans (+-cong (*-identityˡ _) (sum-0* (λ l → c l zero))) (+-identityʳ 1#)
step-left {A = A} c e zero (suc j) = trans (+-cong (zeroʳ _) (sum-0* (λ l → A l j))) (+-identityʳ 0#)
step-left {A = A} {L} c e (suc i) zero = begin
  - (L · c) i zero * 1# + sum (λ l → L i l * c l zero)
    ≈⟨ +-congʳ (*-identityʳ _) ⟩
  - (L · c) i zero + (L · c) i zero
    ≈⟨ -‿inverseˡ _ ⟩
  0# ∎
step-left {A = A} {L} c e (suc i) (suc j) = trans (+-cong (zeroʳ _) (e i j)) (+-identityˡ _)

------------------------------------------------------------------------
-- Forests

data Forest : ℕ → Set where
  empty    : Forest 0
  isolated : Forest m → Forest m
  leaf     : Forest m → Maybe (Fin m) → Forest (ℕ.suc m)

-- Column of the new edge: −1 at the old attaching vertex (+1 at the new vertex).
edge : Maybe (Fin m) → Matrix m 1
edge nothing i _ = 0#
edge (just w) i _ = - I i w

inc inv : Forest m → Matrix m m
inc empty ()
inc (isolated F) = inc F
inc (leaf F v) = step (inc F) (edge v)
inv empty ()
inv (isolated F) = inv F
inv (leaf F v) = step⁻¹ (inv F) (edge v)

inc·inv : (F : Forest m) → inc F · inv F ≋ I
inc·inv empty ()
inc·inv (isolated F) = inc·inv F
inc·inv (leaf F v) = step-right (edge v) (inc·inv F)

inv·inc : (F : Forest m) → inv F · inc F ≋ I
inv·inc empty ()
inv·inc (isolated F) = inv·inc F
inv·inc (leaf F v) = step-left (edge v) (inv·inc F)

-- det (inc F) is a unit (±1 over ℤ).
det-unit : (F : Forest m) → Det.det (inc F) * Det.det (inv F) ≈ 1#
det-unit {m} F = trans (sym (Det.det-mul (inc F) (inv F)))
  (trans (Det.det-cong (inc·inv F)) (Det.det-identity m))
