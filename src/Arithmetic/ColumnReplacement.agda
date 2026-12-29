{-# OPTIONS --safe --without-K #-}
-- Replacement of one column in a maximal minor when the rows of the matrix sum to zero.
--
-- Let W be a c×r integer matrix whose rows sum to zero, and let Δ(w) = det (W_{w₁}, …, W_{w_c}) be the c×c minor
-- on the columns w : Vec (Fin r) c. Write w[j→k] for w with its j-th column replaced by column k. Then
--   Σ_k Δ(w[j→k]) = 0                                              (`replacement-sum`),
-- because the determinant is linear in column j and the column Σ_k W_k vanishes. A replacement by a column w_l, l ≠ j, repeats a
-- column and gives 0 (`replacement-repeat`). If Δ(w) ≠ 0, some k ≠ w_j has Δ(w[j→k]) ≠ 0 (`replacement-exists`);
-- by `replacement-repeat`, k is not a column of w.
-- Reference: used for the lower bound covol(Λ)² ≥ c+1 of a lattice Λ ⊆ A_{r−1} (see `Arithmetic.RootLatticeFloor`).
module Arithmetic.ColumnReplacement where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; <-cmp; ¬∀⇒∃¬)
open import Data.Fin.Base using (_<_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Relation.Nullary.Decidable using (_⊎?_)
open import Function.Base using (id)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Z.+-*-commutativeRing) using (sum; sum-cong-≋; ∑-comm)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Z.+-*-commutativeRing) using (*-distribʳ-sum)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; I)
open import Matrix.Determinant Z.+-*-commutativeRing using (D)
open import Matrix.Determinant.Base Z.+-*-commutativeRing using (Row)
open import Matrix.Determinant.Multilinear Z.+-*-commutativeRing using (Multilinear; D-multilinear)
open import Matrix.Adjugate Z.+-*-commutativeRing using (repeated-rows)

private variable c r d : ℕ

-- Replace the j-th letter.
upd : ∀ {A : Set} → Vec A d → Fin d → A → Vec A d
upd (_ ∷ xs) zero a = a ∷ xs
upd (x ∷ xs) (suc j) a = x ∷ upd xs j a

lookup-upd-≡ : ∀ {A : Set} (xs : Vec A d) j (a : A) → lookup (upd xs j a) j ≡ a
lookup-upd-≡ (_ ∷ _) zero a = refl
lookup-upd-≡ (_ ∷ xs) (suc j) a = lookup-upd-≡ xs j a

lookup-upd-≢ : ∀ {A : Set} (xs : Vec A d) {j l} (a : A) → l ≢ j → lookup (upd xs j a) l ≡ lookup xs l
lookup-upd-≢ (_ ∷ _) {zero} {zero} a ne = ⊥-elim (ne refl)
lookup-upd-≢ (_ ∷ _) {zero} {suc l} a ne = refl
lookup-upd-≢ (_ ∷ _) {suc j} {zero} a ne = refl
lookup-upd-≢ (_ ∷ xs) {suc j} {suc l} a ne = lookup-upd-≢ xs a (λ e → ne (cong suc e))

map-upd : ∀ {A B : Set} (f : A → B) (xs : Vec A d) j a → map f (upd xs j a) ≡ upd (map f xs) j (f a)
map-upd f (_ ∷ _) zero a = refl
map-upd f (_ ∷ xs) (suc j) a = cong (_ ∷_) (map-upd f xs j a)

sum-point : ∀ {n} (g : Fin n → ℤ) k₀ → (∀ k → k ≢ k₀ → g k ≡ + 0) → sum g ≡ g k₀
sum-point {suc n} g zero h = trans (cong (λ y → g zero ℤ.+ y) (sum-zero (λ k → h (suc k) (λ ())))) (Z.+-identityʳ (g zero))
  where
  sum-zero : ∀ {m} {f : Fin m → ℤ} → (∀ k → f k ≡ + 0) → sum f ≡ + 0
  sum-zero {zero} _ = refl
  sum-zero {suc m} z = trans (cong₂ ℤ._+_ (z zero) (sum-zero (λ k → z (suc k)))) refl
sum-point {suc n} g (suc k₀) h = trans (cong (λ y → y ℤ.+ sum (λ k → g (suc k))) (h zero (λ ()))) (trans (Z.+-identityˡ _) (sum-point (λ k → g (suc k)) k₀ (λ k ne → h (suc k) (λ e → ne (suc-injective e)))))
  where open import Data.Fin.Properties using (suc-injective)

upd-lookup : ∀ {A : Set} (xs : Vec A d) j → upd xs j (lookup xs j) ≡ xs
upd-lookup (_ ∷ _) zero = refl
upd-lookup (x ∷ xs) (suc j) = cong (x ∷_) (upd-lookup xs j)

------------------------------------------------------------------------
-- Linearity in one row

-- A multilinear function is linear in each position.
pos-linear : {F : Vec (Row c) d → ℤ} → Multilinear F → ∀ (j : Fin d) rs (u : Row c) →
  F (upd rs j u) ≡ sum (λ a → u a ℤ.* F (upd rs j (I a)))
pos-linear {d = suc d} (h , t) zero (_ ∷ rs) u = h u rs
pos-linear {d = suc d} (h , t) (suc j) (x ∷ rs) u = pos-linear (t x) j rs u

-- Σ_k F(rs[j→R_k]) = 0 when Σ_k R_k = 0.
sum-rows-zero : {F : Vec (Row c) d → ℤ} → Multilinear F → ∀ (j : Fin d) rs (R : Fin r → Row c) →
  (∀ a → sum (λ k → R k a) ≡ + 0) → sum (λ k → F (upd rs j (R k))) ≡ + 0
sum-rows-zero {c = c} {r = r} {F = F} ml j rs R z =
  trans (sum-cong-≋ {r} (λ k → pos-linear ml j rs (R k)))
  (trans (∑-comm {r} {c} (λ k a → R k a ℤ.* F (upd rs j (I a))))
  (trans (sum-cong-≋ {c} (λ a → sym (*-distribʳ-sum {r} (F (upd rs j (I a))) (λ k → R k a))))
    (trans (sum-cong-≋ {c} (λ a → cong (ℤ._* F (upd rs j (I a))) (z a))) (sum-zero (λ a → F (upd rs j (I a)))))))
  where
  sum-zero : ∀ {n} (f : Fin n → ℤ) → sum (λ a → + 0 ℤ.* f a) ≡ + 0
  sum-zero {zero} f = refl
  sum-zero {suc n} f = trans (cong (λ y → y ℤ.+ sum (λ a → + 0 ℤ.* f (suc a))) (Z.*-zeroˡ (f zero))) (trans (Z.+-identityˡ _) (sum-zero (λ a → f (suc a))))

------------------------------------------------------------------------
-- Minors on selected columns

module _ (W : Matrix c r) where

  cols : Fin r → Row c
  cols k a = W a k

  Δ : Vec (Fin r) c → ℤ
  Δ w = D (map cols w)

  Δ-upd : ∀ w j k → Δ (upd w j k) ≡ D (upd (map cols w) j (cols k))
  Δ-upd w j k = cong D (map-upd cols w j k)

  -- The sum over all replacement columns vanishes.
  replacement-sum : (∀ a → sum (λ k → W a k) ≡ + 0) → ∀ w j → sum (λ k → Δ (upd w j k)) ≡ + 0
  replacement-sum rowsum w j =
    trans (sum-cong-≋ {r} (λ k → Δ-upd w j k)) (sum-rows-zero D-multilinear j (map cols w) cols rowsum)

  -- Replacing by a column already present elsewhere gives zero.
  replacement-repeat : ∀ w j l → l ≢ j → Δ (upd w j (lookup w l)) ≡ + 0
  replacement-repeat w j l ne = trans (Δ-upd w j (lookup w l)) (go (<-cmp l j))
    where
    w′ : Vec (Fin r) _
    w′ = upd w j (lookup w l)
    eqs : lookup w′ l ≡ lookup w′ j
    eqs = trans (lookup-upd-≢ w (lookup w l) ne) (sym (lookup-upd-≡ w j (lookup w l)))
    go : Tri (l < j) (l ≡ j) (j < l) → D (upd (map cols w) j (cols (lookup w l))) ≡ + 0
    go (tri< lt _ _) = trans (cong D (sym (map-upd cols w j (lookup w l)))) (repeated-rows cols w′ lt eqs)
    go (tri≈ _ e _) = ⊥-elim (ne e)
    go (tri> _ _ gt) = trans (cong D (sym (map-upd cols w j (lookup w l)))) (repeated-rows cols w′ gt (sym eqs))

  -- A nonzero minor has, for each position j, a replacement column giving a nonzero minor.
  replacement-exists : (∀ a → sum (λ k → W a k) ≡ + 0) → ∀ w j → Δ w ≢ + 0 →
    ∃ λ k → k ≢ lookup w j × Δ (upd w j k) ≢ + 0
  replacement-exists rowsum w j nz with ¬∀⇒∃¬ r P P? (λ all → nz (trans (sym (cong Δ (upd-lookup w j))) (contra all)))
    where
    k₀ = lookup w j
    P : Fin r → Set
    P k = Δ (upd w j k) ≡ + 0 ⊎ k ≡ k₀
    P? : ∀ k → Dec (P k)
    P? k = (Δ (upd w j k) Z.≟ + 0) ⊎? (k ≟ k₀)
    contra : (∀ k → P k) → Δ (upd w j k₀) ≡ + 0
    contra all = trans (sym (sum-point (λ k → Δ (upd w j k)) k₀ (λ k ne → [ id , (λ e → ⊥-elim (ne e)) ] (all k))))
      (replacement-sum rowsum w j)
  ... | k , ¬Pk = k , (λ e → ¬Pk (inj₂ e)) , (λ z → ¬Pk (inj₁ z))
