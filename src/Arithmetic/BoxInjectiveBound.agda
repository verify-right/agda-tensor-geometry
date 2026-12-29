{-# OPTIONS --safe --without-K #-}
-- A sum of nonnegative integers over all words of length d dominates the sum over any family of distinct words:
-- if g : Fin n → Vec (Fin m) d is injective and F ≥ 0 then Σᵢ F(g i) ≤ box F.
-- Proof: split off the point g 0, box F = F(g 0) + box F′ with F′ = F − F(g 0)·[v = g 0], and induct on n.
module Arithmetic.BoxInjectiveBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Properties using (≡-dec)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Data.Empty using (⊥; ⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Z.+-*-commutativeRing) using (sum; sum-cong-≋)
open import Matrix.Determinant Z.+-*-commutativeRing using (box; box-cong; box-add; box-vanishes)
open import Arithmetic.MinorGram using (box-nn; sum-nn)
open import Arithmetic.ColumnReplacement using (sum-point)

private variable m d : ℕ

-- x at the word v₀, 0 elsewhere.
delta : Vec (Fin m) d → Vec (Fin m) d → ℤ → ℤ
delta [] [] x = x
delta (a ∷ v) (b ∷ w) x with a ≟ b
... | yes _ = delta v w x
... | no _ = + 0

delta-self : (v : Vec (Fin m) d) (x : ℤ) → delta v v x ≡ x
delta-self [] x = refl
delta-self (a ∷ v) x with a ≟ a
... | yes _ = delta-self v x
... | no ne = ⊥-elim (ne refl)

delta-off : (v w : Vec (Fin m) d) (x : ℤ) → v ≢ w → delta v w x ≡ + 0
delta-off [] [] x ne = ⊥-elim (ne refl)
delta-off (a ∷ v) (b ∷ w) x ne with a ≟ b
... | yes refl = delta-off v w x (λ e → ne (cong (a ∷_) e))
... | no _ = refl

box-delta : (w : Vec (Fin m) d) (x : ℤ) → box (λ v → delta v w x) ≡ x
box-delta {d = zero} [] x = refl
box-delta {m = m} {d = suc d} (b ∷ w) x = trans (sum-point (λ a → box (λ v → delta (a ∷ v) (b ∷ w) x)) b off) (trans (box-cong {d = d} step) (box-delta w x))
  where
  off : ∀ a → a ≢ b → box (λ v → delta (a ∷ v) (b ∷ w) x) ≡ + 0
  off a ne = box-vanishes {d = d} _ (λ v → dd a ne v)
    where
    dd : ∀ a → a ≢ b → ∀ v → delta (a ∷ v) (b ∷ w) x ≡ + 0
    dd a ne v with a ≟ b
    ... | yes e = ⊥-elim (ne e)
    ... | no _ = refl
  step : ∀ v → delta (b ∷ v) (b ∷ w) x ≡ delta v w x
  step v with b ≟ b
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

sub-add : ∀ a b → (a ℤ.- b) ℤ.+ b ≡ a
sub-add a b = trans (Z.+-assoc a (ℤ.- b) b) (trans (cong (λ y → a ℤ.+ y) (Z.+-inverseˡ b)) (Z.+-identityʳ a))

-- Removing a point.
punch : (F : Vec (Fin m) d → ℤ) (w : Vec (Fin m) d) → Vec (Fin m) d → ℤ
punch F w v = F v ℤ.- delta v w (F w)

punch-off : (F : Vec (Fin m) d → ℤ) (w v : Vec (Fin m) d) → v ≢ w → punch F w v ≡ F v
punch-off F w v ne = trans (cong (λ y → F v ℤ.- y) (delta-off v w (F w) ne)) (Z.+-identityʳ (F v))

punch-self : (F : Vec (Fin m) d → ℤ) (w : Vec (Fin m) d) → punch F w w ≡ + 0
punch-self F w = trans (cong (λ y → F w ℤ.- y) (delta-self w (F w))) (Z.+-inverseʳ (F w))

punch-nn : (F : Vec (Fin m) d → ℤ) → (∀ v → + 0 ℤ.≤ F v) → ∀ (w v : Vec (Fin m) d) → + 0 ℤ.≤ punch F w v
punch-nn F h w v with ≡-dec _≟_ v w
... | yes refl = subst (+ 0 ℤ.≤_) (sym (punch-self F v)) Z.≤-refl
... | no ne = subst (+ 0 ℤ.≤_) (sym (punch-off F w v ne)) (h v)

-- box F = F w + box (punch F w).
box-split : (F : Vec (Fin m) d → ℤ) (w : Vec (Fin m) d) → box F ≡ F w ℤ.+ box (punch F w)
box-split F w = trans (box-cong {F = F} {G = λ v → punch F w v ℤ.+ delta v w (F w)} (λ v → sym (sub-add (F v) (delta v w (F w)))))
  (trans (box-add (punch F w) (λ v → delta v w (F w)))
    (trans (cong (λ y → box (punch F w) ℤ.+ y) (box-delta w (F w))) (Z.+-comm (box (punch F w)) (F w))))

box-injective : ∀ {n} (g : Fin n → Vec (Fin m) d) → (∀ {i j} → g i ≡ g j → i ≡ j) →
  (F : Vec (Fin m) d → ℤ) → (∀ v → + 0 ℤ.≤ F v) → sum (λ i → F (g i)) ℤ.≤ box F
box-injective {n = zero} g inj F h = box-nn F h
box-injective {n = suc n} g inj F h = subst (sum (λ i → F (g i)) ℤ.≤_) (sym (box-split F (g zero)))
  (subst (λ y → y ℤ.≤ F (g zero) ℤ.+ box P) (sym lhs) (Z.+-monoʳ-≤ (F (g zero)) ih))
  where
  P = punch F (g zero)
  ih : sum (λ i → P (g (suc i))) ℤ.≤ box P
  ih = box-injective (λ i → g (suc i)) (λ e → suc-injective (inj e)) P (punch-nn F h (g zero))
  rest : ∀ i → F (g (suc i)) ≡ P (g (suc i))
  rest i = sym (punch-off F (g zero) (g (suc i)) (λ e → case (inj {suc i} {zero} e)))
    where case : suc i ≡ zero → ⊥
          case ()
  lhs : sum (λ i → F (g i)) ≡ F (g zero) ℤ.+ sum (λ i → P (g (suc i)))
  lhs = cong (λ y → F (g zero) ℤ.+ y) (sum-cong-≋ rest)
