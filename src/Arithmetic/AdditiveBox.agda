{-# OPTIONS --safe --without-K #-}
-- Additive maps commute with finite sums and word sums, and a word sum with one nonzero term is that term.
--   `Additive.sum-add`  φ(Σᵢ fᵢ) = Σᵢ φ fᵢ            for any map φ with φ 0 = 0, φ(x+y) = φx + φy;
--   `Additive.box-add`  φ(Σ_{words σ} Fσ) = Σ_σ φ(Fσ)  (`Matrix.Determinant.box`);
--   `sum-single`        if fⱼ = 0 for j ≠ i then Σ f = fᵢ;
--   `box-single`        if Fσ = 0 for σ ≠ σ₀ then box F = F σ₀.
-- `Matrix.Determinant.Hom.box-hom` is the case of a ring homomorphism; no multiplicativity is needed here.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.AdditiveBox {c ℓ} (S : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; []; _∷_; head)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Nullary using (¬_)
import Algebra.Properties.CommutativeMonoid.Sum as SumP
import Matrix.Determinant as Det
open CommutativeRing S
open SumP +-commutativeMonoid using (sum; sum-cong-≋)
open Det S using (box; box-cong; box-const-zero)

private variable m d n : ℕ

module Additive {c′ ℓ′} (T : CommutativeRing c′ ℓ′) (φ : Carrier → CommutativeRing.Carrier T)
  (φ0 : CommutativeRing._≈_ T (φ 0#) (CommutativeRing.0# T))
  (φ+ : ∀ x y → CommutativeRing._≈_ T (φ (x + y)) (CommutativeRing._+_ T (φ x) (φ y))) where
  private
    module T = CommutativeRing T
    module TS = SumP T.+-commutativeMonoid
    module TB = Det T

  sum-add : (f : Fin n → Carrier) → φ (sum f) T.≈ TS.sum (λ i → φ (f i))
  sum-add {zero} f = φ0
  sum-add {suc n} f = T.trans (φ+ _ _) (T.+-cong T.refl (sum-add (λ i → f (fs i))))

  box-add : (F : Vec (Fin m) d → Carrier) → φ (box F) T.≈ TB.box (λ σ → φ (F σ))
  box-add {d = zero} F = T.refl
  box-add {m = m} {d = suc d} F = T.trans (sum-add (λ a → box (λ v → F (a ∷ v))))
    (TS.sum-cong-≋ {m} (λ a → box-add (λ σ → F (a ∷ σ))))

sum-zero : (f : Fin n → Carrier) → (∀ j → f j ≈ 0#) → sum f ≈ 0#
sum-zero {zero} f h = refl
sum-zero {suc n} f h = trans (+-cong (h fz) (sum-zero (λ j → f (fs j)) (λ j → h (fs j)))) (+-identityˡ 0#)

sum-single : (f : Fin n → Carrier) (i : Fin n) → (∀ j → ¬ (j ≡ i) → f j ≈ 0#) → sum f ≈ f i
sum-single f fz h = trans (+-cong refl (sum-zero (λ j → f (fs j)) (λ j → h (fs j) (λ ())))) (+-identityʳ _)
sum-single {suc n} f (fs i) h = trans (+-cong (h fz (λ ())) (sum-single (λ j → f (fs j)) i (λ j ne → h (fs j) (λ e → ne (fs-inj e)))))
  (+-identityˡ _)
  where
  fs-inj : ∀ {j k : Fin n} → fs j ≡ fs k → j ≡ k
  fs-inj P.refl = P.refl

box-zero : (F : Vec (Fin m) d → Carrier) → (∀ σ → F σ ≈ 0#) → box F ≈ 0#
box-zero {d = d} F h = trans (box-cong {d = d} {F = F} {G = λ _ → 0#} h) (box-const-zero {d = d})

box-single : (F : Vec (Fin m) d → Carrier) (σ₀ : Vec (Fin m) d) → (∀ σ → ¬ (σ ≡ σ₀) → F σ ≈ 0#) → box F ≈ F σ₀
box-single {d = zero} F [] h = refl
box-single {d = suc d} F (a₀ ∷ σ₀) h = trans
  (sum-single (λ a → box (λ v → F (a ∷ v))) a₀ (λ a ne → box-zero (λ v → F (a ∷ v)) (λ σ → h (a ∷ σ) (λ e → ne (P.cong head e)))))
  (box-single (λ v → F (a₀ ∷ v)) σ₀ (λ σ ne → h (a₀ ∷ σ) (λ e → ne (P.cong (λ u → Data.Vec.Base.tail u) e))))
