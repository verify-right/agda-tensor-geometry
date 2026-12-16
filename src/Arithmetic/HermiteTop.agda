{-# OPTIONS --safe --without-K #-}
-- The top-coefficient functional of the Hermite jet matrix.
-- For a coefficient vector c on d = s·r monomials, c κ = Σ_ρ N κ ρ · (J c)ρ, because N·J = I (`Arithmetic.HermiteMatrix.NJ`).
-- With κ the top index and ρ = (node a, order n), the weights λ a n = N κ (a,n) give the assumption `Top` of
-- `Arithmetic.MultiplicityOrthogonality`: coeff P (d−1) = Σ_a Σ_{n<r} λ a n · coeff (taylor a P) n for deg P < d.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Arithmetic.HermiteTop {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Polynomial.ListRing.Propositional isRing using (Ring; Poly; coeff)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; toℕ; remQuot; combine) renaming (zero to fz; suc to fs)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; length; lookup)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as ≡
import Arithmetic.HermiteMatrix isRing as HM
import Polynomial.JetVanishing Ring as JV
open import Data.List.Base using (map)
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix; sum; _·_; I)
open import Finite.SumRing Ring using (sum-swap; sum-scale; sum-cong)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (*-distribʳ-sum)
open CommutativeRing Ring using (_+_; _*_; 0#; 1#; _≈_)

module _ (as : List A) (r : ℕ) (sep : JV.SepM (map (λ a → a , r) as)) where

  s = length as
  d = s ℕ.* r

  -- Σ_k I κ k · c k = c κ.
  I-sum : ∀ {n} (κ : Fin n) (c : Fin n → A) → sum (λ k → I κ k * c k) ≡ c κ
  I-sum {suc n} fz c = ≡.trans (≡.cong₂ _+_ (CommutativeRing.*-identityˡ Ring (c fz)) (zeros n (λ k → c (fs k)))) (CommutativeRing.+-identityʳ Ring _)
    where
    zeros : ∀ m (e : Fin m → A) → sum (λ k → I {suc m} fz (fs k) * e k) ≡ 0#
    zeros zero e = ≡.refl
    zeros (suc m) e = ≡.trans (≡.cong₂ _+_ (CommutativeRing.zeroˡ Ring _) (zeros m (λ k → e (fs k)))) (CommutativeRing.+-identityˡ Ring _)
  I-sum {suc n} (fs κ) c = ≡.trans (≡.cong₂ _+_ (CommutativeRing.zeroˡ Ring _) (I-sum κ (λ k → c (fs k)))) (CommutativeRing.+-identityˡ Ring _)

  -- Recovering a coefficient from the jets.
  coeff-from-jets : ∀ (c : Fin d → A) κ → c κ ≡ sum (λ ρ → HM.N as r sep κ ρ * sum (λ k → HM.J as r sep ρ k * c k))
  coeff-from-jets c κ = ≡.sym (≡.trans s1 (≡.trans s2 (≡.trans s3 (I-sum κ c))))
    where
    N = HM.N as r sep
    J = HM.J as r sep
    s1 : sum (λ ρ → N κ ρ * sum (λ k → J ρ k * c k)) ≡ sum (λ ρ → sum (λ k → N κ ρ * (J ρ k * c k)))
    s1 = sum-cong (λ ρ → sum-scale (N κ ρ) (λ k → J ρ k * c k))
    s2 : sum (λ ρ → sum (λ k → N κ ρ * (J ρ k * c k))) ≡ sum (λ k → sum (λ ρ → N κ ρ * (J ρ k * c k)))
    s2 = sum-swap (λ ρ k → N κ ρ * (J ρ k * c k))
    s3 : sum (λ k → sum (λ ρ → N κ ρ * (J ρ k * c k))) ≡ sum (λ k → I κ k * c k)
    s3 = sum-cong (λ k → ≡.trans (sum-cong (λ ρ → ≡.sym (CommutativeRing.*-assoc Ring (N κ ρ) (J ρ k) (c k))))
          (≡.trans (≡.sym (*-distribʳ-sum (c k) (λ ρ → N κ ρ * J ρ k))) (≡.cong (λ x → x * c k) (HM.NJ as r sep κ k))))
