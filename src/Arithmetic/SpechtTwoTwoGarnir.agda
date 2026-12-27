{-# OPTIONS --safe --without-K #-}

-- The (2,2) Garnir relation from the Garnir vanishing principle.
--
-- t = [1 2 / 3 4], column set {1,3}, {2,4}.  Garnir set X = {2,3,4} with A = {3}, B = {2,4},
-- H = S_A × S_B = {1, (2 4)} ⊆ C_t, transversal R = {1, (2 3), (3 4)} of H in S_X
-- with signs +, −, −.  The signed sum over all six elements of S_X vanishes at e_t
-- (checked below by computation), (2 4) e_t = −e_t, so
--   2 (e_t − (2 3) e_t − (3 4) e_t) = 0
-- by Arithmetic.SignedEndomorphismSum.garnir-vanishing.  Cancelling 2 in ℚ gives
-- G-vanishes: e_t − (2 3) e_t − (3 4) e_t = 0, i.e. e_t₁ − e_t₂ − e_[12/43] = 0, the relation
-- Arithmetic.SpechtTwoTwo.garnir (that file proves it by computation).
-- Reference: James, LNM 682, §7–8; Fulton, Young Tableaux, §7.4.

module Arithmetic.SpechtTwoTwoGarnir where

import Algebra.Properties.Group as GroupProps

open import Algebra.Bundles using (AbelianGroup)
open import Algebra.Structures using (IsAbelianGroup)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.List.Base using (length)
open import Data.Rational using (ℚ; _+_; -_; 0ℚ; _<_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Function.Base using (_∘_)
open import Level using (0ℓ)

open import Arithmetic.SpechtTwoTwo
open import Arithmetic.SignedEndomorphismSum
open import Arithmetic.TorsionFreeCancellation
open import Data.Nat.Base using (suc)

private
  mk : ∀ {a b c d e f a′ b′ c′ d′ e′ f′} →
       a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → e ≡ e′ → f ≡ f′ →
       ⟨ a , b , c , d , e , f ⟩ ≡ ⟨ a′ , b′ , c′ , d′ , e′ , f′ ⟩
  mk refl refl refl refl refl refl = refl

zeroV : V
zeroV = ⟨ 0ℚ , 0ℚ , 0ℚ , 0ℚ , 0ℚ , 0ℚ ⟩

negV : V → V
negV ⟨ a , b , c , d , e , f ⟩ = ⟨ - a , - b , - c , - d , - e , - f ⟩

V-abelianGroup : AbelianGroup 0ℓ 0ℓ
V-abelianGroup = record
  { Carrier = V ; _≈_ = _≡_ ; _∙_ = _⊕_ ; ε = zeroV ; _⁻¹ = negV
  ; isAbelianGroup = record
    { isGroup = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record
            { isEquivalence = record { refl = refl ; sym = sym ; trans = trans }
            ; ∙-cong = cong₂ _⊕_ }
          ; assoc = λ { ⟨ a , b , c , d , e , f ⟩ ⟨ a′ , b′ , c′ , d′ , e′ , f′ ⟩ ⟨ a″ , b″ , c″ , d″ , e″ , f″ ⟩ →
              mk (ℚP.+-assoc a a′ a″) (ℚP.+-assoc b b′ b″) (ℚP.+-assoc c c′ c″)
                 (ℚP.+-assoc d d′ d″) (ℚP.+-assoc e e′ e″) (ℚP.+-assoc f f′ f″) } }
        ; identity =
            (λ { ⟨ a , b , c , d , e , f ⟩ → mk (ℚP.+-identityˡ a) (ℚP.+-identityˡ b) (ℚP.+-identityˡ c)
                                                (ℚP.+-identityˡ d) (ℚP.+-identityˡ e) (ℚP.+-identityˡ f) }) ,
            (λ { ⟨ a , b , c , d , e , f ⟩ → mk (ℚP.+-identityʳ a) (ℚP.+-identityʳ b) (ℚP.+-identityʳ c)
                                                (ℚP.+-identityʳ d) (ℚP.+-identityʳ e) (ℚP.+-identityʳ f) }) }
      ; inverse =
          (λ { ⟨ a , b , c , d , e , f ⟩ → mk (ℚP.+-inverseˡ a) (ℚP.+-inverseˡ b) (ℚP.+-inverseˡ c)
                                              (ℚP.+-inverseˡ d) (ℚP.+-inverseˡ e) (ℚP.+-inverseˡ f) }) ,
          (λ { ⟨ a , b , c , d , e , f ⟩ → mk (ℚP.+-inverseʳ a) (ℚP.+-inverseʳ b) (ℚP.+-inverseʳ c)
                                              (ℚP.+-inverseʳ d) (ℚP.+-inverseʳ e) (ℚP.+-inverseʳ f) })
      ; ⁻¹-cong = cong negV }
    ; comm = λ { ⟨ a , b , c , d , e , f ⟩ ⟨ a′ , b′ , c′ , d′ , e′ , f′ ⟩ →
        mk (ℚP.+-comm a a′) (ℚP.+-comm b b′) (ℚP.+-comm c c′)
           (ℚP.+-comm d d′) (ℚP.+-comm e e′) (ℚP.+-comm f f′) } } }

open Signed V-abelianGroup

-- the transpositions as signed endomorphisms of V
mkS : (f : V → V) → (∀ x y → f (x ⊕ y) ≡ f x ⊕ f y) → f zeroV ≡ zeroV → Bool → SEnd
mkS f f-⊕ f-0 b = record { fun = f ; fun-cong = cong f ; fun-∙ = f-⊕ ; fun-ε = f-0 ; sgn = b }

idS : SEnd
idS = mkS (λ x → x) (λ _ _ → refl) refl false

S₂₃ S₃₄ S₂₄ : SEnd
S₂₃ = mkS s₂₃ (λ { ⟨ _ , _ , _ , _ , _ , _ ⟩ ⟨ _ , _ , _ , _ , _ , _ ⟩ → refl }) refl true
S₃₄ = mkS s₃₄ (λ { ⟨ _ , _ , _ , _ , _ , _ ⟩ ⟨ _ , _ , _ , _ , _ , _ ⟩ → refl }) refl true
S₂₄ = mkS s₂₄ (λ { ⟨ _ , _ , _ , _ , _ , _ ⟩ ⟨ _ , _ , _ , _ , _ , _ ⟩ → refl }) refl true

H R : List SEnd
H = idS ∷ S₂₄ ∷ []
R = idS ∷ S₂₃ ∷ S₃₄ ∷ []

H-acts : All (λ h → Acts-by-sign h e₁) H
H-acts = refl ∷ refl ∷ []

-- N e_t = 0: the signed sum over all of S_{2,3,4}
N-vanishes : signed-sum (R ⋆ H) e₁ ≡ zeroV
N-vanishes = refl

twice-G : rep (length H) (signed-sum R e₁) ≡ zeroV
twice-G = garnir-vanishing R H e₁ H-acts N-vanishes

-- V is torsion-free: each coordinate is an additive map to ℚ (Arithmetic.TorsionFreeCancellation)
private
  open Pull V-abelianGroup
  coord : (φ : V → ℚ) → (∀ x y → φ (x ⊕ y) ≡ φ x + φ y) → φ zeroV ≡ 0ℚ →
          ∀ n v → rep (suc n) v ≡ zeroV → φ v ≡ 0ℚ
  coord φ φ-⊕ φ-0 = φ-torsionFree φ (cong φ) φ-⊕ φ-0

torsionFree-V : TorsionFree V-abelianGroup
torsionFree-V n ⟨ a , b , c , d , e , f ⟩ z =
  mk (coord V.p (λ _ _ → refl) refl n _ z) (coord V.q (λ _ _ → refl) refl n _ z)
     (coord V.r (λ _ _ → refl) refl n _ z) (coord V.s (λ _ _ → refl) refl n _ z)
     (coord V.t (λ _ _ → refl) refl n _ z) (coord V.u (λ _ _ → refl) refl n _ z)

-- Σ_{r∈R} sgn r · r e_t = e_t − (2 3) e_t − (3 4) e_t = 0
G-vanishes : signed-sum R e₁ ≡ zeroV
G-vanishes = garnir-cancel V-abelianGroup torsionFree-V {R} {H} {e₁} 1 refl twice-G

-- In an abelian group, x − y − z = 0 gives z = x − y.
private
  sum3 : ∀ {c ℓ} (A : AbelianGroup c ℓ) → let open AbelianGroup A in
         ∀ x y z → x ∙ (y ⁻¹ ∙ (z ⁻¹ ∙ ε)) ≈ ε → z ≈ x ∙ y ⁻¹
  sum3 A x y z eq = sym′ (trans′ (uniqueˡ-⁻¹ (x ∙ y ⁻¹) (z ⁻¹) eq′) (⁻¹-involutive z))
    where
    open AbelianGroup A renaming (sym to sym′; trans to trans′; refl to refl′)
    open GroupProps group
    eq′ : (x ∙ y ⁻¹) ∙ z ⁻¹ ≈ ε
    eq′ = trans′ (assoc x (y ⁻¹) (z ⁻¹)) (trans′ (∙-cong refl′ (∙-cong refl′ (sym′ (identityʳ _)))) eq)

-- (2,2) Garnir relation from G-vanishes: (2 3) e₁ = e₂ and (3 4) e₁ = e₃, so e₃ = e₁ − e₂.
e₃-from-G : e₃ ≡ e₁ ⊖ e₂
e₃-from-G = sum3 V-abelianGroup e₁ e₂ e₃ G-vanishes
