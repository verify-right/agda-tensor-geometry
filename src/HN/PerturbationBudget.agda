{-# OPTIONS --safe --without-K #-}
-- Compositional rank-Lipschitz budgets.
--
-- `Pairs.Lip V Δ B` (HN.PerturbationBound) says |Δ y − Δ x| ≤ B·(val y − val x) for x ≤ y.
-- The constant B is a budget that composes:
--     x ↦ val (x ∧ A)         has budget 1,
--     Δ₁ + Δ₂                 has budget B₁ + B₂,
--     −Δ                      has budget B,
--     w·Δ  (w ≥ 0)            has budget w·B,
--     Δ₁ − Δ₂                has budget B₁ + B₂.
-- Hence the weighted degree Dμ = Σ wᵢ val (x ∧ Aᵢ) has budget Σ wᵢ, and a difference of two
-- such degrees (the perturbation Δ = D₁ − D₂ of `HN.StabilityFlags`) has budget Σ wᵢ + Σ w′ᵢ.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.PerturbationBudget {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_≤_ to _≤ₙ_; _+_ to _+ₙ_; _*_ to _*ₙ_)
open import Data.Nat.Properties as ℕP using (≤-antisym)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Base
open import Data.Integer.Properties as ℤP using (+-mono-≤; ≤-trans; ≤-reflexive)
open import Data.Integer.Tactic.RingSolver
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation)
open import HN.PerturbationBound L using (module Pairs; mono-left)
import HN.WeightedDegree L as WD

module Budget (V : Valuation) where
  open Valuation V
  open WD.Core V using (Dℕ; Dμ)

  Lip : (A → ℤ) → ℤ → Set _
  Lip Δ B = Pairs.Lip V Δ B

  lip-cong : ∀ {Δ Δ′ B} → (∀ x → Δ x ≡ Δ′ x) → Lip Δ B → Lip Δ′ B
  lip-cong {Δ} {Δ′} e l x≤y with l x≤y
  ... | u , v = PE.subst₂ _≤ᶻ_ (PE.cong₂ _-_ (e _) (e _)) PE.refl u
              , PE.subst₂ _≤ᶻ_ (PE.cong₂ _-_ (e _) (e _)) PE.refl v

  lip-zero : ∀ {B} → 0ℤ ≤ᶻ B → Lip (λ _ → 0ℤ) B
  lip-zero {B} 0≤B {x} {y} x≤y = ≤-trans (≤-reflexive (z 0ℤ)) (nonneg 0≤B) , ≤-trans (≤-reflexive (z 0ℤ)) (nonneg 0≤B)
    where z : ∀ a → a - a ≡ 0ℤ
          z = solve-∀
          nonneg : 0ℤ ≤ᶻ B → 0ℤ ≤ᶻ B * (+ val y - + val x)
          nonneg h = ℤP.≤-trans (≤-reflexive (PE.sym (ℤP.*-zeroʳ B))) (mono-left B 0ℤ (+ val y - + val x) h (ℤP.i≤j⇒0≤j-i (Data.Integer.Base.+≤+ (val-mono x≤y))))

  lip-add : ∀ {Δ₁ Δ₂ B₁ B₂} → Lip Δ₁ B₁ → Lip Δ₂ B₂ → Lip (λ x → Δ₁ x + Δ₂ x) (B₁ + B₂)
  lip-add {Δ₁} {Δ₂} {B₁} {B₂} l₁ l₂ {x} {y} x≤y with l₁ x≤y | l₂ x≤y
  ... | u₁ , v₁ | u₂ , v₂ = ≤-trans (≤-reflexive (r₁ (Δ₁ y) (Δ₂ y) (Δ₁ x) (Δ₂ x))) (≤-trans (+-mono-≤ u₁ u₂) (≤-reflexive (s B₁ B₂ (+ val y - + val x))))
                          , ≤-trans (≤-reflexive (r₂ (Δ₁ y) (Δ₂ y) (Δ₁ x) (Δ₂ x))) (≤-trans (+-mono-≤ v₁ v₂) (≤-reflexive (s B₁ B₂ (+ val y - + val x))))
    where
    r₁ : ∀ a b c d → (a + b) - (c + d) ≡ (a - c) + (b - d)
    r₁ = solve-∀
    r₂ : ∀ a b c d → (c + d) - (a + b) ≡ (c - a) + (d - b)
    r₂ = solve-∀
    s : ∀ b₁ b₂ r → b₁ * r + b₂ * r ≡ (b₁ + b₂) * r
    s = solve-∀

  lip-neg : ∀ {Δ B} → Lip Δ B → Lip (λ x → 0ℤ - Δ x) B
  lip-neg {Δ} {B} l {x} {y} x≤y with l x≤y
  ... | u , v = ≤-trans (≤-reflexive (r (Δ y) (Δ x))) v , ≤-trans (≤-reflexive (r′ (Δ y) (Δ x))) u
    where
    r : ∀ a b → (0ℤ - a) - (0ℤ - b) ≡ b - a
    r = solve-∀
    r′ : ∀ a b → (0ℤ - b) - (0ℤ - a) ≡ a - b
    r′ = solve-∀

  lip-sub : ∀ {Δ₁ Δ₂ B₁ B₂} → Lip Δ₁ B₁ → Lip Δ₂ B₂ → Lip (λ x → Δ₁ x - Δ₂ x) (B₁ + B₂)
  lip-sub {Δ₁} {Δ₂} {B₁} {B₂} l₁ l₂ = lip-cong {Δ = λ x → Δ₁ x + (0ℤ - Δ₂ x)} {Δ′ = λ x → Δ₁ x - Δ₂ x} {B = B₁ + B₂} (λ x → sub-def (Δ₁ x) (Δ₂ x)) (lip-add {Δ₁ = Δ₁} {Δ₂ = λ x → 0ℤ - Δ₂ x} {B₁ = B₁} {B₂ = B₂} l₁ (lip-neg {Δ = Δ₂} {B = B₂} l₂))
    where sub-def : ∀ a b → a + (0ℤ - b) ≡ a - b
          sub-def = solve-∀

  lip-scale : ∀ {Δ B} (w : ℕ) → Lip Δ B → Lip (λ x → + w * Δ x) (+ w * B)
  lip-scale {Δ} {B} w l {x} {y} x≤y with l x≤y
  ... | u , v = ≤-trans (≤-reflexive (r (+ w) (Δ y) (Δ x))) (≤-trans (mono-left (+ w) _ _ w≥0 u) (≤-reflexive (s (+ w) B (+ val y - + val x))))
              , ≤-trans (≤-reflexive (r (+ w) (Δ x) (Δ y))) (≤-trans (mono-left (+ w) _ _ w≥0 v) (≤-reflexive (s (+ w) B (+ val y - + val x))))
    where
    w≥0 : 0ℤ ≤ᶻ + w
    w≥0 = Data.Integer.Base.+≤+ ℕ.z≤n
    r : ∀ k a b → k * a - k * b ≡ k * (a - b)
    r = solve-∀
    s : ∀ k b r → k * (b * r) ≡ (k * b) * r
    s = solve-∀

  -- x ↦ val (x ∧ b) has budget 1
  lip-meet : ∀ b → Lip (λ x → + val (x ∧ b)) (+ 1)
  lip-meet b {x} {y} x≤y = up , down
    where
    M : A
    M = x ∨ (y ∧ b)
    x∧M : val (x ∧ (y ∧ b)) ≡ val (x ∧ b)
    x∧M = ≤-antisym (val-mono (∧-greatest (x∧y≤x _ _) (trans (x∧y≤y _ _) (x∧y≤y y b))))
                    (val-mono (∧-greatest (x∧y≤x _ _) (∧-greatest (trans (x∧y≤x _ _) x≤y) (x∧y≤y _ _))))
    M≤y : M ≤ y
    M≤y = ∨-least x≤y (x∧y≤x y b)
    mod-eq : val M +ₙ val (x ∧ b) ≡ val x +ₙ val (y ∧ b)
    mod-eq = PE.trans (PE.cong (λ t → val M +ₙ t) (PE.sym x∧M)) (modular x (y ∧ b))
    key : val x +ₙ val (y ∧ b) ≤ₙ val y +ₙ val (x ∧ b)
    key = ℕP.≤-trans (ℕP.≤-reflexive (PE.sym mod-eq)) (ℕP.+-monoˡ-≤ (val (x ∧ b)) (val-mono M≤y))
    key′ : + val x + + val (y ∧ b) ≤ᶻ + val y + + val (x ∧ b)
    key′ = PE.subst₂ _≤ᶻ_ (ℤP.pos-+ (val x) (val (y ∧ b))) (ℤP.pos-+ (val y) (val (x ∧ b))) (Data.Integer.Base.+≤+ key)
    ring₁ : ∀ vx vy a b′ → (vy + b′) - (vx + a) ≡ ((+ 1) * (vy - vx)) - (a - b′)
    ring₁ = solve-∀
    up : + val (y ∧ b) - + val (x ∧ b) ≤ᶻ (+ 1) * (+ val y - + val x)
    up = ℤP.0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) (ring₁ (+ val x) (+ val y) (+ val (y ∧ b)) (+ val (x ∧ b))) (ℤP.i≤j⇒0≤j-i key′))
    x∧b≤y∧b : (x ∧ b) ≤ (y ∧ b)
    x∧b≤y∧b = ∧-greatest (trans (x∧y≤x _ _) x≤y) (x∧y≤y _ _)
    ring₂ : ∀ vx vy a b′ → ((+ 1) * (vy - vx)) - (a - b′) ≡ (vy - vx) + (b′ - a)
    ring₂ = solve-∀
    down : + val (x ∧ b) - + val (y ∧ b) ≤ᶻ (+ 1) * (+ val y - + val x)
    down = ℤP.0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) (PE.sym (ring₂ (+ val x) (+ val y) (+ val (x ∧ b)) (+ val (y ∧ b))))
             (≤-trans (≤-reflexive (PE.refl)) (≤-trans (+-mono-≤ (ℤP.i≤j⇒0≤j-i (Data.Integer.Base.+≤+ (val-mono x≤y))) (ℤP.i≤j⇒0≤j-i (Data.Integer.Base.+≤+ (val-mono x∧b≤y∧b)))) (≤-reflexive (PE.refl)))))

  lip-budget : ∀ {Δ B B′} → B ≡ B′ → Lip Δ B → Lip Δ B′
  lip-budget PE.refl l = l

  -- total weight of a weight family
  weight : List (ℕ × A) → ℕ
  weight [] = 0
  weight ((w , _) ∷ μ) = w +ₙ weight μ

  -- The weighted degree Dμ = Σ wᵢ·val (x ∧ Aᵢ) has budget Σ wᵢ.
  lip-Dμ : ∀ μ → Lip (Dμ μ) (+ weight μ)
  lip-Dμ [] = lip-zero {B = + 0} (Data.Integer.Base.+≤+ ℕ.z≤n)
  lip-Dμ ((w , b) ∷ μ) = lip-budget {Δ = Dμ ((w , b) ∷ μ)} {B = (+ w * + 1) + + weight μ} (budget w (weight μ))
    (lip-cong {Δ = λ x → (+ w * + val (x ∧ b)) + Dμ μ x} {Δ′ = Dμ ((w , b) ∷ μ)} {B = (+ w * + 1) + + weight μ} (λ x → cast w (val (x ∧ b)) (Dℕ μ x))
      (lip-add {Δ₁ = λ x → + w * + val (x ∧ b)} {Δ₂ = Dμ μ} {B₁ = + w * + 1} {B₂ = + weight μ}
        (lip-scale {Δ = λ x → + val (x ∧ b)} {B = + 1} w (lip-meet b)) (lip-Dμ μ)))
    where
    cast : ∀ w v d → (+ w * + v) + + d ≡ + (w *ₙ v +ₙ d)
    cast w v d = PE.trans (PE.cong (λ t → t + + d) (PE.sym (ℤP.pos-* w v))) (PE.sym (ℤP.pos-+ (w *ₙ v) d))
    mul1 : ∀ x → x * (+ 1) ≡ x
    mul1 = solve-∀
    budget : ∀ w k → (+ w * + 1) + + k ≡ + (w +ₙ k)
    budget w k = PE.trans (PE.cong (λ t → t + + k) (mul1 (+ w))) (PE.sym (ℤP.pos-+ w k))

  -- the perturbation D₁ − D₂ of two weighted degrees
  lip-Δ : ∀ μ μ′ → Lip (λ x → Dμ μ x - Dμ μ′ x) (+ weight μ + + weight μ′)
  lip-Δ μ μ′ = lip-sub {Δ₁ = Dμ μ} {Δ₂ = Dμ μ′} {B₁ = + weight μ} {B₂ = + weight μ′} (lip-Dμ μ) (lip-Dμ μ′)
