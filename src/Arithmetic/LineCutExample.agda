{-# OPTIONS --safe --without-K #-}
-- A non-degenerate instance of Arithmetic.CutStep on a line.
--
-- Three collinear sites a, z, b sit at positions 0, 1, 3 of ℚ. The price of
-- a set is its diameter  δ X = max |x_i − x_j|  over i, j ∈ X, which is the
-- linear width |g p − g q| of Arithmetic.CutSiteHull for g(x) = x. The width
-- is w = 2δ, so e = w − δ = δ is nonzero. The cut at z splits Z = {a, b}
-- into Z⁺ = {a, z} and Z⁻ = {z, b}:
--   e Z⁺ + e Z⁻ = 1 + 2 ≤ 3 = e Z.
-- The seam K = {z} is a point, so w K = d z z = 0 and the hypothesis
-- `flat-w` holds although w ≠ δ. For a seam with two sites it would force
-- w = δ on K.
--
-- The laws sub, grows and cancel for δ are decided by exhaustion over the
-- 8 × 8 pairs of subsets of Fin 3; they are not derived for general n.
module Arithmetic.LineCutExample where

open import Arithmetic.CutStep {3} using (module Setting)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖; closedSide⁺; closedSide⁻; meet)
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; if_then_else_; _∧_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (all?)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∪_; _∩_; _∈_; _⊆_; Nonempty; Side; inside; outside)
open import Data.Fin.Subset.Properties using (x∈⁅y⁆⇒x≡y; _∈?_; _⊆?_; nonempty?)
open import Data.List.Base using (List; foldr; allFin)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _/_; _≤_; _⊔_; _-_; -_; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Vec.Base using (Vec; []; _∷_; here; there)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (⌊_⌋; True; toWitness; _→?_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans)

private
  a z b : Fin 3
  a = zero
  z = suc zero
  b = suc (suc zero)

  pos : Fin 3 → ℚ
  pos zero = 0ℚ
  pos (suc zero) = + 1 / 1
  pos (suc (suc zero)) = + 3 / 1

  Z C : Subset 3
  Z = inside ∷ outside ∷ inside ∷ []
  C = ⁅ z ⁆

  signs : Vec Sign 3
  signs = ⊕ ∷ 0s ∷ ⊖ ∷ []

  term : Subset 3 → Fin 3 → Fin 3 → ℚ
  term X i j = if ⌊ i ∈? X ⌋ ∧ ⌊ j ∈? X ⌋ then ∣ pos i - pos j ∣ else 0ℚ

  -- Diameter of the positions of X.
  δ : Subset 3 → ℚ
  δ X = foldr (λ i acc → foldr (λ j → term X i j ⊔_) acc (allFin 3)) 0ℚ (allFin 3)

  w : Subset 3 → ℚ
  w X = δ X + δ X

  -- Universal quantification over the subsets of Fin n.
  ∀subset? : ∀ {n : ℕ} {P : Subset n → Set} → (∀ A → Dec (P A)) → Dec (∀ A → P A)
  ∀subset? {ℕ.zero} {P} f with f []
  ... | yes p = yes λ { [] → p }
  ... | no ¬p = no λ h → ¬p (h [])
  ∀subset? {ℕ.suc n} {P} f with ∀subset? {n} (λ A → f (inside ∷ A))
    | ∀subset? {n} (λ A → f (outside ∷ A))
  ... | yes p | yes q = yes λ { (inside ∷ A) → p A ; (outside ∷ A) → q A }
  ... | no ¬p | _ = no λ h → ¬p (λ A → h (inside ∷ A))
  ... | _ | no ¬q = no λ h → ¬q (λ A → h (outside ∷ A))

  Sub : Subset 3 → Subset 3 → Set
  Sub A B = Nonempty (A ∩ B) → (δ (A ∪ B) + δ (A ∩ B)) ≤ (δ A + δ B)

  sub? : Dec (∀ A B → Sub A B)
  sub? = ∀subset? λ A → ∀subset? λ B →
    nonempty? (A ∩ B) →? (δ (A ∪ B) + δ (A ∩ B)) Q.≤? (δ A + δ B)

  sub₀ : ∀ A B → Sub A B
  sub₀ = toWitness {a? = sub?} _

  Grows : Subset 3 → Subset 3 → Set
  Grows A B = Nonempty A → A ⊆ B → δ A ≤ δ B

  grows? : Dec (∀ A B → Grows A B)
  grows? = ∀subset? λ A → ∀subset? λ B →
    nonempty? A →? ((A ⊆? B) →? (δ A Q.≤? δ B))

  grows₀ : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B
  grows₀ {A} {B} = toWitness {a? = grows?} _ A B

  point₀ : ∀ i → δ ⁅ i ⁆ ≡ 0ℚ
  point₀ zero = refl
  point₀ (suc zero) = refl
  point₀ (suc (suc zero)) = refl

  cancel₀ : ∀ (B : Subset 3) → Nonempty B → ∀ x y → (x + δ B) ≤ (y + δ B) → x ≤ y
  cancel₀ B _ x y h = subst₂≤ (back x (δ B)) (back y (δ B)) (Q.+-monoˡ-≤ (- δ B) h)
    where
    back : ∀ x k → (x + k) - k ≡ x
    back = solve-∀
    subst₂≤ : ∀ {a a′ b b′ : ℚ} → a ≡ a′ → b ≡ b′ → a ≤ b → a′ ≤ b′
    subst₂≤ refl refl h = h

  z∈K : z ∈ meet signs Z C
  z∈K = there here

  module St = Setting δ sub₀ point₀ grows₀ cancel₀ w

  between : St.Between a z b
  between = Q.≤-refl

  -- K = {z}.
  seam : ∀ {x} → x ∈ meet signs Z C → St.Between z x z
  seam {zero} ()
  seam {suc zero} _ = Q.≤-refl
  seam {suc (suc zero)} (there (there ()))

module Cut = St.Step signs Z C (a , here)
  (λ {x} h → subst (St.Hull Z) (sym (x∈⁅y⁆⇒x≡y z h))
    (St.Hull.segment {Z} {a} {z} {b} (St.Hull.given {Z} {a} here)
      (St.Hull.given {Z} {b} (there (there here))) between))
  z z z∈K z∈K (λ {x} h → seam {x} h) refl refl refl

-- e(Z⁺) + e(Z⁻) ≤ e(Z), here 1 + 2 ≤ 3.
cutting : St.e (closedSide⁺ signs Z C) + St.e (closedSide⁻ signs Z C) ≤ St.e Z
cutting = Cut.cutting

-- The excesses are nonzero.
e⁺ : St.e (closedSide⁺ signs Z C) ≡ + 1 / 1
e⁺ = refl

e⁻ : St.e (closedSide⁻ signs Z C) ≡ + 2 / 1
e⁻ = refl

e-Z : St.e Z ≡ + 3 / 1
e-Z = refl
