{-# OPTIONS --safe --without-K #-}
-- The step `between-split` of Arithmetic.CutSiteHullPrice with an
-- irrational length.
--
-- Three sites sit on the diagonal at (0,0), (1/2,1/2), (1,1). The price
-- of a set is its diameter in the carrier ℚ(√2) of
-- Arithmetic.QuadraticLength: δ {(0,0),(1,1)} = (0, 1) = √2, the Euclidean
-- distance, which is not rational. The pair price is the diagonal length
-- (`pair-length`), and the midpoint split gives
--   d 0 1 + d 1 2 ≤ d 0 2,   i.e.   (0,1/2) + (0,1/2) ≤ (0,1)  (= √2/2 + √2/2 ≤ √2).
--
-- The laws sub, grows and cancel for δ are decided by exhaustion over the
-- subsets of Fin 3.
module Arithmetic.QuadraticLengthExample where

open import Arithmetic.QuadraticLength
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.CutSiteHullPrice {3} using (module SitesOver)
open import Arithmetic.ConvexSplit using (Point; Split; split; module Blend)
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (if_then_else_; _∧_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∪_; _∩_; _⊆_; Nonempty; inside; outside)
open import Data.Fin.Subset.Properties using (_∈?_; _⊆?_; nonempty?)
open import Data.List.Base using (foldr; allFin)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _⊔_; _-_; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (⌊_⌋; toWitness; _→?_; _×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  open OrderedAbelianGroup ℚ√2-group using (cancelʳ)

  half : ℚ
  half = + 1 / 2

  pos : Fin 3 → ℚ
  pos zero = 0ℚ
  pos (suc zero) = half
  pos (suc (suc zero)) = + 1 / 1

  pts : Vec Point 3
  pts = (0ℚ , 0ℚ) ∷ (half , half) ∷ (+ 1 / 1 , + 1 / 1) ∷ []

  term : Subset 3 → Fin 3 → Fin 3 → ℚ
  term X i j = if ⌊ i ∈? X ⌋ ∧ ⌊ j ∈? X ⌋ then ∣ pos i - pos j ∣ else 0ℚ

  -- The diameter of the positions of X, as a multiple of √2.
  δ : Subset 3 → ℚ√2
  δ X = 0ℚ , foldr (λ i acc → foldr (λ j → term X i j ⊔_) acc (allFin 3)) 0ℚ (allFin 3)

  _≤?²_ : ∀ x y → Dec (x ≤² y)
  (a , b) ≤?² (c , d) = (a Q.≤? c) ×? (b Q.≤? d)

  ∀subset? : ∀ {n : ℕ} {P : Subset n → Set} → (∀ A → Dec (P A)) → Dec (∀ A → P A)
  ∀subset? {ℕ.zero} {P} f with f []
  ... | yes p = yes λ { [] → p }
  ... | no ¬p = no λ h → ¬p (h [])
  ∀subset? {ℕ.suc n} {P} f with ∀subset? {n} (λ A → f (inside ∷ A))
    | ∀subset? {n} (λ A → f (outside ∷ A))
  ... | yes p | yes q = yes λ { (inside ∷ A) → p A ; (outside ∷ A) → q A }
  ... | no ¬p | _ = no λ h → ¬p (λ A → h (inside ∷ A))
  ... | _ | no ¬q = no λ h → ¬q (λ A → h (outside ∷ A))

  sub? : Dec (∀ A B → Nonempty (A ∩ B) → (δ (A ∪ B) +² δ (A ∩ B)) ≤² (δ A +² δ B))
  sub? = ∀subset? λ A → ∀subset? λ B →
    nonempty? (A ∩ B) →? ((δ (A ∪ B) +² δ (A ∩ B)) ≤?² (δ A +² δ B))

  sub₀ : ∀ A B → Nonempty (A ∩ B) → (δ (A ∪ B) +² δ (A ∩ B)) ≤² (δ A +² δ B)
  sub₀ = toWitness {a? = sub?} _

  grows? : Dec (∀ A B → Nonempty A → A ⊆ B → δ A ≤² δ B)
  grows? = ∀subset? λ A → ∀subset? λ B →
    nonempty? A →? ((A ⊆? B) →? (δ A ≤?² δ B))

  grows₀ : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤² δ B
  grows₀ {A} {B} = toWitness {a? = grows?} _ A B

  point₀ : ∀ i → δ ⁅ i ⁆ ≡ (0ℚ , 0ℚ)
  point₀ zero = refl
  point₀ (suc zero) = refl
  point₀ (suc (suc zero)) = refl

  cancel₀ : ∀ B → Nonempty B → ∀ x y → (x +² δ B) ≤² (y +² δ B) → x ≤² y
  cancel₀ B _ x y = cancelʳ

  midpoint : Split (+ 1 / 1) (+ 1 / 1)
  midpoint = split _ _ (Q.nonNegative⁻¹ _) (Q.nonNegative⁻¹ _)

  module Sites = SitesOver ℚ√2-group ℚ√2-scaling pts diagonal-length diagonal-laws
    δ sub₀ point₀ grows₀ cancel₀

  pair-length : ∀ p q → Sites.d p q ≡ diagonal-length (lookup pts p) (lookup pts q)
  pair-length zero zero = refl
  pair-length zero (suc zero) = refl
  pair-length zero (suc (suc zero)) = refl
  pair-length (suc zero) zero = refl
  pair-length (suc zero) (suc zero) = refl
  pair-length (suc zero) (suc (suc zero)) = refl
  pair-length (suc (suc zero)) zero = refl
  pair-length (suc (suc zero)) (suc zero) = refl
  pair-length (suc (suc zero)) (suc (suc zero)) = refl

-- The midpoint site lies between the end sites: d 0 1 + d 1 2 ≤ d 0 2.
between : Sites.Between zero (suc zero) (suc (suc zero))
between = Sites.between-split pair-length midpoint {zero} {suc zero} {suc (suc zero)} refl

-- The end-to-end price is the irrational length √2.
diagonal : Sites.d zero (suc (suc zero)) ≡ √2
diagonal = refl
