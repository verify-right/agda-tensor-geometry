{-# OPTIONS --safe --without-K #-}
-- The group algebra ℤ[Perm] acting on tensors of the word basis; the Jucys–Murphy element X_m as an endomorphism.
--
-- Setting. A tensor of V^{⊗d}, V = ℤ^a, is a coefficient function T : Word a d → ℤ (`Tensor.WordBasis`); the Specht
-- lattice of a shape is a ℤ-submodule of these (`Arithmetic.SpechtVector`). A permutation σ of the d positions
-- acts by (σ·T)(w) = T(σ·w) (`Tensor.WordBasis.act`); this is a left action. The group algebra element
-- y = Σ cᵢ gᵢ ∈ ℤ[Perm] of `Arithmetic.PermGroupAlgebra`, whose gᵢ are arbitrary maps ℕ → ℕ, acts by
--     (y ▷ T)(w) = Σᵢ cᵢ · T(w ∘ cl gᵢ),      cl g = clamp of g to Fin d  (`Arithmetic.FinPermExtension`).
--
-- Results (a, d fixed; "Dp y" means every gᵢ in the list y maps {0,…,d-1} into itself).
--   * `▷-≃`:      y ≃ y' ⇒ y ▷ T = y' ▷ T  (well defined on ℤ[Perm]), pointwise equality of tensors.
--   * `▷-++`, `▷-add`, `▷-scale`: ▷ is additive in y, and y ▷ − is a ℤ-linear endomorphism of tensors.
--   * `▷-⊛`:      Dp x, Dp y ⇒ (x ⊛ y) ▷ T = x ▷ (y ▷ T)  (module law on d-preserving elements).
--   * `▷-gen-ext`: gen (ext σ) ▷ T = σ·T, so the action of S_d on tensors is the restriction of ▷.
--   * `jm-Dp`:    X_m is d-preserving for m < d.
--   * `jm-commutes`: for σ ∈ S_m (permuting {0,…,m-1}, fixing m, m < d), X_m ▷ (σ·T) = σ·(X_m ▷ T): the Jucys–Murphy
--     element X_m acts as a ℤ-linear endomorphism of tensors commuting with S_m. This uses `central` of
--     `Arithmetic.JucysMurphyCentral`.
-- Not here: X_m preserves the Specht lattice, eigenvalues on the Young basis (`reports/S8-bridge-blocker.md`).
-- Source: group algebra and Jucys–Murphy elements as in Okounkov–Vershik, Selecta Math. 2 (1996) 581–605, §2.
open import Data.Nat.Base using (ℕ)

module Arithmetic.PermWordAction (a d : ℕ) where

open import Data.Nat.Base using (_<_; _≤_; suc)
open import Data.Nat.Properties using (<-trans; <⇒≤)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver
open +-*-Solver
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Vec.Base using (lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong)
open import Relation.Binary.PropositionalEquality

open import Tensor.WordBasis using (Word; act)
import Tensor.WordBasis as W
open import Tensor.WordPermutation using (inv)
open import Arithmetic.PermGroupAlgebra
open import Arithmetic.FinPermExtension hiding (Dp)
import Arithmetic.FinPermExtension as F
open import Arithmetic.JucysMurphyRecursion using (tr; jm; jm₀)
open import Arithmetic.JucysMurphyGroupAlgebra using (gen; mapOne; jmE; unit)
open import Arithmetic.JucysMurphyCentral using (Stab; central; tr-bound)

private
  module P = W.Perm

-- g maps {0,…,d-1} into itself
Dp : Perm → Set
Dp = F.Dp {d}

Tensor : Set
Tensor = Word a d → ℤ

-- w ∘ cl g
wd : Perm → Word a d → Word a d
wd g w = tabulate (λ i → lookup w (cl g i))

infixr 7 _▷_
_▷_ : Elt Perm → Tensor → Tensor
(y ▷ T) w = eval (λ g → T (wd g w)) y

-- the position action on tensors
_·_ : W.Perm d → Tensor → Tensor
(σ · T) w = T (act σ w)

wd-cong : ∀ {g g'} → g ≈ g' → ∀ w → wd g w ≡ wd g' w
wd-cong e w = tabulate-cong (λ i → cong (lookup w) (cl-cong e i))

wd-ext : ∀ p w → wd (ext p) w ≡ act p w
wd-ext p w = tabulate-cong (λ i → cong (lookup w) (cl-ext p i))

wd-∘ : ∀ {g h} → Dp g → Dp h → ∀ w → wd (g ∙ h) w ≡ wd h (wd g w)
wd-∘ {g} {h} dg dh w = tabulate-cong (λ i → trans (cong (lookup w) (cl-∘ dg dh i))
  (sym (lookup∘tabulate (λ j → lookup w (cl g j)) (cl h i))))

------------------------------------------------------------------------
-- Well-definedness and linearity

▷-≃ : ∀ {y y'} → y ≃ y' → ∀ T w → (y ▷ T) w ≡ (y' ▷ T) w
▷-≃ e T w = e (λ g → T (wd g w)) (λ {g} {g'} g≈g' → cong T (wd-cong g≈g' w))

▷-++ : ∀ y y' T w → ((y ++ y') ▷ T) w ≡ (y ▷ T) w + (y' ▷ T) w
▷-++ y y' T w = eval-++ (λ g → T (wd g w)) y y'

▷-ext : ∀ y {T U} → (∀ w → T w ≡ U w) → ∀ w → (y ▷ T) w ≡ (y ▷ U) w
▷-ext y e w = eval-ext (λ g → e (wd g w)) y

▷-add : ∀ y T U w → (y ▷ (λ v → T v + U v)) w ≡ (y ▷ T) w + (y ▷ U) w
▷-add y T U w = eval-+ (λ g → T (wd g w)) (λ g → U (wd g w)) y

eval-scale : ∀ (k : ℤ) (φ : Perm → ℤ) y → eval (λ g → k * φ g) y ≡ k * eval φ y
eval-scale k φ [] = sym (Z.*-zeroʳ k)
eval-scale k φ ((c , g) ∷ y) =
  trans (cong (λ z → c * (k * φ g) + z) (eval-scale k φ y))
    (solve 4 (λ k c p e → c :* (k :* p) :+ k :* e := k :* (c :* p :+ e)) refl k c (φ g) (eval φ y))

▷-scale : ∀ y k T w → (y ▷ (λ v → k * T v)) w ≡ k * (y ▷ T) w
▷-scale y k T w = eval-scale k (λ g → T (wd g w)) y

------------------------------------------------------------------------
-- Module law on d-preserving elements

DpE : Elt Perm → Set
DpE = All (λ cg → Dp (proj₂ cg))

eval-ext-All : ∀ {φ ψ} {y : Elt Perm} → DpE y → (∀ g → Dp g → φ g ≡ ψ g) → eval φ y ≡ eval ψ y
eval-ext-All [] e = refl
eval-ext-All {φ} {ψ} {(c , g) ∷ y} (dg ∷ dy) e = cong₂ _+_ (cong (c *_) (e g dg)) (eval-ext-All dy e)

▷-⊛ : ∀ {x y} → DpE x → DpE y → ∀ T w → ((x ⊛ y) ▷ T) w ≡ (x ▷ (y ▷ T)) w
▷-⊛ {x} {y} dx dy T w =
  trans (eval-bil _∙_ (λ k → T (wd k w)) x y)
    (eval-ext-All dx (λ g dg → eval-ext-All dy (λ h dh → cong T (wd-∘ dg dh w))))

▷-gen : ∀ s T w → (gen s ▷ T) w ≡ T (wd s w)
▷-gen s T w = unit (T (wd s w))

▷-gen-ext : ∀ σ T w → (gen (ext σ) ▷ T) w ≡ (σ · T) w
▷-gen-ext σ T w = trans (▷-gen (ext σ) T w) (cong T (wd-ext σ w))

DpE-gen-ext : ∀ σ → DpE (gen (ext σ))
DpE-gen-ext σ = ext-Dp σ ∷ []

------------------------------------------------------------------------
-- The Jucys–Murphy element

DpE-mapOne : ∀ {l} → All Dp l → DpE (mapOne l)
DpE-mapOne [] = []
DpE-mapOne (p ∷ ps) = p ∷ DpE-mapOne ps

jm₀-Dp : ∀ {m} → m < d → ∀ r → r ≤ m → All Dp (jm₀ r m)
jm₀-Dp m<d Data.Nat.Base.zero r≤m = []
jm₀-Dp {m} m<d (suc j) j<m = tr-bound (<-trans j<m m<d) m<d ∷ jm₀-Dp m<d j (<⇒≤ j<m)

jm-Dp : ∀ {m} → m < d → DpE (jmE m)
jm-Dp {m} m<d = DpE-mapOne (jm₀-Dp m<d m Data.Nat.Properties.≤-refl)

-- σ ∈ S_m inside S_d gives a `Stab`
ext-Stab : ∀ {m} (m<d : m < d) (σ : W.Perm d) →
  (∀ i → toℕ i < m → toℕ (P.π σ i) < m) → (∀ i → toℕ i < m → toℕ (P.π⁻¹ σ i) < m) →
  P.π σ (fromℕ< m<d) ≡ fromℕ< m<d → Stab m (ext σ) (ext (inv σ))
ext-Stab {m} m<d σ s< t< fix = record
  { στ = ext-inv σ ; τσ = ext-inv (inv σ)
  ; σ< = λ n n<m → subst (_< m) (sym (ext-lt σ (<-trans n<m m<d))) (s< _ (subst (_< m) (sym (toℕ-fromℕ< _)) n<m))
  ; τ< = λ n n<m → subst (_< m) (sym (ext-lt (inv σ) (<-trans n<m m<d))) (t< _ (subst (_< m) (sym (toℕ-fromℕ< _)) n<m))
  ; σ-fix = trans (ext-lt σ m<d) (trans (cong toℕ fix) (toℕ-fromℕ< m<d)) }

-- σ X τ = X, τσ = 1 ⇒ σ X = X σ, as evaluation identities
central-commute : ∀ m σ τ → Stab m σ τ → (gen σ ⊛ jmE m) ≃ (jmE m ⊛ gen σ)
central-commute m σ τ st φ i =
  trans (eval-bil _∙_ φ (gen σ) (jmE m))
    (trans (unit-ext)
      (trans (sym lhs) (trans (central m σ τ st ψ ψ-inv) rhs)))
  where
  open Stab st
  ψ : Perm → ℤ
  ψ g = φ (g ∙ σ)
  ψ-inv : Inv _≈_ ψ
  ψ-inv e = i (λ x → e (σ x))
  unit-ext : eval (λ g → eval (λ h → φ (g ∙ h)) (jmE m)) (gen σ) ≡ eval (λ h → φ (σ ∙ h)) (jmE m)
  unit-ext = unit _
  lhs : eval ψ (gen σ ⊛ (jmE m ⊛ gen τ)) ≡ eval (λ h → φ (σ ∙ h)) (jmE m)
  lhs = trans (trans (eval-bil _∙_ ψ (gen σ) (jmE m ⊛ gen τ)) (unit _))
    (trans (eval-bil _∙_ (λ b → ψ (σ ∙ b)) (jmE m) (gen τ))
      (eval-ext (λ g → trans (unit _) (i (λ x → cong (λ z → σ (g z)) (τσ x)))) (jmE m)))
  rhs : eval ψ (jmE m) ≡ eval φ (jmE m ⊛ gen σ)
  rhs = trans (sym (eval-ext (λ g → unit _) (jmE m))) (sym (eval-bil _∙_ φ (jmE m) (gen σ)))

-- X_m commutes with S_m on tensors
jm-commutes : ∀ m (m<d : m < d) (σ : W.Perm d) →
  (∀ i → toℕ i < m → toℕ (P.π σ i) < m) → (∀ i → toℕ i < m → toℕ (P.π⁻¹ σ i) < m) →
  P.π σ (fromℕ< m<d) ≡ fromℕ< m<d →
  ∀ T w → (σ · (jmE m ▷ T)) w ≡ (jmE m ▷ (σ · T)) w
jm-commutes m m<d σ s< t< fix T w =
  trans (sym (▷-gen-ext σ (jmE m ▷ T) w))
    (trans (sym (▷-⊛ {gen (ext σ)} {jmE m} (DpE-gen-ext σ) (jm-Dp m<d) T w))
      (trans (▷-≃ {gen (ext σ) ⊛ jmE m} {jmE m ⊛ gen (ext σ)} (central-commute m (ext σ) (ext (inv σ)) (ext-Stab m<d σ s< t< fix)) T w)
        (trans (▷-⊛ {jmE m} {gen (ext σ)} (jm-Dp m<d) (DpE-gen-ext σ) T w)
          (▷-ext (jmE m) (λ v → ▷-gen-ext σ T v) w))))
