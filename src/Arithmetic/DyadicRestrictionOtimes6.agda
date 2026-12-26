{-# OPTIONS --safe --without-K #-}
-- ⊗-compatibility of the dyadic comparison at two different levels j and k.
--
-- Correspondence with the paper: UNRESOLVED (see `Arithmetic.DyadicRestrictionOtimes3`, `…Otimes4`).
--
-- The block of (X ⊕ X′)ⁿ indexed by j zeros is the tensor Xʲ ⊗ X′ᵏ with n = j + k.  It is not the
-- tensor (X ⊗ X′)ⁿ, so the mixed statement is about `block z j k X X′ = kron (Xʲ) (X′ᵏ)` and not about
-- `Approx` of `kron z X X′`.  `ApproxK` is `Approx` with the tensors Yⁿ, Xⁿ replaced by arbitrary S, T and
-- with the divisibility exponent e given explicitly.
--
--   Approx→K        Approx h k c n X Y  ⇒  ApproxK h k (c·n) n (Yⁿ) (Xⁿ)
--   Approx-otimes₂  Approx h₁ (2s+1) c₁ j X Y,  Approx h₂ (2s+1) c₂ k X′ Y′,  Y and X′ of bounded entry height (a , β)
--                   ⇒  ApproxK (hBudget₂ σ σ′ j k h₁ h₂) s e (j + k) (Yʲ ⊗ Y′ᵏ) (Xʲ ⊗ X′ᵏ)
--   provided the rate (slack) conditions, for all j and k,
--       k·a + e ≤ c₁·j ,  k·β + (e+1) ≤ c₁·j ,  denP + e ≤ c₂·k ,  magP + (e+1) ≤ c₂·k .
--   They hold for e = c·(j+k) only if c₁·j ≥ (c+a)(j+k) and c₂·k ≥ (c+…)(j+k): the rates c₁, c₂ must be at
--   least of order (j+k)/j and (j+k)/k.  For a fixed ratio j/(j+k) ≥ ρ > 0 this is a linear condition on c₁,c₂;
--   it cannot hold uniformly in j/(j+k) → 0.
module Arithmetic.DyadicRestrictionOtimes6 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; Div2; Small; Approx)
open import Arithmetic.DyadicRestrictionTrans using (Div2-+)
open import Arithmetic.DyadicRestrictionTransitive using (Div2-mono; Small-mono; Small-+; Dims-power; copies-le)
open import Arithmetic.DyadicRestrictionCopies using (HtRestricts-copies)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (Dims-copies)
open import Arithmetic.DyadicRestrictionCopiesKron using (copies-kron)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts→Ht)
open import Arithmetic.DyadicRestrictionOtimes using (HtRestricts-kron)
open import Arithmetic.DyadicRestrictionOtimes3
open import Arithmetic.DyadicRestrictionOtimes4 using (denP; magP; Dims-zip; scaleShape; scaleZ; P-Dy)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; unpair; module Ops)
open Ops CS using (kron; power)
open import Data.Maybe.Base using (nothing)
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)
import Data.Rational.Properties as QP
import Tactic.RingSolver.NonReflective (fromCommutativeRing QP.+-*-commutativeRing (λ _ → nothing)) as RS

private
  variable
    ds es fs gs : Shape

record ApproxK (h s e n : ℕ) (S T : Tensor gs) : Set where
  field
    m       : ℕ
    m-bound : m ^ suc s ≤ 2 ^ n
    Pₙ Gₙ Lₙ : Tensor gs
    restr   : HtRestricts h (copies m S) Pₙ
    high    : ∀ i → Div2 e (Gₙ i)
    low     : ∀ i → Small e (Lₙ i)
    split   : ∀ i → T i ≡ Pₙ i ℚ.+ (Gₙ i ℚ.+ Lₙ i)

Approx→K : ∀ {h s c n} {X Y : Tensor ds} → Approx h s c n X Y → ApproxK h s (c ×ₙ n) n (power Y n) (power X n)
Approx→K a = record { m = m; m-bound = m-bound; Pₙ = Pₙ; Gₙ = Gₙ; Lₙ = Lₙ
  ; restr = restr; high = high; low = low; split = split }
  where open Approx a

-- The block Xʲ ⊗ X′ᵏ.
block : (z : Zip _×ₙ_ ds es fs) (j k : ℕ) → Tensor ds → Tensor es → Tensor (scaleShape (_^ j) (_^ k) z)
block z j k X X′ = kron (scaleZ (_^ j) (_^ k) z) (power X j) (power X′ k)

-- Height of the composite: kron of the restrictions, after the selector `copies-kron`.
hBudget₂ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
hBudget₂ σ σ′ j k h₁ h₂ = ((h₁ +ₙ h₂) +ₙ 0) +ₙ ((j +ₙ σ ×ₙ j) +ₙ (k +ₙ σ′ ×ₙ k))

-- (m·m′)^(s+1) ≤ 2^(j+k) when m^(2s+2) ≤ 2^j and m′^(2s+2) ≤ 2^k.
sq-le : ∀ u N → u ×ₙ u ≤ N → u ≤ N
sq-le zero    N _  = ℕ.z≤n
sq-le (suc u) N le = NP.≤-trans (NP.m≤m*n (suc u) (suc u)) le

copies-bound-mix : ∀ s m m′ j k → m ^ (suc s ℕ.+ suc s) ≤ 2 ^ j → m′ ^ (suc s ℕ.+ suc s) ≤ 2 ^ k →
  (m ×ₙ m′) ^ suc s ≤ 2 ^ (j +ₙ k)
copies-bound-mix s m m′ j k a b = sq-le u (2 ^ (j +ₙ k))
  (NP.≤-trans (NP.≤-reflexive (trans (sym (NP.^-distribˡ-+-* (m ×ₙ m′) (suc s) (suc s)))
                                     (NP.^-distribʳ-* (suc s ℕ.+ suc s) m m′)))
  (NP.≤-trans (NP.*-mono-≤ a b) (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 j k)))))
  where u = (m ×ₙ m′) ^ suc s

private
  ident : ∀ p g l p′ g′ l′ x′ → x′ ≡ p′ ℚ.+ (g′ ℚ.+ l′) →
    (p ℚ.+ (g ℚ.+ l)) ℚ.* x′ ≡ p ℚ.* p′ ℚ.+ ((p ℚ.* g′ ℚ.+ g ℚ.* x′) ℚ.+ (p ℚ.* l′ ℚ.+ l ℚ.* x′))
  ident p g l p′ g′ l′ .(p′ ℚ.+ (g′ ℚ.+ l′)) refl =
    RS.solve 6 (λ p g l p′ g′ l′ →
      ((p RS.⊕ (g RS.⊕ l)) RS.⊗ (p′ RS.⊕ (g′ RS.⊕ l′))) RS.⊜
      ((p RS.⊗ p′) RS.⊕ (((p RS.⊗ g′) RS.⊕ (g RS.⊗ (p′ RS.⊕ (g′ RS.⊕ l′)))) RS.⊕ ((p RS.⊗ l′) RS.⊕ (l RS.⊗ (p′ RS.⊕ (g′ RS.⊕ l′))))))) refl
      p g l p′ g′ l′

Approx-otimes₂ : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) {σ σ′ a β h₁ h₂ s e c₁ c₂ j k}
  {X Y : Tensor ds} {X′ Y′ : Tensor es} →
  Dims σ ds → Dims σ′ es → Bounded a β Y → Bounded a β X′ →
  k ×ₙ a +ₙ e ≤ c₁ ×ₙ j → k ×ₙ β +ₙ suc e ≤ c₁ ×ₙ j →
  denP (length ds) j a h₁ +ₙ e ≤ c₂ ×ₙ k → magP (length ds) j β σ h₁ +ₙ suc e ≤ c₂ ×ₙ k →
  Approx h₁ (s +ₙ suc s) c₁ j X Y → Approx h₂ (s +ₙ suc s) c₂ k X′ Y′ →
  ApproxK (hBudget₂ σ σ′ j k h₁ h₂) s e (j +ₙ k) (block z j k Y Y′) (block z j k X X′)
Approx-otimes₂ {ds} {es} {fs} z {σ} {σ′} {a} {β} {h₁} {h₂} {s} {e} {c₁} {c₂} {j} {k} {X} {Y} {X′} {Y′}
  dσ dσ′ bY bX′ hD₁ hS₁ hD₂ hS₂ a₁ a₂ = record
  { m = m₁ ×ₙ m₂
  ; m-bound = copies-bound-mix s m₁ m₂ j k A₁.m-bound A₂.m-bound
  ; Pₙ = kron pz A₁.Pₙ A₂.Pₙ
  ; Gₙ = λ y → kron pz A₁.Pₙ A₂.Gₙ y ℚ.+ kron pz A₁.Gₙ (power X′ k) y
  ; Lₙ = λ y → kron pz A₁.Pₙ A₂.Lₙ y ℚ.+ kron pz A₁.Lₙ (power X′ k) y
  ; restr = HtRestricts-trans dT2 R1 R2
  ; high = λ y → Div2-+ {e}
      (Div2-kron {k = denP (length ds) j a h₁} pz {A₁.Pₙ} {A₂.Gₙ} (P-Dy {σ = σ} {a = a} {β = β} {h = h₁} {k = s} {n = j} a₁ dσ bY) (λ i → Div2-mono hD₂ (A₂.high i)) y)
      (Div2-kronʳ {k = k ×ₙ a} pz {A₁.Gₙ} {power X′ k} (λ i → Div2-mono hD₁ (A₁.high i)) (Dy-power {a = a} {β = β} X′ k bX′) y)
  ; low = λ y → Small-+ {e}
      (Small-kron {t = magP (length ds) j β σ h₁} {j = suc e} pz {A₁.Pₙ} {A₂.Lₙ}
        (λ i → Mag-Dy NP.≤-refl (P-Dy {σ = σ} {a = a} {β = β} {h = h₁} {k = s} {n = j} a₁ dσ bY i)) (λ i → Small-mono hS₂ (A₂.low i)) y)
      (Small-kronʳ {t = k ×ₙ β} {j = suc e} pz {A₁.Lₙ} {power X′ k}
        (λ i → Small-mono hS₁ (A₁.low i)) (λ i → Mag-Dy NP.≤-refl (Dy-power {a = a} {β = β} X′ k bX′ i)) y)
  ; split = λ y → splitAt (proj₁ (unpair pz y)) (proj₂ (unpair pz y))
  }
  where
  module A₁ = Approx a₁
  module A₂ = Approx a₂
  splitAt : ∀ u v → power X j u ℚ.* power X′ k v ≡
    A₁.Pₙ u ℚ.* A₂.Pₙ v ℚ.+ ((A₁.Pₙ u ℚ.* A₂.Gₙ v ℚ.+ A₁.Gₙ u ℚ.* power X′ k v) ℚ.+ (A₁.Pₙ u ℚ.* A₂.Lₙ v ℚ.+ A₁.Lₙ u ℚ.* power X′ k v))
  splitAt u v = trans (cong (ℚ._* power X′ k v) (A₁.split u))
    (ident (A₁.Pₙ u) (A₁.Gₙ u) (A₁.Lₙ u) (A₂.Pₙ v) (A₂.Gₙ v) (A₂.Lₙ v) (power X′ k v) (A₂.split v))
  m₁ m₂ : ℕ
  m₁ = A₁.m
  m₂ = A₂.m
  pz : Zip _×ₙ_ (map (_^ j) ds) (map (_^ k) es) (scaleShape (_^ j) (_^ k) z)
  pz = scaleZ (_^ j) (_^ k) z
  z′ = scaleZ (m₁ ×ₙ_) (m₂ ×ₙ_) pz
  le₁ : m₁ ≤ 2 ^ j
  le₁ = copies-le {s +ₙ suc s} {m₁} {j} A₁.m-bound
  le₂ : m₂ ≤ 2 ^ k
  le₂ = copies-le {s +ₙ suc s} {m₂} {k} A₂.m-bound
  dT2 : Dims ((j +ₙ σ ×ₙ j) +ₙ (k +ₙ σ′ ×ₙ k)) (scaleShape (m₁ ×ₙ_) (m₂ ×ₙ_) pz)
  dT2 = Dims-zip {a = j +ₙ σ ×ₙ j} {b = k +ₙ σ′ ×ₙ k} z′ (Dims-copies {j} {σ ×ₙ j} {m₁} le₁ (Dims-power {σ} j dσ)) (Dims-copies {k} {σ′ ×ₙ k} {m₂} le₂ (Dims-power {σ′} k dσ′))
  R1 : HtRestricts 0 (copies (m₁ ×ₙ m₂) (kron pz (power Y j) (power Y′ k))) (kron z′ (copies m₁ (power Y j)) (copies m₂ (power Y′ k)))
  R1 = SelRestricts→Ht (copies-kron m₁ m₂ pz z′ (power Y j) (power Y′ k))
  R2 : HtRestricts (h₁ +ₙ h₂) (kron z′ (copies m₁ (power Y j)) (copies m₂ (power Y′ k))) (kron pz A₁.Pₙ A₂.Pₙ)
  R2 = HtRestricts-kron z′ pz A₁.restr A₂.restr
