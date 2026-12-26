{-# OPTIONS --safe --without-K #-}
-- ⊗-compatibility of the dyadic comparison at one level n, for tensors of bounded entry height.
--
-- Correspondence with the paper: UNRESOLVED.  `Approx` is the reading of Definition 5.1 fixed in
-- `Arithmetic.DyadicRestriction`; the bounded-entry-height hypothesis is that of `Arithmetic.DyadicRestrictionOtimes3`.
-- This module does not claim that the result is Lemma 5.3 of "Arithmetic tensor geometry" (OpenAI, Dec. 2026).
--
--   Approx-otimes   Approx h₁ (2k+1) c₁ n X Y,  Approx h₂ (2k+1) c₂ n X′ Y′,  Y and X′ of bounded entry height (a , β)
--                   ⇒  Approx (hBudget σ σ′ n h₁ h₂) k c n (X ⊗ X′) (Y ⊗ Y′)
--   (σ, σ′ bound log₂ of the leg dimensions of X and X′), provided the rates satisfy
--       n·a + c·n ≤ c₁·n ,  n·β + (c·n + 1) ≤ c₁·n                       (G ⊗ X′ⁿ and L ⊗ X′ⁿ)
--       denP + c·n ≤ c₂·n ,  magP + (c·n + 1) ≤ c₂·n                      (P ⊗ G′ and P ⊗ L′)
--   with the explicit functions `denP` (denominator exponent of P) and `magP` (magnitude exponent of P).
--
-- Proof.  m·m′ copies of (Y ⊗ Y′)ⁿ restrict to (power-kron-sel, copies-kron) (m copies of Yⁿ) ⊗ (m′ copies of Y′ⁿ),
-- hence by `HtRestricts-kron` to P ⊗ P′, and a selector reindexes Pₙ ⊗ P′ₙ to the shape of (X ⊗ X′)ⁿ.  With
-- Xⁿ = P + G + L and X′ⁿ = P′ + G′ + L′ one has
--     Xⁿ ⊗ X′ⁿ = P ⊗ P′ + (P ⊗ G′ + G ⊗ X′ⁿ) + (P ⊗ L′ + L ⊗ X′ⁿ) ,
-- and the two brackets are estimated by `Div2-kron`, `Small-kron` using `Dy-act` for P and `Dy-power` for X′ⁿ.
module Arithmetic.DyadicRestrictionOtimes4 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; Div2; Small; Approx)
open import Arithmetic.DyadicRestrictionTrans using (Div2-+)
open import Arithmetic.DyadicRestrictionTransitive using (Div2-mono; Small-mono; Small-+; Dims-power; copies-le; length-map²)
open import Arithmetic.DyadicRestrictionCopies using (HtRestricts-copies; copies-bound-half)
open import Arithmetic.DyadicRestrictionCopiesOfCopies using (Dims-copies)
open import Arithmetic.DyadicRestrictionCopiesKron using (copies-kron)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts; SelRestricts→Ht; SelMaps-selMaps)
open import Arithmetic.DyadicRestrictionOtimes using (HtRestricts-kron)
open import Arithmetic.DyadicRestrictionOtimes2 using (selMaps; act-sel; SelMaps-selMaps)
open import Arithmetic.DyadicRestrictionPowerKron
  using (mulShape; powZip; hmap; gmap-hmap; pfOf⁻; gapp-pf⁻; power-kron-law; power-kron-sel)
open import Arithmetic.DyadicRestrictionOtimes3
open import Tensor.Finite CS
open import Tensor.Restriction CS using (Restricts; restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair; module Ops)
open Ops CS using (kron; power)
open import Data.Maybe.Base using (nothing)
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)
import Tactic.RingSolver.NonReflective (fromCommutativeRing QP.+-*-commutativeRing (λ _ → nothing)) as RS

private
  variable
    ds es fs : Shape

------------------------------------------------------------------------
-- Explicit budgets

-- Denominator exponent of Pₙ: r legs of height h, entries of Yⁿ in 2^(-n·a) ℤ.
denP : ℕ → ℕ → ℕ → ℕ → ℕ
denP r n a h = r ×ₙ h +ₙ n ×ₙ a

-- Magnitude exponent of Pₙ: |Pₙ| ≤ 2^(magP).  Legs of copies m Yⁿ have dimension ≤ 2^(n + σ·n).
magP : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
magP r n β σ h = r ×ₙ ((n +ₙ σ ×ₙ n) +ₙ (h +ₙ h)) +ₙ (n +ₙ n ×ₙ β)

-- Height of the composite restriction: four steps (selector, selector, kron of the two restrictions, reindexing),
-- joined by `HtRestricts-trans` at the middle shapes of dimension 2^(2n+σn+σ′n), 2^(2n+σn+σ′n), 2^(σn+σ′n).
hBudget : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
hBudget σ σ′ n h₁ h₂ =
  (((h₁ +ₙ h₂) +ₙ ((0 +ₙ 0) +ₙ ((n +ₙ n) +ₙ (σ ×ₙ n +ₙ σ′ ×ₙ n)))) +ₙ ((n +ₙ σ ×ₙ n) +ₙ (n +ₙ σ′ ×ₙ n))) +ₙ (σ ×ₙ n +ₙ σ′ ×ₙ n)

------------------------------------------------------------------------
-- Shapes

Dims-zip : ∀ {ds es fs a b} → Zip _×ₙ_ ds es fs → Dims a ds → Dims b es → Dims (a +ₙ b) fs
Dims-zip end       []       []       = []
Dims-zip {a = a} {b} (leg z) (p ∷ ps) (q ∷ qs) =
  NP.≤-trans (NP.*-mono-≤ p q) (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 a b))) ∷ Dims-zip {a = a} {b = b} z ps qs

-- Scaling the legs of a zip.
scaleShape : (f g : ℕ → ℕ) → Zip _×ₙ_ ds es fs → Shape
scaleShape f g end                 = []
scaleShape f g (leg {d} {e} z) = (f d ×ₙ g e) ∷ scaleShape f g z

scaleZ : (f g : ℕ → ℕ) (z : Zip _×ₙ_ ds es fs) → Zip _×ₙ_ (map f ds) (map g es) (scaleShape f g z)
scaleZ f g end       = end
scaleZ f g (leg z) = leg (scaleZ f g z)

-- Reindexing the legs d^n · e^n to (d·e)^n is a selector restriction.
reindex : (z : Zip _×ₙ_ ds es fs) (n : ℕ) → Tensor (mulShape z n) → Tensor (map (_^ n) fs)
reindex z n T y = T (hmap z n y)

reindex-sel : (z : Zip _×ₙ_ ds es fs) (n : ℕ) (T : Tensor (mulShape z n)) → SelRestricts T (reindex z n T)
reindex-sel z n T = restricts (selMaps (pfOf⁻ z n)) wit , SelMaps-selMaps (pfOf⁻ z n)
  where
  wit : act (selMaps (pfOf⁻ z n)) T ≈ᵗ reindex z n T
  wit y = trans (act-sel (pfOf⁻ z n) T y) (cong (maybe′ T 0ℚ) (gapp-pf⁻ z n y))

------------------------------------------------------------------------
-- Entry bounds of Pₙ

-- Pₙ is an image of m copies of Yⁿ under maps of height ≤ h.
P-Dy : ∀ {ds σ a β h k c n} {X Y : Tensor ds} (a₁ : Approx h (k +ₙ suc k) c n X Y) → Dims σ ds → Bounded a β Y →
  ∀ i → Dy (denP (length ds) n a h) (2 ^ magP (length ds) n β σ h) (Approx.Pₙ a₁ i)
P-Dy {ds} {σ} {a} {β} {h} {k} {n = n} {Y = Y} a₁ dσ bY i =
  subst (Dy _ _) (Restricts.witness (proj₁ restr) i) (Dy-mono bound (cast act-bound))
  where
  open Approx a₁
  mle : m ≤ 2 ^ n
  mle = copies-le {k +ₙ suc k} {m} {n} m-bound
  dm : Dims (n +ₙ σ ×ₙ n) (map (m ×ₙ_) (map (_^ n) ds))
  dm = Dims-copies {n} {σ ×ₙ n} {m} mle (Dims-power {σ} n dσ)
  dc : ∀ j → Dy (n ×ₙ a) (m ×ₙ 2 ^ (n ×ₙ β)) (copies m (power Y n) j)
  dc = Dy-copies m (Dy-power Y n bY)
  S : ℕ
  S = (n +ₙ σ ×ₙ n) +ₙ (h +ₙ h)
  act-bound : Dy (length (map (m ×ₙ_) (map (_^ n) ds)) ×ₙ h +ₙ n ×ₙ a)
                 (2 ^ (length (map (m ×ₙ_) (map (_^ n) ds)) ×ₙ S) ×ₙ (m ×ₙ 2 ^ (n ×ₙ β)))
                 (act (Restricts.maps (proj₁ restr)) (copies m (power Y n)) i)
  act-bound = Dy-act {h = h} {s = n +ₙ σ ×ₙ n} (proj₂ restr) dm dc i
  cast : Dy (length (map (m ×ₙ_) (map (_^ n) ds)) ×ₙ h +ₙ n ×ₙ a)
            (2 ^ (length (map (m ×ₙ_) (map (_^ n) ds)) ×ₙ S) ×ₙ (m ×ₙ 2 ^ (n ×ₙ β)))
            (act (Restricts.maps (proj₁ restr)) (copies m (power Y n)) i) →
         Dy (length ds ×ₙ h +ₙ n ×ₙ a) (2 ^ (length ds ×ₙ S) ×ₙ (m ×ₙ 2 ^ (n ×ₙ β)))
            (act (Restricts.maps (proj₁ restr)) (copies m (power Y n)) i)
  cast = subst (λ r → Dy (r ×ₙ h +ₙ n ×ₙ a) (2 ^ (r ×ₙ S) ×ₙ (m ×ₙ 2 ^ (n ×ₙ β)))
                         (act (Restricts.maps (proj₁ restr)) (copies m (power Y n)) i))
               (length-map² (m ×ₙ_) (_^ n) ds)
  bound : 2 ^ (length ds ×ₙ S) ×ₙ (m ×ₙ 2 ^ (n ×ₙ β)) ≤ 2 ^ magP (length ds) n β σ h
  bound = NP.≤-trans (NP.*-monoʳ-≤ (2 ^ (length ds ×ₙ S)) (NP.*-monoˡ-≤ (2 ^ (n ×ₙ β)) mle))
          (NP.≤-reflexive (sym (trans (NP.^-distribˡ-+-* 2 (length ds ×ₙ S) (n +ₙ n ×ₙ β))
                                      (cong (2 ^ (length ds ×ₙ S) ×ₙ_) (NP.^-distribˡ-+-* 2 n (n ×ₙ β))))))

------------------------------------------------------------------------
-- The split of (X ⊗ X′)ⁿ

private
  ident : ∀ p g l p′ g′ l′ x′ → x′ ≡ p′ ℚ.+ (g′ ℚ.+ l′) →
    (p ℚ.+ (g ℚ.+ l)) ℚ.* x′ ≡ p ℚ.* p′ ℚ.+ ((p ℚ.* g′ ℚ.+ g ℚ.* x′) ℚ.+ (p ℚ.* l′ ℚ.+ l ℚ.* x′))
  ident p g l p′ g′ l′ .(p′ ℚ.+ (g′ ℚ.+ l′)) refl =
    RS.solve 6 (λ p g l p′ g′ l′ →
      ((p RS.⊕ (g RS.⊕ l)) RS.⊗ (p′ RS.⊕ (g′ RS.⊕ l′))) RS.⊜
      ((p RS.⊗ p′) RS.⊕ (((p RS.⊗ g′) RS.⊕ (g RS.⊗ (p′ RS.⊕ (g′ RS.⊕ l′)))) RS.⊕ ((p RS.⊗ l′) RS.⊕ (l RS.⊗ (p′ RS.⊕ (g′ RS.⊕ l′))))))) refl
      p g l p′ g′ l′

split-law : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (n : ℕ) {X : Tensor ds} {X′ : Tensor es}
  {P G L : Tensor (map (_^ n) ds)} {P′ G′ L′ : Tensor (map (_^ n) es)} →
  (∀ i → power X n i ≡ P i ℚ.+ (G i ℚ.+ L i)) → (∀ j → power X′ n j ≡ P′ j ℚ.+ (G′ j ℚ.+ L′ j)) → ∀ y →
  power (kron z X X′) n y ≡
    kron (powZip z n) P P′ (hmap z n y) ℚ.+
    ((kron (powZip z n) P G′ (hmap z n y) ℚ.+ kron (powZip z n) G (power X′ n) (hmap z n y)) ℚ.+
     (kron (powZip z n) P L′ (hmap z n y) ℚ.+ kron (powZip z n) L (power X′ n) (hmap z n y)))
split-law z n {X} {X′} {P} {G} {L} {P′} {G′} {L′} eX eX′ y =
  trans (trans (cong (power (kron z X X′) n) (sym (gmap-hmap z n y))) (power-kron-law z n X X′ x))
  (trans (cong (ℚ._* power X′ n v) (eX u))
         (ident (P u) (G u) (L u) (P′ v) (G′ v) (L′ v) (power X′ n v) (eX′ v)))
  where
  x = hmap z n y
  u = proj₁ (unpair (powZip z n) x)
  v = proj₂ (unpair (powZip z n) x)

------------------------------------------------------------------------
-- ⊗-compatibility at one level

Approx-otimes : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) {σ σ′ a β h₁ h₂ k c c₁ c₂ n}
  {X Y : Tensor ds} {X′ Y′ : Tensor es} →
  Dims σ ds → Dims σ′ es → Bounded a β Y → Bounded a β X′ →
  n ×ₙ a +ₙ c ×ₙ n ≤ c₁ ×ₙ n → n ×ₙ β +ₙ suc (c ×ₙ n) ≤ c₁ ×ₙ n →
  denP (length ds) n a h₁ +ₙ c ×ₙ n ≤ c₂ ×ₙ n → magP (length ds) n β σ h₁ +ₙ suc (c ×ₙ n) ≤ c₂ ×ₙ n →
  Approx h₁ (k +ₙ suc k) c₁ n X Y → Approx h₂ (k +ₙ suc k) c₂ n X′ Y′ →
  Approx (hBudget σ σ′ n h₁ h₂) k c n (kron z X X′) (kron z Y Y′)
Approx-otimes {ds} {es} {fs} z {σ} {σ′} {a} {β} {h₁} {h₂} {k} {c} {c₁} {c₂} {n} {X} {Y} {X′} {Y′}
  dσ dσ′ bY bX′ hD₁ hS₁ hD₂ hS₂ a₁ a₂ = record
  { m = m₁ ×ₙ m₂
  ; m-bound = copies-bound-half k m₁ m₂ n A₁.m-bound A₂.m-bound
  ; Pₙ = reindex z n (kron pz A₁.Pₙ A₂.Pₙ)
  ; Gₙ = λ y → kron pz A₁.Pₙ A₂.Gₙ (hmap z n y) ℚ.+ kron pz A₁.Gₙ (power X′ n) (hmap z n y)
  ; Lₙ = λ y → kron pz A₁.Pₙ A₂.Lₙ (hmap z n y) ℚ.+ kron pz A₁.Lₙ (power X′ n) (hmap z n y)
  ; restr = restrAll
  ; high = λ y → Div2-+ {c ×ₙ n}
      (Div2-kron {k = denP (length ds) n a h₁} pz {A₁.Pₙ} {A₂.Gₙ} (P-Dy {σ = σ} {a = a} {β = β} {h = h₁} {k = k} {n = n} a₁ dσ bY) (λ i → Div2-mono hD₂ (A₂.high i)) (hmap z n y))
      (Div2-kronʳ {k = n ×ₙ a} pz {A₁.Gₙ} {power X′ n} (λ i → Div2-mono hD₁ (A₁.high i)) (Dy-power {a = a} {β = β} X′ n bX′) (hmap z n y))
  ; low = λ y → Small-+ {c ×ₙ n}
      (Small-kron {t = magP (length ds) n β σ h₁} {j = suc (c ×ₙ n)} pz {A₁.Pₙ} {A₂.Lₙ}
        (λ i → Mag-Dy NP.≤-refl (P-Dy {σ = σ} {a = a} {β = β} {h = h₁} {k = k} {n = n} a₁ dσ bY i)) (λ i → Small-mono hS₂ (A₂.low i)) (hmap z n y))
      (Small-kronʳ {t = n ×ₙ β} {j = suc (c ×ₙ n)} pz {A₁.Lₙ} {power X′ n}
        (λ i → Small-mono hS₁ (A₁.low i)) (λ i → Mag-Dy NP.≤-refl (Dy-power {a = a} {β = β} X′ n bX′ i)) (hmap z n y))
  ; split = split-law z n {X} {X′} {A₁.Pₙ} {A₁.Gₙ} {A₁.Lₙ} {A₂.Pₙ} {A₂.Gₙ} {A₂.Lₙ} A₁.split A₂.split
  }
  where
  module A₁ = Approx a₁
  module A₂ = Approx a₂
  m₁ m₂ : ℕ
  m₁ = A₁.m
  m₂ = A₂.m
  pz : Zip _×ₙ_ (map (_^ n) ds) (map (_^ n) es) (mulShape z n)
  pz = powZip z n
  z′ = scaleZ (m₁ ×ₙ_) (m₂ ×ₙ_) pz
  le₁ : m₁ ≤ 2 ^ n
  le₁ = copies-le {k +ₙ suc k} {m₁} {n} A₁.m-bound
  le₂ : m₂ ≤ 2 ^ n
  le₂ = copies-le {k +ₙ suc k} {m₂} {n} A₂.m-bound
  leMM : m₁ ×ₙ m₂ ≤ 2 ^ (n +ₙ n)
  leMM = NP.≤-trans (NP.*-mono-≤ le₁ le₂) (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 n n)))
  dA : Dims (σ ×ₙ n) (map (_^ n) ds)
  dA = Dims-power {σ} n dσ
  dB : Dims (σ′ ×ₙ n) (map (_^ n) es)
  dB = Dims-power {σ′} n dσ′
  dMul : Dims (σ ×ₙ n +ₙ σ′ ×ₙ n) (mulShape z n)
  dMul = Dims-zip {a = σ ×ₙ n} {b = σ′ ×ₙ n} pz dA dB
  dT1 : Dims ((n +ₙ n) +ₙ (σ ×ₙ n +ₙ σ′ ×ₙ n)) (map ((m₁ ×ₙ m₂) ×ₙ_) (mulShape z n))
  dT1 = Dims-copies {n +ₙ n} {σ ×ₙ n +ₙ σ′ ×ₙ n} {m₁ ×ₙ m₂} leMM dMul
  dT2 : Dims ((n +ₙ σ ×ₙ n) +ₙ (n +ₙ σ′ ×ₙ n)) (scaleShape (m₁ ×ₙ_) (m₂ ×ₙ_) pz)
  dT2 = Dims-zip {a = n +ₙ σ ×ₙ n} {b = n +ₙ σ′ ×ₙ n} z′ (Dims-copies {n} {σ ×ₙ n} {m₁} le₁ dA) (Dims-copies {n} {σ′ ×ₙ n} {m₂} le₂ dB)
  R0 : HtRestricts 0 (copies (m₁ ×ₙ m₂) (power (kron z Y Y′) n)) (copies (m₁ ×ₙ m₂) (kron pz (power Y n) (power Y′ n)))
  R0 = HtRestricts-copies (m₁ ×ₙ m₂) (SelRestricts→Ht (power-kron-sel z n Y Y′))
  R1 : HtRestricts 0 (copies (m₁ ×ₙ m₂) (kron pz (power Y n) (power Y′ n)))
                     (kron z′ (copies m₁ (power Y n)) (copies m₂ (power Y′ n)))
  R1 = SelRestricts→Ht (copies-kron m₁ m₂ pz z′ (power Y n) (power Y′ n))
  R2 : HtRestricts (h₁ +ₙ h₂) (kron z′ (copies m₁ (power Y n)) (copies m₂ (power Y′ n))) (kron pz A₁.Pₙ A₂.Pₙ)
  R2 = HtRestricts-kron z′ pz A₁.restr A₂.restr
  R3 : HtRestricts 0 (kron pz A₁.Pₙ A₂.Pₙ) (reindex z n (kron pz A₁.Pₙ A₂.Pₙ))
  R3 = SelRestricts→Ht (reindex-sel z n (kron pz A₁.Pₙ A₂.Pₙ))
  restrAll : HtRestricts (hBudget σ σ′ n h₁ h₂) (copies (m₁ ×ₙ m₂) (power (kron z Y Y′) n)) (reindex z n (kron pz A₁.Pₙ A₂.Pₙ))
  restrAll = HtRestricts-trans dMul (HtRestricts-trans dT2 (HtRestricts-trans dT1 R0 R1) R2) R3
