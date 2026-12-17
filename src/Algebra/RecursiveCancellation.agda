{-# OPTIONS --safe --without-K #-}
-- Recursive cancellation over a discrete field (`reduce`): every linear differential d (d² = 0) on Rⁿ has a special
-- contraction onto (Rᵐ, 0); the inclusion's images of the basis are homology representatives.
--
-- Each step finds an off-diagonal coefficient D(q, p) ≠ 0 (`Pivot`), moves it to (1, 0) (`Algebra.Reindex`),
-- cancels the pair (`Algebra.ElementaryCancellation`) and recurses on dimension n − 2, composing the contractions
-- (`Algebra.SpecialContraction.Compose`). Without such a coefficient, d = 0 (`no-pivot`): off-diagonal entries
-- vanish by assumption and diagonal ones because D(p,p)² = (D²)(p,p) = 0 in a field.
-- Reference: D. Bar-Natan, Fast Khovanov homology computations, J. Knot Theory Ramifications 16 (2007), §§3–5.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
module Algebra.RecursiveCancellation {c ℓ} (R : CommutativeRing c ℓ)
  (_≟0 : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (inverse : ∀ a → ¬ CommutativeRing._≈_ R a (CommutativeRing.0# R) →
             Σ[ b ∈ CommutativeRing.Carrier R ] CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.1# R)) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Level using (_⊔_)
open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fs)
open import Data.Fin.Properties using (_≟_; any?)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; I; delta-right)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction; _∘ₐ_)
open import Algebra.MatrixContraction R using (V; act)
open import Algebra.LinearMap R using (Linear; matrixOf; act-matrixOf; e; LinearContraction)

-- No zero divisors among squares: a² = 0 ⇒ a = 0.
square-zero : ∀ a → a * a ≈ 0# → a ≈ 0#
square-zero a z with a ≟0
... | yes e′ = e′
... | no ne = ⊥-elim (ne (trans (sym (*-identityʳ a)) (trans (*-congˡ (sym (proj₂ (inverse a ne))))
                (trans (sym (*-assoc _ _ _)) (trans (*-congʳ z) (zeroˡ _))))))

private
  I-diag : ∀ {m} (i : Fin m) → I i i ≈ 1#
  I-diag f0 = refl
  I-diag (fs i) = I-diag i
  I-off : ∀ {m} (i j : Fin m) → ¬ i P.≡ j → I i j ≈ 0#
  I-off f0 f0 ne = ⊥-elim (ne P.refl)
  I-off f0 (fs j) ne = refl
  I-off (fs i) f0 ne = refl
  I-off (fs i) (fs j) ne = I-off i j (λ e′ → ne (P.cong fs e′))

-- A pivot: an off-diagonal nonzero coefficient.
Pivot : ∀ {n} → Matrix n n → Set ℓ
Pivot {n} D = Σ[ p ∈ Fin n ] Σ[ q ∈ Fin n ] ((¬ p P.≡ q) × (¬ D q p ≈ 0#))

pivot? : ∀ {n} (D : Matrix n n) → Dec (Pivot D)
pivot? D = any? (λ p → any? (λ q → dec p q))
  where
  dec : ∀ p q → Dec ((¬ p P.≡ q) × (¬ D q p ≈ 0#))
  dec p q with p ≟ q | D q p ≟0
  ... | yes e′ | _ = no (λ (ne , _) → ne e′)
  ... | no ne | yes z = no (λ (_ , nz) → nz z)
  ... | no ne | no nz = yes (ne , nz)

-- Without a pivot, a square-zero linear differential vanishes.
no-pivot : ∀ {n} (d : AddMap (V n) (V n)) → Linear d → (∀ x i → (d ⟨$⟩ (d ⟨$⟩ x)) i ≈ 0#) →
  ¬ Pivot (matrixOf d) → ∀ x i → (d ⟨$⟩ x) i ≈ 0#
no-pivot {n} d lin dd np x i = trans (sym (act-matrixOf d lin x i)) (trans (sum-cong-≋ {n} (λ j → trans (*-congʳ (D0 i j)) (zeroˡ _))) (Matrix.Base.sum-zero semiring n))
  where
  import Matrix.Base
  D = matrixOf d
  off : ∀ i j → ¬ j P.≡ i → D i j ≈ 0#
  off i j ne with D i j ≟0
  ... | yes z = z
  ... | no nz = ⊥-elim (np (j , i , ne , nz))
  -- (D²)(p,p) = D(p,p)², the other terms vanishing.
  diag : ∀ p → D p p * D p p ≈ 0#
  diag p = trans (sym (sum′))
    (trans (act-matrixOf d lin (d ⟨$⟩ e p) p) (dd (e p) p))
    where
    term : ∀ l → D p l * (d ⟨$⟩ e p) l ≈ (D p p * D p p) * I l p
    term l with l ≟ p
    ... | yes P.refl = trans (*-congˡ refl) (sym (trans (*-congˡ (I-diag l)) (*-identityʳ _)))
    ... | no ne = trans (*-congʳ (off p l ne)) (trans (zeroˡ _) (sym (trans (*-congˡ (I-off l p ne)) (zeroʳ _))))
    sum′ : sum {n} (λ l → D p l * (d ⟨$⟩ e p) l) ≈ D p p * D p p
    sum′ = trans (sum-cong-≋ {n} term) (delta-right p (λ _ → D p p * D p p))
  D0 : ∀ i j → D i j ≈ 0#
  D0 i j with j ≟ i
  ... | yes P.refl = square-zero (D i i) (diag i)
  ... | no ne = off i j ne

-- The result: a special contraction onto a complex with zero differential.
record Reduced (n : ℕ) (d : AddMap (V n) (V n)) : Set (c ⊔ ℓ) where
  field
    m : ℕ
    dN : AddMap (V m) (V m)
    contraction : SpecialContraction (V n) (V m) d dN
    vanish : ∀ y i → (dN ⟨$⟩ y) i ≈ 0#
    linear : LinearContraction contraction

private
  import Algebra.SpecialContraction as SC
  import Algebra.Reindex as RI
  import Algebra.ElementaryCancellation as EC
  open import Algebra.LinearMap R using (∘-linear; id-linear; zero-linear; +-linear)

-- A complex with zero differential is already reduced.
done : ∀ {n} (d : AddMap (V n) (V n)) → (∀ x i → (d ⟨$⟩ x) i ≈ 0#) → Reduced n d
done {n} d z = record { m = n ; dN = d ; contraction = SC.refl {M = V n} d ; vanish = z
                      ; linear = record { ι-lin = id-linear ; π-lin = id-linear ; h-lin = zero-linear } }

reduce : ∀ n (d : AddMap (V n) (V n)) → Linear d → (∀ x i → (d ⟨$⟩ (d ⟨$⟩ x)) i ≈ 0#) → Reduced n d
reduce zero d lin dd = done d (λ x ())
reduce (suc zero) d lin dd = done d (no-pivot d lin dd (λ { (f0 , f0 , ne , _) → ne P.refl }))
reduce (suc (suc k)) d lin dd with pivot? (matrixOf d)
... | no np = done d (no-pivot d lin dd np)
... | yes (p , q , ne , nz) = record
  { m = Reduced.m rec
  ; dN = Reduced.dN rec
  ; contraction = SC.Compose.composite (SC.Compose.composite c₁ c₂) (Reduced.contraction rec)
  ; vanish = Reduced.vanish rec
  ; linear = record
    { ι-lin = ∘-linear {g = SpecialContraction.ι (SC.Compose.composite c₁ c₂)} {f = SpecialContraction.ι (Reduced.contraction rec)} (LinearContraction.ι-lin li) (LinearContraction.ι-lin (Reduced.linear rec))
    ; π-lin = ∘-linear {g = SpecialContraction.π (Reduced.contraction rec)} {f = SpecialContraction.π (SC.Compose.composite c₁ c₂)} (LinearContraction.π-lin (Reduced.linear rec)) (LinearContraction.π-lin li)
    ; h-lin = +-linear (SpecialContraction.h (SC.Compose.composite c₁ c₂)) (SpecialContraction.ι (SC.Compose.composite c₁ c₂) ∘ₐ (SpecialContraction.h (Reduced.contraction rec) ∘ₐ SpecialContraction.π (SC.Compose.composite c₁ c₂)))
        (LinearContraction.h-lin li)
        (∘-linear {g = SpecialContraction.ι (SC.Compose.composite c₁ c₂)} {f = SpecialContraction.h (Reduced.contraction rec) ∘ₐ SpecialContraction.π (SC.Compose.composite c₁ c₂)} (LinearContraction.ι-lin li)
          (∘-linear {g = SpecialContraction.h (Reduced.contraction rec)} {f = SpecialContraction.π (SC.Compose.composite c₁ c₂)} (LinearContraction.h-lin (Reduced.linear rec)) (LinearContraction.π-lin li))) } }
  where
  module Pv = RI.Pivot R k p q ne
  c₁ = SC.Iso.contraction d Pv.φ Pv.ψ Pv.ψφ Pv.φψ
  d′ : AddMap (V (suc (suc k))) (V (suc (suc k)))
  d′ = SC.Iso.dN d Pv.φ Pv.ψ Pv.ψφ Pv.φψ
  d′-lin : Linear d′
  d′-lin = ∘-linear {g = Pv.ψ} {f = d ∘ₐ Pv.φ} (λ _ _ _ → refl) (∘-linear {g = d} {f = Pv.φ} lin (λ _ _ _ → refl))
  dd′ : ∀ x i → (d′ ⟨$⟩ (d′ ⟨$⟩ x)) i ≈ 0#
  dd′ x i = trans (AddMap.cong Pv.ψ (AddMap.cong d (Pv.φψ (d ⟨$⟩ (Pv.φ ⟨$⟩ x)))) i) (dd (Pv.φ ⟨$⟩ x) _)
  inv = inverse (matrixOf d q p) nz
  u⁻ = proj₁ inv
  eₓ≈ : ∀ i → EC.eₓ R k i ≈ e f0 i
  eₓ≈ f0 = refl
  eₓ≈ (fs i) = refl
  unit : (d′ ⟨$⟩ EC.eₓ R k) (fs f0) * u⁻ ≈ 1#
  unit = trans (*-congʳ (trans (AddMap.cong d′ eₓ≈ (fs f0)) (Pv.pivot d))) (proj₂ inv)
  c₂ = EC.contraction R k d′ d′-lin dd′ u⁻ unit
  dN₂ = EC.Splitting.dN R k d′ d′-lin dd′ u⁻ unit
  li : LinearContraction (SC.Compose.composite c₁ c₂)
  li = record
    { ι-lin = ∘-linear {g = SpecialContraction.ι c₁} {f = SpecialContraction.ι c₂} (λ _ _ _ → refl) (EC.ι-linear R k d′ d′-lin dd′ u⁻ unit)
    ; π-lin = ∘-linear {g = SpecialContraction.π c₂} {f = SpecialContraction.π c₁} (EC.π-linear R k d′ d′-lin dd′ u⁻ unit) (λ _ _ _ → refl)
    ; h-lin = +-linear (SpecialContraction.h c₁) (SpecialContraction.ι c₁ ∘ₐ (SpecialContraction.h c₂ ∘ₐ SpecialContraction.π c₁))
        zero-linear
        (∘-linear {g = SpecialContraction.ι c₁} {f = SpecialContraction.h c₂ ∘ₐ SpecialContraction.π c₁} (λ _ _ _ → refl)
          (∘-linear {g = SpecialContraction.h c₂} {f = SpecialContraction.π c₁} (EC.h-linear R k d′ d′-lin dd′ u⁻ unit) (λ _ _ _ → refl))) }
  rec : Reduced k dN₂
  rec = reduce k dN₂ (EC.dN-linear R k d′ d′-lin dd′ u⁻ unit) (SpecialContraction.dN²-zero c₂ dd′)

------------------------------------------------------------------------
-- Graded recursive cancellation.
--
-- If d raises a grading δ by one, every nonzero coefficient D(q, p) has δ q = δ p + 1, so a pivot is searched only
-- among such pairs (`GPivot`); diagonal coefficients vanish by degree, without the square argument. Each step and
-- each reindexing is graded (`Algebra.Graded`), so `reduce-graded` returns a graded contraction: ι and π preserve
-- degree, h lowers it by one, and the reduced basis carries the grading δN (reduced graded dimensions).

open import Data.Integer.Base using (ℤ; pred) renaming (suc to sucℤ)
import Data.Integer.Properties as ℤP
open import Algebra.Graded R using (Deg; Supp; Homog; GradedContraction; refl-graded; iso-graded; compose-graded)

record GradedReduced (n : ℕ) (d : AddMap (V n) (V n)) (δ : Deg n) : Set (c ⊔ ℓ) where
  field
    reduced : Reduced n d
  open Reduced reduced public
  field
    δN : Deg m
    graded : GradedContraction contraction δ δN

GPivot : ∀ {n} → Deg n → Matrix n n → Set ℓ
GPivot {n} δ D = Σ[ p ∈ Fin n ] Σ[ q ∈ Fin n ] ((δ q P.≡ sucℤ (δ p)) × (¬ D q p ≈ 0#))

gpivot? : ∀ {n} (δ : Deg n) (D : Matrix n n) → Dec (GPivot δ D)
gpivot? δ D = any? (λ p → any? (λ q → dec p q))
  where
  dec : ∀ p q → Dec ((δ q P.≡ sucℤ (δ p)) × (¬ D q p ≈ 0#))
  dec p q with δ q ℤP.≟ sucℤ (δ p) | D q p ≟0
  ... | no ne | _ = no (λ (e′ , _) → ne e′)
  ... | yes e′ | yes z = no (λ (_ , nz) → nz z)
  ... | yes e′ | no nz = yes (e′ , nz)

private
  e-supp : ∀ {n} (δ : Deg n) j → Supp δ (δ j) (e j)
  e-supp δ j i ne = I-off i j (λ e′ → ne (P.cong δ e′))

graded-no-pivot : ∀ {n} (δ : Deg n) (d : AddMap (V n) (V n)) → Linear d → Homog δ δ sucℤ d →
  ¬ GPivot δ (matrixOf d) → ∀ x i → (d ⟨$⟩ x) i ≈ 0#
graded-no-pivot {n} δ d lin hd np x i = trans (sym (act-matrixOf d lin x i)) (trans (sum-cong-≋ {n} (λ j → trans (*-congʳ (D0 i j)) (zeroˡ _))) (Matrix.Base.sum-zero semiring n))
  where
  import Matrix.Base
  D0 : ∀ i j → matrixOf d i j ≈ 0#
  D0 i j with δ i ℤP.≟ sucℤ (δ j)
  ... | no ne = hd (δ j) (e j) (e-supp δ j) i ne
  ... | yes e′ with matrixOf d i j ≟0
  ...   | yes z = z
  ...   | no nz = ⊥-elim (np (j , i , e′ , nz))

