{-# OPTIONS --safe --without-K #-}
-- Graded recursive cancellation over a discrete field (`reduce-graded`).
--
-- If d raises a grading δ : Fin n → ℤ by one (`Homog δ δ suc d`) and d² = 0, then (Rⁿ, d) has a special contraction
-- onto (Rᵐ, 0) whose inclusion and projection preserve degree and whose homotopy lowers it by one
-- (`GradedReduced`: graded reduced dimensions δN, `GradedContraction`). Each step moves a graded pivot D(q, p) ≠ 0,
-- δ q = δ p + 1, to (1, 0) (`Algebra.Reindex`), cancels it (`Algebra.ElementaryCancellation.Graded`) and recurses on
-- dimension; without graded pivot d = 0 (`graded-no-pivot`). Explicit homology: `SpecialContraction.Homology`.
-- The degree proofs of the two compositions are written as records inline: applying the generic
-- `Algebra.Graded.compose-graded` here exceeds 900 s of checking (SLOWNESS.md).
-- Reference: D. Bar-Natan, Fast Khovanov homology computations, J. Knot Theory Ramifications 16 (2007), §§3–5.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
module Algebra.GradedRecursiveCancellation {c ℓ} (R : CommutativeRing c ℓ)
  (_≟0 : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (inverse : ∀ a → ¬ CommutativeRing._≈_ R a (CommutativeRing.0# R) →
             Σ[ b ∈ CommutativeRing.Carrier R ] CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.1# R)) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fs)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Data.Integer.Base using (ℤ; pred) renaming (suc to sucℤ)
import Data.Integer.Properties as ℤP
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction; _∘ₐ_)
import Algebra.SpecialContraction as SC
import Algebra.Reindex as RI
import Algebra.ElementaryCancellation as EC
open import Algebra.MatrixContraction R using (V)
open import Algebra.LinearMap R using (Linear; matrixOf; e; ∘-linear; LinearContraction; id-linear; zero-linear; +-linear)
open import Algebra.Graded R using (supp-+; homog-∘; Deg; Homog; GradedContraction; refl-graded; iso-graded)
open import Algebra.RecursiveCancellation R _≟0 inverse using (Reduced; done; GradedReduced; gpivot?; graded-no-pivot)


gdone : ∀ {n} (δ : Deg n) (d : AddMap (V n) (V n)) → (∀ x i → (d ⟨$⟩ x) i ≈ 0#) → GradedReduced n d δ
gdone δ d z = record { reduced = done d z ; δN = δ ; graded = refl-graded δ
                     ; linear = record { ι-lin = id-linear ; π-lin = id-linear ; h-lin = zero-linear } }

reduce-graded : ∀ n (δ : Deg n) (d : AddMap (V n) (V n)) → Linear d → Homog δ δ sucℤ d →
  (∀ x i → (d ⟨$⟩ (d ⟨$⟩ x)) i ≈ 0#) → GradedReduced n d δ
reduce-graded zero δ d lin hd dd = gdone δ d (λ x ())
reduce-graded (suc zero) δ d lin hd dd = gdone δ d (graded-no-pivot δ d lin hd (λ { (f0 , f0 , e′ , _) → ℤP.i≢suc[i] e′ }))
reduce-graded (suc (suc k)) δ d lin hd dd with gpivot? δ (matrixOf d)
... | no np = gdone δ d (graded-no-pivot δ d lin hd np)
... | yes (p , q , e′ , nz) = record
  { reduced = record
    { m = GradedReduced.m rec
    ; dN = GradedReduced.dN rec
    ; contraction = SC.Compose.composite (SC.Compose.composite c₁ c₂) (GradedReduced.contraction rec)
    ; vanish = GradedReduced.vanish rec }
  ; δN = GradedReduced.δN rec
  ; graded = record
    { ι-hom = homog-∘ {g = SpecialContraction.ι (SC.Compose.composite c₁ c₂)} {f = SpecialContraction.ι (GradedReduced.contraction rec)} (GradedContraction.ι-hom gi) (GradedContraction.ι-hom (GradedReduced.graded rec))
    ; π-hom = homog-∘ {g = SpecialContraction.π (GradedReduced.contraction rec)} {f = SpecialContraction.π (SC.Compose.composite c₁ c₂)} (GradedContraction.π-hom (GradedReduced.graded rec)) (GradedContraction.π-hom gi)
    ; h-hom = λ a x sx → supp-+ (GradedContraction.h-hom gi a x sx)
        (homog-∘ {g = SpecialContraction.ι (SC.Compose.composite c₁ c₂)} {f = SpecialContraction.h (GradedReduced.contraction rec) ∘ₐ SpecialContraction.π (SC.Compose.composite c₁ c₂)} (GradedContraction.ι-hom gi)
          (homog-∘ {g = SpecialContraction.h (GradedReduced.contraction rec)} {f = SpecialContraction.π (SC.Compose.composite c₁ c₂)} (GradedContraction.h-hom (GradedReduced.graded rec)) (GradedContraction.π-hom gi)) a x sx) }
  ; linear = record
    { ι-lin = ∘-linear {g = SpecialContraction.ι (SC.Compose.composite c₁ c₂)} {f = SpecialContraction.ι (GradedReduced.contraction rec)} (LinearContraction.ι-lin li) (LinearContraction.ι-lin (GradedReduced.linear rec))
    ; π-lin = ∘-linear {g = SpecialContraction.π (GradedReduced.contraction rec)} {f = SpecialContraction.π (SC.Compose.composite c₁ c₂)} (LinearContraction.π-lin (GradedReduced.linear rec)) (LinearContraction.π-lin li)
    ; h-lin = +-linear (SpecialContraction.h (SC.Compose.composite c₁ c₂)) (SpecialContraction.ι (SC.Compose.composite c₁ c₂) ∘ₐ (SpecialContraction.h (GradedReduced.contraction rec) ∘ₐ SpecialContraction.π (SC.Compose.composite c₁ c₂)))
        (LinearContraction.h-lin li)
        (∘-linear {g = SpecialContraction.ι (SC.Compose.composite c₁ c₂)} {f = SpecialContraction.h (GradedReduced.contraction rec) ∘ₐ SpecialContraction.π (SC.Compose.composite c₁ c₂)} (LinearContraction.ι-lin li)
          (∘-linear {g = SpecialContraction.h (GradedReduced.contraction rec)} {f = SpecialContraction.π (SC.Compose.composite c₁ c₂)} (LinearContraction.h-lin (GradedReduced.linear rec)) (LinearContraction.π-lin li))) } }
  where
  ne : ¬ p P.≡ q
  ne p≡q = ℤP.i≢suc[i] (P.trans (P.cong δ p≡q) e′)
  module Pv = RI.Pivot R k p q ne
  d′ : AddMap (V (suc (suc k))) (V (suc (suc k)))
  d′ = SC.Iso.dN d Pv.φ Pv.ψ Pv.ψφ Pv.φψ
  c₁ : SpecialContraction (V (suc (suc k))) (V (suc (suc k))) d d′
  c₁ = SC.Iso.contraction d Pv.φ Pv.ψ Pv.ψφ Pv.φψ
  δ′ : Deg (suc (suc k))
  δ′ i = δ (Pv.t i)
  g₁ : GradedContraction c₁ δ δ′
  g₁ = iso-graded {d = d} {ψφ = Pv.ψφ} {φψ = Pv.φψ} δ δ′ (Pv.φ-hom δ) (Pv.ψ-hom δ)
  d′-lin : Linear d′
  d′-lin = ∘-linear {g = Pv.ψ} {f = d ∘ₐ Pv.φ} (λ _ _ _ → refl) (∘-linear {g = d} {f = Pv.φ} lin (λ _ _ _ → refl))
  d′-hom : Homog δ′ δ′ sucℤ d′
  d′-hom a x sx = Pv.ψ-hom δ _ _ (hd _ _ (Pv.φ-hom δ a x sx))
  dd′ : ∀ x i → (d′ ⟨$⟩ (d′ ⟨$⟩ x)) i ≈ 0#
  dd′ x i = trans (AddMap.cong Pv.ψ (AddMap.cong d (Pv.φψ (d ⟨$⟩ (Pv.φ ⟨$⟩ x)))) i) (dd (Pv.φ ⟨$⟩ x) _)
  inv = inverse (matrixOf d q p) nz
  u⁻ = proj₁ inv
  eₓ≈ : ∀ i → EC.eₓ R k i ≈ e f0 i
  eₓ≈ f0 = refl
  eₓ≈ (fs i) = refl
  unit : (d′ ⟨$⟩ EC.eₓ R k) (fs f0) * u⁻ ≈ 1#
  unit = trans (*-congʳ (trans (AddMap.cong d′ eₓ≈ (fs f0)) (Pv.pivot d))) (proj₂ inv)
  deg-xy : δ′ (fs f0) P.≡ sucℤ (δ′ f0)
  deg-xy = P.trans (P.cong δ Pv.t1) (P.trans e′ (P.cong (λ w → sucℤ (δ w)) (P.sym Pv.t0)))
  module G = EC.Graded R k d′ d′-lin dd′ u⁻ unit δ′ d′-hom deg-xy
  dN₂ : AddMap (V k) (V k)
  dN₂ = EC.Splitting.dN R k d′ d′-lin dd′ u⁻ unit
  c₂ : SpecialContraction (V (suc (suc k))) (V k) d′ dN₂
  c₂ = EC.contraction R k d′ d′-lin dd′ u⁻ unit
  g₂ : GradedContraction c₂ δ′ G.δk
  g₂ = record { ι-hom = G.ι-hom ; π-hom = G.π-hom ; h-hom = G.h-hom }
  gi : GradedContraction (SC.Compose.composite c₁ c₂) δ G.δk
  gi = record
    { ι-hom = homog-∘ {g = SpecialContraction.ι c₁} {f = SpecialContraction.ι c₂} (GradedContraction.ι-hom g₁) (GradedContraction.ι-hom g₂)
    ; π-hom = homog-∘ {g = SpecialContraction.π c₂} {f = SpecialContraction.π c₁} (GradedContraction.π-hom g₂) (GradedContraction.π-hom g₁)
    ; h-hom = λ a x sx → supp-+ (GradedContraction.h-hom g₁ a x sx) (homog-∘ {g = SpecialContraction.ι c₁} {f = SpecialContraction.h c₂ ∘ₐ SpecialContraction.π c₁} (GradedContraction.ι-hom g₁) (homog-∘ {g = SpecialContraction.h c₂} {f = SpecialContraction.π c₁} (GradedContraction.h-hom g₂) (GradedContraction.π-hom g₁)) a x sx) }
  li : LinearContraction (SC.Compose.composite c₁ c₂)
  li = record
    { ι-lin = ∘-linear {g = SpecialContraction.ι c₁} {f = SpecialContraction.ι c₂} (λ _ _ _ → refl) (EC.ι-linear R k d′ d′-lin dd′ u⁻ unit)
    ; π-lin = ∘-linear {g = SpecialContraction.π c₂} {f = SpecialContraction.π c₁} (EC.π-linear R k d′ d′-lin dd′ u⁻ unit) (λ _ _ _ → refl)
    ; h-lin = +-linear (SpecialContraction.h c₁) (SpecialContraction.ι c₁ ∘ₐ (SpecialContraction.h c₂ ∘ₐ SpecialContraction.π c₁))
        zero-linear
        (∘-linear {g = SpecialContraction.ι c₁} {f = SpecialContraction.h c₂ ∘ₐ SpecialContraction.π c₁} (λ _ _ _ → refl)
          (∘-linear {g = SpecialContraction.h c₂} {f = SpecialContraction.π c₁} (EC.h-linear R k d′ d′-lin dd′ u⁻ unit) (λ _ _ _ → refl))) }
  rec : GradedReduced k dN₂ G.δk
  rec = reduce-graded k G.δk dN₂ (EC.dN-linear R k d′ d′-lin dd′ u⁻ unit) G.dN-hom (SpecialContraction.dN²-zero c₂ dd′)
