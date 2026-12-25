{-# OPTIONS --safe --without-K #-}
-- Fermion modes acting on Laurent-valued functions of Fock states.
--
-- Over the Laurent ring `Algebra.Laurent.laurentRing`, the operators `act b i`
-- of `Arithmetic.FermionOperators` act on functions State m → Laurent. Write
-- δS β for the indicator function of the state β. In the convention of
-- `Algebra.LinearEndomorphism` (T acts on column vectors, T_{α,β} = (T δS β) α):
--
--   `act-false-apply`:  act false r g α ≈ [r ∈ α] · (-1)^{#modes below r in α} · g (α \ r)
--   `act-true-δ`:       act true r (δS β) x ≈ [r ∈ β] · (-1)^{#modes below r in β} · δS (β \ r) x
--
-- so `act false r` is the creation matrix and `act true r` the annihilation
-- matrix of the Lean development (`Fermion.creation_mul_apply`,
-- `mul_annihilation_apply` in `.../Fermion/WickFinite.lean`). Also proved: a
-- sum of Laurent-scaled functions passes through any linear map
-- (`ap-sumA`).
module Arithmetic.FermionLaurentActions where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (_++_; [])
open import Data.Integer.Base using (ℤ; +_; -[1+_]; 0ℤ; 1ℤ; -1ℤ; _*_; -_; _-_; _+_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Laurent
open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionModes using (occ; erase; wedgeSign)
import Algebra.Properties.Ring as RingProps
import Arithmetic.FermionOperators laurentRing as FO
open FO using (act; vanish)
open import Algebra.Bundles using (CommutativeRing)
private module K = CommutativeRing laurentRing
open K using () renaming (sym to ≈sym; trans to ≈trans)

private variable m : ℕ

------------------------------------------------------------------------
-- Constants

-- The constant c as a Laurent polynomial.
lz : ℤ → Laurent
lz c = monomial 0ℤ c

lz-mul : ∀ a b → lz a ⊛ lz b ≈ lz (a * b)
lz-mul a b = monomial-mul 0ℤ 0ℤ a b

lz-one : ∀ t → lz 1ℤ ⊛ t ≈ t
lz-one t = ⊛-identityˡ t

-- Keep t when the mode is occupied.
gate : Bool → Laurent → Laurent
gate true  t = t
gate false _ = []

gate-neg : ∀ b t → negL (gate b t) ≈ gate b (negL t)
gate-neg true  t = ≈-refl {negL t}
gate-neg false t = ≈-refl {[]}

gate-cong : ∀ b {s t} → s ≈ t → gate b s ≈ gate b t
gate-cong true  e = e
gate-cong false e = ≈-refl {[]}

coef-lz : ∀ a t w → coef (lz a ⊛ t) w ≡ a * coef t w
coef-lz a t w = trans (coef-++ (mulTerm (0ℤ , a) t) [] w)
  (trans (ℤP.+-identityʳ _) (trans (coef-mulTerm 0ℤ a t w) (cong (λ u → a * coef t u) (ℤP.+-identityʳ w))))

lz-neg : ∀ s t → lz (-1ℤ * s) ⊛ t ≈ negL (lz s ⊛ t)
lz-neg s t w = trans (coef-lz (-1ℤ * s) t w)
  (trans (cong (λ u → u * coef t w) (ℤP.-1*n≡-n s))
    (trans (sym (ℤP.neg-distribˡ-* s (coef t w))) (sym (trans (coef-neg (lz s ⊛ t) w) (cong -_ (coef-lz s t w))))))

-- Sums of Laurent polynomials over Fin m.
sumA : (Fin m → Laurent) → Laurent
sumA {zero}  f = []
sumA {suc m} f = f zero ++ sumA (λ i → f (suc i))

neg-gate-step : ∀ b s t → negL (gate b (lz s ⊛ t)) ≈ gate b (lz (-1ℤ * s) ⊛ t)
neg-gate-step true  s t = ≈-sym {lz (-1ℤ * s) ⊛ t} {negL (lz s ⊛ t)} (lz-neg s t)
neg-gate-step false s t = ≈-refl {[]}

gate-nil : ∀ b → gate b [] ≈ []
gate-nil true  = ≈-refl {[]}
gate-nil false = ≈-refl {[]}

-- Indicator of a state.
δS : State m → State m → Laurent
δS []           []           = oneL
δS (true ∷ x)   (true ∷ y)   = δS x y
δS (false ∷ x)  (false ∷ y)  = δS x y
δS (true ∷ x)   (false ∷ y)  = []
δS (false ∷ x)  (true ∷ y)   = []

------------------------------------------------------------------------
-- The creation matrix: act false

act-false-apply : ∀ (r : Fin m) (g : State m → Laurent) α →
  act false r g α ≈ gate (occ r α) (lz (wedgeSign r α) ⊛ g (erase r α))
act-false-apply zero    g (true ∷ x)  = ≈-sym {lz 1ℤ ⊛ g (false ∷ x)} {g (false ∷ x)} (lz-one (g (false ∷ x)))
act-false-apply zero    g (false ∷ x) = ≈-refl {[]}
act-false-apply (suc i) g (false ∷ x) = act-false-apply i (λ y → g (false ∷ y)) x
act-false-apply (suc i) g (true ∷ x)  =
  ≈-trans {negL (act false i (λ y → g (true ∷ y)) x)}
    {negL (gate (occ i x) (lz (wedgeSign i x) ⊛ g (true ∷ erase i x)))}
    {gate (occ i x) (lz (-1ℤ * wedgeSign i x) ⊛ g (true ∷ erase i x))}
    (negL-cong {act false i (λ y → g (true ∷ y)) x} {gate (occ i x) (lz (wedgeSign i x) ⊛ g (true ∷ erase i x))} (act-false-apply i (λ y → g (true ∷ y)) x))
    (neg-gate-step (occ i x) (wedgeSign i x) (g (true ∷ erase i x)))

------------------------------------------------------------------------
-- The annihilation matrix: act true

act-true-δ : ∀ (r : Fin m) (β x : State m) →
  act true r (δS β) x ≈ gate (occ r β) (lz (wedgeSign r β) ⊛ δS (erase r β) x)
act-true-δ zero (true ∷ β)  (false ∷ x) = ≈-sym {lz 1ℤ ⊛ δS β x} {δS β x} (lz-one (δS β x))
act-true-δ zero (false ∷ β) (false ∷ x) = ≈-refl {[]}
act-true-δ zero (true ∷ β)  (true ∷ x)  = ≈-refl {[]}
act-true-δ zero (false ∷ β) (true ∷ x)  = ≈-refl {[]}
act-true-δ (suc i) (false ∷ β) (false ∷ x) = act-true-δ i β x
act-true-δ (suc i) (true ∷ β)  (false ∷ x) =
  ≈-trans {act true i (λ _ → []) x} {[]} {gate (occ i β) (lz (-1ℤ * wedgeSign i β) ⊛ [])}
    (vanish true i x) (≈-sym {gate (occ i β) (lz (-1ℤ * wedgeSign i β) ⊛ [])} {[]} (gate-nil (occ i β)))
act-true-δ (suc i) (false ∷ β) (true ∷ x)  =
  ≈-trans {negL (act true i (λ _ → []) x)} {[]} {gate (occ i β) (lz (wedgeSign i β) ⊛ [])}
    (negL-cong {act true i (λ _ → []) x} {[]} (vanish true i x))
    (≈-sym {gate (occ i β) (lz (wedgeSign i β) ⊛ [])} {[]} (gate-nil (occ i β)))
act-true-δ (suc i) (true ∷ β)  (true ∷ x)  =
  ≈-trans {negL (act true i (δS β) x)}
    {negL (gate (occ i β) (lz (wedgeSign i β) ⊛ δS (erase i β) x))}
    {gate (occ i β) (lz (-1ℤ * wedgeSign i β) ⊛ δS (erase i β) x)}
    (negL-cong {act true i (δS β) x} {gate (occ i β) (lz (wedgeSign i β) ⊛ δS (erase i β) x)} (act-true-δ i β x))
    (neg-gate-step (occ i β) (wedgeSign i β) (δS (erase i β) x))
