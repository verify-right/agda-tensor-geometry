{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
module Arithmetic.FermionWick {c ℓ} (R : CommutativeRing c ℓ) (n : ℕ) where

-- Wick expansion of products of normal words of fermion operators.
--
-- The operators `act true i` (creation) and `act false i` (annihilation) of
-- `Arithmetic.FermionOperators` are R-linear endomorphisms of the functions
-- `State n → R`, so they lie in the R-algebra `End` of
-- `Algebra.LinearEndomorphism`. By `mixed` and `same` they satisfy the
-- canonical anticommutation relations
--
--   A x * C y + C y * A x = δ(y, x) • 1,   A x * A y + A y * A x = 0,
--
-- with the kernel κ x y = I y x (the identity matrix). Hence
-- `Algebra.Wick.Algebra.Fields.Contraction.normal-mul-normal` applies,
-- and is re-exported here at α = Fin n:
--
--   `normal-mul-normal`:  normal l * normal r  ≈  Σ_{M : Matching l r ρ} weight M • normal ρ
--
-- for words l, r of modes in Fin n. The creation and annihilation parts of a
-- field are `C = act true`, `A = act false`; the Lean counterpart is
-- `Fermion.normal_mul_normal` with the mode creators and annihilators of
-- `.../Fermion/WickOrder.lean` and `WickFields.lean`
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickOrder.lean).
-- Creators anticommute among themselves (`same true`), so
-- `Algebra.WickSkew.normal-append-swap` also applies:
-- normal (l ++ r) = (-1)^(|l||r|) • normal (r ++ l).
--
-- The identity is proved for this exterior algebra and the delta kernel only.

open CommutativeRing R using (Carrier; _+_; _*_; -_; 0#; 1#; refl; sym; trans; +-comm; +-identityˡ;
                              +-identityʳ; -‿cong; zeroʳ; *-identityˡ; *-comm; ring; +-abelianGroup)
  renaming (_≈_ to _≈ᴷ_)
open import Algebra.Properties.Ring ring using (-‿distribʳ-*)
open import Algebra.Properties.AbelianGroup +-abelianGroup using (⁻¹-∙-comm)
open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionOperators R using (act; mixed; same)
open import Algebra.LinearEndomorphism R (State n)
open import Algebra.Wick using (module Algebra)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (_∷_)
open import Matrix.Base (CommutativeRing.semiring R) using (I)

private variable m : ℕ

------------------------------------------------------------------------
-- act is linear

act-cong : ∀ b (i : Fin m) {f g : State m → Carrier} → (∀ y → f y ≈ᴷ g y) →
           ∀ x → act b i f x ≈ᴷ act b i g x
act-cong true  zero h (false ∷ x) = h _
act-cong true  zero h (true ∷ x)  = refl
act-cong false zero h (true ∷ x)  = h _
act-cong false zero h (false ∷ x) = refl
act-cong b (suc i) h (false ∷ x) = act-cong b i (λ y → h (false ∷ y)) x
act-cong b (suc i) h (true ∷ x)  = -‿cong (act-cong b i (λ y → h (true ∷ y)) x)

act-+ : ∀ b (i : Fin m) (f g : State m → Carrier) x →
        act b i (λ y → f y + g y) x ≈ᴷ act b i f x + act b i g x
act-+ true  zero f g (false ∷ x) = refl
act-+ true  zero f g (true ∷ x)  = sym (+-identityˡ 0#)
act-+ false zero f g (true ∷ x)  = refl
act-+ false zero f g (false ∷ x) = sym (+-identityˡ 0#)
act-+ b (suc i) f g (false ∷ x) = act-+ b i (λ y → f (false ∷ y)) (λ y → g (false ∷ y)) x
act-+ b (suc i) f g (true ∷ x)  =
  trans (-‿cong (act-+ b i (λ y → f (true ∷ y)) (λ y → g (true ∷ y)) x)) (sym (⁻¹-∙-comm _ _))

act-• : ∀ b (i : Fin m) s (f : State m → Carrier) x →
        act b i (λ y → s * f y) x ≈ᴷ s * act b i f x
act-• true  zero s f (false ∷ x) = refl
act-• true  zero s f (true ∷ x)  = sym (zeroʳ s)
act-• false zero s f (true ∷ x)  = refl
act-• false zero s f (false ∷ x) = sym (zeroʳ s)
act-• b (suc i) s f (false ∷ x) = act-• b i s (λ y → f (false ∷ y)) x
act-• b (suc i) s f (true ∷ x)  =
  trans (-‿cong (act-• b i s (λ y → f (true ∷ y)) x)) (-‿distribʳ-* s _)

-- The operator of a mode: creation (true) or annihilation (false).
op : Bool → Fin n → Lin
op b i = record { ap = act b i ; ap-cong = act-cong b i ; ap-+ = act-+ b i ; ap-• = act-• b i }

------------------------------------------------------------------------
-- Canonical anticommutation relations

κ : Fin n → Fin n → Carrier
κ x y = I y x

hac : ∀ x y → (op false x *ᴸ op true y) +ᴸ (op true y *ᴸ op false x) ≈ᴸ (scalar (κ x y) *ᴸ 1ᴸ)
hac x y f z = trans (+-comm _ _) (mixed y x f z)

haa : ∀ x y → (op false x *ᴸ op false y) +ᴸ (op false y *ᴸ op false x) ≈ᴸ 0ᴸ
haa x y f z = same false x y f z

------------------------------------------------------------------------
-- Wick's theorem for the fermion algebra

open Algebra R End centralEmbedding
open Fields {α = Fin n} (op true) (op false)
open Contraction κ hac haa using (normal-mul-normal) public

------------------------------------------------------------------------
-- Block exchange

hcc : ∀ x y → (op true x *ᴸ op true y) +ᴸ (op true y *ᴸ op true x) ≈ᴸ 0ᴸ
hcc x y f z = same true x y f z

-- normal (l ++ r) = (-1)^(|l||r|) • normal (r ++ l)
open import Algebra.WickSkew R End centralEmbedding (op true) (op false) hcc haa
  using (normal-append-swap) public
