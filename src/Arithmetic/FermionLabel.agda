{-# OPTIONS --safe --without-K #-}
-- Occupation-number states of a fixed degree and increasing words.
--
-- `Arithmetic.FermionBasis` and `Arithmetic.FermionEnergy` describe a fermion state on
-- n modes by its occupation numbers, x : State n = Vec Bool n. `Arithmetic.FermionPascal`
-- describes a state of d fermions by its occupied modes in increasing order, an
-- increasing word I : Word n d (`Matrix.Compound.Word`, `Increasing 0`). This module
-- proves that the two descriptions agree, together with their energies and energy
-- bounds.
--
--   * `occupied x e` lists the occupied modes of x in increasing order, given
--     e : degree x ≡ d; `occupation I` is the occupation-number vector of the letters of I.
--   * `occupation-occupied`, `occupied-occupation`, `degree-occupation`,
--     `occupied-increasing`: the two maps are mutually inverse between states of degree d
--     and increasing words of length d (`fixed↔increasing`). With
--     `FermionBasis.decode`/`complete`/`unique` this gives
--     Fin (choose n d) ↔ increasing words of length d (`basis↔increasing`).
--   * `energy-occupied`, `energy-occupation`: `FermionEnergy.energy` of a state is
--     `FermionPascal.energy` (Σₐ (2iₐ + 1)) of its word.
--   * `bounded-label`, `label-bounded`, `bounded↔label`: a state of degree d satisfies
--     `FermionEnergy.Bounded H` exactly when its word is a `FermionPascal.Label H`.
--     Both predicates are kept: `Bounded` ranges over states of every degree, `Label`
--     over increasing words of one length d.
--
-- Increasing words over suc n modes either avoid mode 0 or start with it (`Peel`, `peel`),
-- matching the two blocks of `FermionBasis.decode`; the inverse laws are proved by this
-- elimination rule.
--
-- Source: the Lean development indexes states by `Finset ℕ` and reads off sorted modes with
--   Mathlib's [`Finset.orderEmbOfFin` and `Finset.orderIsoOfFin`](
--   https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Finset/Sort.lean);
--   `occupied`/`fixed↔increasing` are the constructive counterpart for Vec Bool n.
--   `energy-occupied` is the counterpart of `weight_enumeration` in
--   https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/PascalTriangular.lean
module Arithmetic.FermionLabel where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_; map; replicate; _[_]≔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (Σ-≡,≡→≡)
open import Function.Bundles using (_↔_; mk↔ₛ′)
open import Function.Properties.Inverse using (↔-trans)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Arithmetic.FermionBasis using (State; degree; Basis; decode; weight; complete; unique)
open import Arithmetic.FermionEnergy using (energy; weightFrom; cost; Bounded)
import Arithmetic.FermionPascal as Pascal
open import Matrix.Compound +-*-commutativeRing using (Word)
open import Matrix.Determinant.Sign +-*-commutativeRing using (Increasing)
open import Arithmetic.CompoundTriangular +-*-commutativeRing using (total)

private variable n d : ℕ

------------------------------------------------------------------------
-- The two maps

-- The occupied modes of x, in increasing order.
occupied : (x : State n) → degree x ≡ d → Word n d
occupied             (false ∷ x) e = map suc (occupied x e)
occupied {d = zero}  []          _ = []
occupied {d = suc _} []          ()
occupied {d = zero}  (true ∷ x)  ()
occupied {d = suc _} (true ∷ x)  e = zero ∷ map suc (occupied x (NP.suc-injective e))

-- The occupation-number vector of the letters of I.
occupation : Word n d → State n
occupation []      = replicate _ false
occupation (a ∷ I) = occupation I [ a ]≔ true

occupation-vacant : (J : Word n d) → occupation (map suc J) ≡ false ∷ occupation J
occupation-vacant []      = refl
occupation-vacant (a ∷ J) = cong (_[ suc a ]≔ true) (occupation-vacant J)

occupation-here : (J : Word n d) → occupation (zero ∷ map suc J) ≡ true ∷ occupation J
occupation-here J = cong (_[ zero ]≔ true) (occupation-vacant J)

private
  occupied-cong : {x y : State n} → x ≡ y → (e : degree x ≡ d) (e′ : degree y ≡ d) → occupied x e ≡ occupied y e′
  occupied-cong {x = x} refl e e′ = cong (occupied x) (NP.≡-irrelevant e e′)

------------------------------------------------------------------------
-- Increasing words

private
  shift : ∀ {ℓ} (I : Word n d) → Increasing ℓ I → Increasing (suc ℓ) (map suc I)
  shift []      _          = _
  shift (a ∷ I) (le , inc) = s≤s le , shift I inc

  vacant : (I : Word n d) → Increasing 0 I → Increasing 0 (map suc I)
  vacant []      _         = _
  vacant (a ∷ I) (_ , inc) = z≤n , shift I inc

  -- A word with every letter ≥ 1 is a shifted word.
  unshift : ∀ {ℓ} (I : Word (suc n) d) → Increasing (suc ℓ) I →
            Σ (Word n d) (λ J → Increasing ℓ J × map suc J ≡ I)
  unshift []            _          = [] , _ , refl
  unshift (zero ∷ I)    (() , _)
  unshift (suc a ∷ I)   (s≤s le , inc) with unshift I inc
  ... | J , incJ , eq = a ∷ J , (le , incJ) , cong (suc a ∷_) eq

increasing-irrelevant : ∀ {ℓ} (I : Word n d) (p q : Increasing ℓ I) → p ≡ q
increasing-irrelevant []      _        _        = refl
increasing-irrelevant (a ∷ I) (p , p′) (q , q′) = cong₂ _,_ (NP.≤-irrelevant p q) (increasing-irrelevant I p′ q′)

occupied-increasing : (x : State n) (e : degree x ≡ d) → Increasing 0 (occupied x e)
occupied-increasing             (false ∷ x) e = vacant _ (occupied-increasing x e)
occupied-increasing {d = zero}  []          _ = _
occupied-increasing {d = suc _} []          ()
occupied-increasing {d = zero}  (true ∷ x)  ()
occupied-increasing {d = suc _} (true ∷ x)  e = z≤n , shift _ (occupied-increasing x _)

-- Elimination rule: an increasing word over suc n modes avoids mode 0 or starts with it.
data Peel : Word (suc n) d → Set where
  skip : (J : Word n d) → Increasing 0 J → Peel (map suc J)
  take : (J : Word n d) → Increasing 0 J → Peel (zero ∷ map suc J)

peel : (I : Word (suc n) d) → Increasing 0 I → Peel I
peel []          _          = skip [] _
peel (zero ∷ I)  (_ , inc)  with unshift I inc
... | J , incJ , eq = subst (λ K → Peel (zero ∷ K)) eq (take J incJ)
peel (suc a ∷ I) (_ , inc)  with unshift (suc a ∷ I) (s≤s z≤n , inc)
... | J , incJ , eq = subst Peel eq (skip J incJ)

------------------------------------------------------------------------
-- The maps are mutually inverse

occupation-occupied : (x : State n) (e : degree x ≡ d) → occupation (occupied x e) ≡ x
occupation-occupied             (false ∷ x) e =
  trans (occupation-vacant (occupied x e)) (cong (false ∷_) (occupation-occupied x e))
occupation-occupied {d = zero}  []          _ = refl
occupation-occupied {d = suc _} []          ()
occupation-occupied {d = zero}  (true ∷ x)  ()
occupation-occupied {d = suc _} (true ∷ x)  e =
  trans (occupation-here (occupied x _)) (cong (true ∷_) (occupation-occupied x _))

degree-occupation : (I : Word n d) → Increasing 0 I → degree (occupation I) ≡ d
degree-occupation {zero}  []       _ = refl
degree-occupation {zero}  (() ∷ _) _
degree-occupation {suc n} I inc with peel I inc
... | skip J incJ = trans (cong degree (occupation-vacant J)) (degree-occupation J incJ)
... | take J incJ = trans (cong degree (occupation-here J)) (cong suc (degree-occupation J incJ))

occupied-occupation : (I : Word n d) → Increasing 0 I → (e : degree (occupation I) ≡ d) →
                      occupied (occupation I) e ≡ I
occupied-occupation {zero}  []       _ _ = refl
occupied-occupation {zero}  (() ∷ _) _ _
occupied-occupation {suc n} I inc e with peel I inc
... | skip J incJ = trans (occupied-cong (occupation-vacant J) e e′) (cong (map suc) (occupied-occupation J incJ e′))
  where
  e′ : degree (occupation J) ≡ _
  e′ = trans (cong degree (sym (occupation-vacant J))) e
... | take J incJ = trans (occupied-cong (occupation-here J) e e′)
                          (cong (λ K → zero ∷ map suc K) (occupied-occupation J incJ _))
  where
  e′ : degree (true ∷ occupation J) ≡ _
  e′ = trans (cong degree (sym (occupation-here J))) e

-- States of degree d correspond to increasing words of length d.
fixed↔increasing : Σ (State n) (λ x → degree x ≡ d) ↔ Σ (Word n d) (Increasing 0)
fixed↔increasing = mk↔ₛ′
  (λ (x , e) → occupied x e , occupied-increasing x e)
  (λ (I , inc) → occupation I , degree-occupation I inc)
  (λ (I , inc) → Σ-≡,≡→≡ (occupied-occupation I inc _ , increasing-irrelevant I _ _))
  (λ (x , e) → Σ-≡,≡→≡ (occupation-occupied x e , NP.≡-irrelevant _ _))

-- `FermionBasis` enumerates the states of degree d by Fin (choose n d).
basis↔fixed : Basis n d ↔ Σ (State n) (λ x → degree x ≡ d)
basis↔fixed {n} {d} = mk↔ₛ′
  (λ i → decode {n} {d} i , weight {n} {d} i)
  (λ (x , e) → proj₁ (complete x e))
  (λ (x , e) → Σ-≡,≡→≡ (proj₂ (complete x e) , NP.≡-irrelevant _ _))
  (λ i → unique {n} {d} _ i (proj₂ (complete (decode {n} {d} i) (weight {n} {d} i))))

-- There are choose n d increasing words of length d over n letters.
basis↔increasing : Basis n d ↔ Σ (Word n d) (Increasing 0)
basis↔increasing = ↔-trans basis↔fixed fixed↔increasing

------------------------------------------------------------------------
-- Energy

private
  cost-suc : ∀ p (a : Fin n) → cost p (suc a) ≡ cost (suc p) a
  cost-suc p a = cong (λ k → 2 * k + 1) (NP.+-suc p (toℕ a))

  total-shift : ∀ p (I : Word n d) → total (cost p) (map suc I) ≡ total (cost (suc p)) I
  total-shift p []      = refl
  total-shift p (a ∷ I) = cong₂ _+_ (cost-suc p a) (total-shift p I)

-- Modes counted from p: the total cost of the occupied word is weightFrom p.
weightFrom-occupied : ∀ p (x : State n) (e : degree x ≡ d) → total (cost p) (occupied x e) ≡ weightFrom p x
weightFrom-occupied             p (false ∷ x) e =
  trans (total-shift p (occupied x e)) (weightFrom-occupied (suc p) x e)
weightFrom-occupied {d = zero}  p []          _ = refl
weightFrom-occupied {d = suc _} p []          ()
weightFrom-occupied {d = zero}  p (true ∷ x)  ()
weightFrom-occupied {d = suc _} p (true ∷ x)  e =
  cong₂ _+_ (cong (λ k → 2 * k + 1) (NP.+-identityʳ p))
            (trans (total-shift p (occupied x _)) (weightFrom-occupied (suc p) x _))

-- The energy of a state is the energy of its word (cost 0 is definitionally 2i + 1).
energy-occupied : (x : State n) (e : degree x ≡ d) → Pascal.energy (occupied x e) ≡ energy x
energy-occupied = weightFrom-occupied 0

energy-occupation : (I : Word n d) → Increasing 0 I → energy (occupation I) ≡ Pascal.energy I
energy-occupation I inc = trans (sym (energy-occupied (occupation I) (degree-occupation I inc)))
                                (cong Pascal.energy (occupied-occupation I inc _))

------------------------------------------------------------------------
-- Energy bounds

bounded-label : ∀ H (x : State n) (e : degree x ≡ d) → Bounded H x → Pascal.Label H (occupied x e)
bounded-label H x e le = occupied-increasing x e , subst (_≤ H) (sym (energy-occupied x e)) le

label-bounded : ∀ H (I : Word n d) → Pascal.Label H I → Bounded H (occupation I)
label-bounded H I (inc , le) = subst (_≤ H) (sym (energy-occupation I inc)) le

private
  label-irrelevant : ∀ H (I : Word n d) (p q : Pascal.Label H I) → p ≡ q
  label-irrelevant H I (p , p′) (q , q′) = cong₂ _,_ (increasing-irrelevant I p q) (NP.≤-irrelevant p′ q′)

-- States of degree d and energy ≤ H correspond to the labels of `FermionPascal`.
bounded↔label : ∀ H → Σ (State n) (λ x → degree x ≡ d × Bounded H x) ↔ Σ (Word n d) (Pascal.Label H)
bounded↔label H = mk↔ₛ′
  (λ (x , e , b) → occupied x e , bounded-label H x e b)
  (λ (I , lab) → occupation I , degree-occupation I (proj₁ lab) , label-bounded H I lab)
  (λ (I , lab) → Σ-≡,≡→≡ (occupied-occupation I (proj₁ lab) _ , label-irrelevant H I _ _))
  (λ (x , e , b) → Σ-≡,≡→≡ (occupation-occupied x e , cong₂ _,_ (NP.≡-irrelevant _ _) (NP.≤-irrelevant _ _)))
