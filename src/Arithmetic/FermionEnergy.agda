{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionEnergy where

-- Doubled fermionic energy on occupation-number states, and the finite
-- enumeration of states of bounded energy.
--
-- Source: [`Fermion.weight`, `Fermion.mode_lt_weight` and `Fermion.states`](
--   https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/Fermion.lean).
-- A mode at position p contributes the odd number 2p+1 ("doubled energy",
-- so that the half-integer mode energies p+1/2 of the free fermion become
-- integers 2p+1). `energy` sums this contribution over the occupied modes
-- of a state; `change`/`change-delete` below are the constructive
-- counterparts of `Fermion.mode_lt_weight`'s energy-raising/lowering step,
-- stated for the exact successor state rather than merely bounding it.
--
-- Deviation from the FERMION-HANDOFF.md sketch: the sketch asks for a
-- relation `Creates i x y` reusing `Arithmetic.FermionTransition.Column`.
-- `Column`'s index `grade b (degree x) (degree y)` records only the
-- exterior *degree* of the transition, which is exactly the data that
-- cannot determine the energy change (two states of the same degree can
-- occupy different modes and so carry different energy). This module
-- instead defines `Toggle` directly as the combinatorial "set/clear bit i,
-- fix every other bit" relation on `State n`; it is independent of any
-- commutative ring. `reflects` below then shows that `Toggle` is exactly
-- the state-level content already present in
-- `Arithmetic.FermionTransition.column`'s non-blocked case, for every
-- commutative ring, discharging the handoff's "refine Column" step.

open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.FermionBasis using (State; degree)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties using (_≤?_)
import Data.Fin.Base
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties
  using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-map⁺; ∈-filter⁺; ∈-filter⁻)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; cong; trans; sym)

private variable n : ℕ

------------------------------------------------------------------------
-- Doubled energy

-- weightFrom p x adds 2p+1 for every occupied mode of x, counting mode
-- positions from p upward: the head of x is mode p, its tail starts at
-- mode p+1.
weightFrom : ∀ {n} → ℕ → State n → ℕ
weightFrom p [] = 0
weightFrom p (false ∷ x) = weightFrom (suc p) x
weightFrom p (true ∷ x)  = (2 * p + 1) + weightFrom (suc p) x

-- The doubled energy of a state, counting modes from 0.
energy : State n → ℕ
energy = weightFrom 0

------------------------------------------------------------------------
-- Toggling a single mode

-- Toggle true i x y: y is x with the unoccupied mode i set to occupied,
-- every other mode unchanged. Toggle false i x y is the reverse: y is x
-- with the occupied mode i cleared. This is exactly the state-level data
-- carried by a non-blocked `act b i f x` (see `reflects` below): act
-- either annihilates every f (the `blocked` case of
-- `Arithmetic.FermionTransition.Column`), or returns `a * f y` for a
-- single state y and a sign a, and that y is related to x by Toggle.
data Toggle : Bool → ∀ {n} → Fin n → State n → State n → Set where
  create-here : ∀ {n} (x : State n) → Toggle true zero (false ∷ x) (true ∷ x)
  delete-here : ∀ {n} (x : State n) → Toggle false zero (true ∷ x) (false ∷ x)
  skip        : ∀ {b n} (t : Bool) {i : Fin n} {x y : State n} →
                Toggle b i x y → Toggle b (suc i) (t ∷ x) (t ∷ y)

------------------------------------------------------------------------
-- The energy change of a single toggle

open import Data.Nat.Properties using (+-assoc; +-comm; +-suc; +-identityʳ; +-identityˡ)

-- A mode at position p + toℕ i costs 2 * (p + toℕ i) + 1, whichever end
-- of the vector weightFrom is counting from.
cost : ℕ → ∀ {n} → Fin n → ℕ
cost p i = 2 * (p + toℕ i) + 1

-- cost p (suc i) ≡ cost (suc p) i: shifting the start point of the count
-- by one and advancing the mode by one agree, since p + suc k ≡ suc p + k.
private
  cost-suc : ∀ p {n} (i : Fin n) → cost p (suc i) ≡ cost (suc p) i
  cost-suc p i = cong (λ k → 2 * k + 1) (+-suc p (toℕ i))

  -- At i = zero, cost p zero reduces to 2 * p + 1 up to p + 0 ≡ p.
  cost-here : ∀ {n} p → cost p (Data.Fin.Base.zero {n}) ≡ 2 * p + 1
  cost-here p = cong (λ k → 2 * k + 1) (+-identityʳ p)

  -- (2 * p + 1) + W ≡ W + (2 * p + 1), reused by both base cases.
  swap-here : ∀ p {n} (x : State n) → (2 * p + 1) + weightFrom (suc p) x
                                     ≡ weightFrom (suc p) x + cost p (Data.Fin.Base.zero {n})
  swap-here p {n} x = trans (+-comm (2 * p + 1) (weightFrom (suc p) x))
                         (sym (cong (weightFrom (suc p) x +_) (cost-here {n} p)))

create-from : ∀ {n} (i : Fin n) {x y : State n} → Toggle true i x y →
              ∀ p → weightFrom p y ≡ weightFrom p x + cost p i
create-from zero (create-here x) p = swap-here p x
create-from (suc i) {false ∷ x} {false ∷ y} (skip false tog) p =
  trans (create-from i tog (suc p))
        (cong (weightFrom (suc p) x +_) (sym (cost-suc p i)))
create-from (suc i) {true ∷ x} {true ∷ y} (skip true tog) p =
  trans (cong ((2 * p + 1) +_) (create-from i tog (suc p)))
    (trans (sym (+-assoc (2 * p + 1) (weightFrom (suc p) x) (cost (suc p) i)))
           (cong (((2 * p + 1) + weightFrom (suc p) x) +_) (sym (cost-suc p i))))

delete-from : ∀ {n} (i : Fin n) {x y : State n} → Toggle false i x y →
              ∀ p → weightFrom p x ≡ weightFrom p y + cost p i
delete-from zero (delete-here x) p = swap-here p x
delete-from (suc i) {false ∷ x} {false ∷ y} (skip false tog) p =
  trans (delete-from i tog (suc p))
        (cong (weightFrom (suc p) y +_) (sym (cost-suc p i)))
delete-from (suc i) {true ∷ x} {true ∷ y} (skip true tog) p =
  trans (cong ((2 * p + 1) +_) (delete-from i tog (suc p)))
    (trans (sym (+-assoc (2 * p + 1) (weightFrom (suc p) y) (cost (suc p) i)))
           (cong (((2 * p + 1) + weightFrom (suc p) y) +_) (sym (cost-suc p i))))

-- The energy of a created state is the energy of its predecessor plus the
-- cost 2 * toℕ i + 1 of the created mode i.
change : ∀ {n} (i : Fin n) (x y : State n) → Toggle true i x y →
         energy y ≡ energy x + (2 * toℕ i + 1)
change i x y tog = trans (create-from i tog 0)
  (cong (energy x +_) (cong (λ k → 2 * k + 1) (+-identityˡ (toℕ i))))

-- The reversed law: deleting mode i lowers the energy by 2 * toℕ i + 1.
change-delete : ∀ {n} (i : Fin n) (x y : State n) → Toggle false i x y →
                energy x ≡ energy y + (2 * toℕ i + 1)
change-delete i x y tog = trans (delete-from i tog 0)
  (cong (energy y +_) (cong (λ k → 2 * k + 1) (+-identityˡ (toℕ i))))

------------------------------------------------------------------------
-- Toggle is the state-level content of a non-blocked act

-- Over every commutative ring, `act b i f x` either vanishes for every f,
-- or there is a single output state y (and a sign a) with
-- ∀ f → act b i f x ≈ a * f y: this is `Arithmetic.FermionTransition`'s
-- `Column b (degree x) (λ f → act b i f x)` (`blocked`/`single`), whose
-- `single` case does carry the actual output state y, but whose index
-- `grade b k (degree y)` records only the degree of y, not the mode that
-- changed. `reflects` recovers the missing information directly from
-- `act`'s own defining equations (mirrored from
-- `Arithmetic.FermionOperators.vanish`/`negative`/`column`, each of which
-- also recurses this way): y is always Toggle-related to x, which is
-- exactly the state-level fact `change`/`change-delete` need and
-- `grade`/`degree` alone cannot supply.
module Reflects {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R hiding (zero)
    renaming (_*_ to _·_; sym to ≈-sym; trans to ≈-trans; refl to ≈-refl)
  open import Algebra.Properties.Ring ring using (-0#≈0#; -‿distribˡ-*)
  open import Arithmetic.FermionOperators R using (act)
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
  open import Data.Product.Base using (Σ; _,_)
  import Agda.Primitive

  Reflects : Bool → ∀ {n} → Fin n → State n → Set (c Agda.Primitive.⊔ ℓ)
  Reflects b {n} i x =
    (∀ f → act b i f x ≈ 0#)
      ⊎ Σ (State n) (λ y → Toggle b i x y × Σ Carrier (λ a → ∀ f → act b i f x ≈ a · f y))

  reflects : ∀ b {n} (i : Fin n) (x : State n) → Reflects b i x
  reflects true  zero (false ∷ x) =
    inj₂ (true ∷ x , create-here x , 1# , λ f → ≈-sym (*-identityˡ _))
  reflects false zero (true ∷ x)  =
    inj₂ (false ∷ x , delete-here x , 1# , λ f → ≈-sym (*-identityˡ _))
  reflects true  zero (true ∷ x)  = inj₁ (λ _ → ≈-refl)
  reflects false zero (false ∷ x) = inj₁ (λ _ → ≈-refl)
  reflects b (suc i) (false ∷ x) with reflects b i x
  ... | inj₁ z = inj₁ (λ f → z (λ y → f (false ∷ y)))
  ... | inj₂ (y , tog , a , p) =
    inj₂ (false ∷ y , skip false tog , a , λ f → p (λ t → f (false ∷ t)))
  reflects true (suc i) (true ∷ x) with reflects true i x
  ... | inj₁ z = inj₁ (λ f → ≈-trans (-‿cong (z (λ y → f (true ∷ y)))) -0#≈0#)
  ... | inj₂ (y , tog , a , p) = inj₂ (true ∷ y , skip true tog , - a ,
    λ f → ≈-trans (-‿cong (p (λ t → f (true ∷ t)))) (-‿distribˡ-* _ _))
  reflects false (suc i) (true ∷ x) with reflects false i x
  ... | inj₁ z = inj₁ (λ f → ≈-trans (-‿cong (z (λ y → f (true ∷ y)))) -0#≈0#)
  ... | inj₂ (y , tog , a , p) = inj₂ (true ∷ y , skip true tog , - a ,
    λ f → ≈-trans (-‿cong (p (λ t → f (true ∷ t)))) (-‿distribˡ-* _ _))

------------------------------------------------------------------------
-- Finite enumeration of states of bounded energy

-- Deviation from the FERMION-HANDOFF.md sketch: D(B) there counts finite
-- subsets of all of ℕ with Σ(2i+1) ≤ B, independently of any ambient mode
-- count. Every construction in this library (`State`, `act`, `column`,
-- `Toggle` included) instead fixes an ambient number of modes n and works
-- inside `State n`; `Bounded` does the same, matching FERMION-HANDOFF.md's
-- own later use of this budget ("Labels are nonempty states of weight ≤ H"
-- over a fixed H). `enumerate`/`sound`/`complete` list exactly the states
-- of `State n` of energy at most B.

-- A state of State n with energy at most B.
Bounded : ℕ → State n → Set
Bounded B x = energy x ≤ B

-- Every state of length n, as an explicit list.
allStates : ∀ n → List (State n)
allStates zero = [] ∷ []
allStates (suc n) = map (false ∷_) (allStates n) ++ map (true ∷_) (allStates n)

all-complete : ∀ {n} (x : State n) → x ∈ allStates n
all-complete [] = here refl
all-complete (false ∷ x) = ∈-++⁺ˡ (∈-map⁺ (false ∷_) (all-complete x))
all-complete (true ∷ x)  = ∈-++⁺ʳ _ (∈-map⁺ (true ∷_) (all-complete x))

-- The states of State n of energy at most B, listed explicitly by
-- filtering allStates. complete/sound show this list has exactly the
-- states satisfying Bounded B, so it is a genuine finite enumeration.
enumerate : ∀ {n} (B : ℕ) → List (State n)
enumerate {n} B = filter (λ x → energy x ≤? B) (allStates n)

sound : ∀ {n} (B : ℕ) (x : State n) → x ∈ enumerate B → Bounded B x
sound {n} B x mem = proj₂ (∈-filter⁻ (λ y → energy y ≤? B) {xs = allStates n} mem)

complete : ∀ {n} (B : ℕ) (x : State n) → Bounded B x → x ∈ enumerate B
complete {n} B x le = ∈-filter⁺ (λ y → energy y ≤? B) {xs = allStates n} (all-complete x) le

