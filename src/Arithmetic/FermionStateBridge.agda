{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)

-- From the state-form Pascal inverse to a left inverse matrix on states.
--
-- `FermionEnergyInverse.left-inverse-states` is an identity between sums over
-- the nonempty states of energy ≤ H. Enumerate these states as
-- es : Fin size → State n, degree by degree 1, …, n, each degree through the
-- label enumeration of `Arithmetic.LabelEnumeration`. Then
--   stateSum f ≡ Σ_i f (es i),
-- `es` is injective, and with
--   C i j = fromℤ (pairing-states H (es i) (es j)),
--   B i j = fromℤ (pairing⁻¹-states H (es i) (es j))
-- the identity becomes B · C ≋ I. A crossing paired by C is then turned into
-- `Works` by the row map B (`Arithmetic.CrossingInverse.invert`).
-- The hypothesis `Paired C f g` is the state-level crossing identity.
module Arithmetic.FermionStateBridge {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (H : ℕ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_; _++_; map; lookup; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Data.List.Relation.Unary.Any using (Any; index)
import Data.List.Relation.Unary.Any.Properties as AnyP
open import Data.List.Relation.Unary.All as All using (All)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs as AP using (AllPairs)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (Bounded)
open import Arithmetic.FermionLabel
  using (occupied; occupation; degree-occupation; occupied-occupation; label-bounded)
import Arithmetic.FermionPascal as Pascal
open import Arithmetic.FermionEnergyInverse
  using (stateSum; degreeSum; pairing-states; pairing⁻¹-states; blockwise; left-inverse-states;
         blockwise-δ-same; blockwise-δ-diff)
open import Matrix.Compound ZP.+-*-commutativeRing using (δ; Word)
import Matrix.Base as MB

private
  ℤR : CommutativeRing _ _
  ℤR = ZP.+-*-commutativeRing


import Arithmetic.LabelEnumeration as LE
open LE ℤR using (sumList; sumList-++; sumList-map; sum-lookup)
open import Arithmetic.CompoundTriangular ℤR using (module Downset)
open import Matrix.IdentityBlocks (CommutativeRing.semiring ℤR) using (I-same; I-off)
private module Z = MB (CommutativeRing.semiring ℤR)

module Enum (d : ℕ) = LE.Enumeration ℤR {n} {d} Pascal.energy H

------------------------------------------------------------------------
-- The states of degree d and of degree ≤ m

degreeStates : ℕ → List (State n)
degreeStates d = map occupation (Enum.labels d)

states : ℕ → List (State n)
states zero = []
states (suc m) = states m ++ degreeStates (suc m)

-- Σ≤ over the labels of degree d is the sum over `degreeStates d`.
Σ≤-states : ∀ d (f : State n → ℤ) → Pascal.Σ≤ {n} {d} H (λ M → f (occupation M)) ≡ sumList f (degreeStates d)
Σ≤-states d f = trans (Enum.Σ≤-enumerate d _)
  (trans (sum-lookup (λ M → f (occupation M)) (Enum.labels d)) (sym (sumList-map f occupation (Enum.labels d))))

stateSum-states : ∀ m (f : State n → ℤ) →
  degreeSum m (λ d → Pascal.Σ≤ {n} {d} H (λ M → f (occupation M))) ≡ sumList f (states m)
stateSum-states zero f = refl
stateSum-states (suc m) f = trans
  (cong₂ ℤ._+_ (stateSum-states m f) (Σ≤-states (suc m) f))
  (sym (sumList-++ f (states m) (degreeStates (suc m))))

-- The sum over the nonempty states of energy ≤ H is a sum over `states n`.
stateSum-enumerate : ∀ (f : State n → ℤ) → stateSum H f ≡ sumList f (states n)
stateSum-enumerate = stateSum-states n

------------------------------------------------------------------------
-- Membership: nonempty, bounded, no repetitions

Inv : ℕ → State n → Set
Inv m x = 0 < degree x × degree x ≤ m × Bounded H x

all-labels : ∀ d → All (Pascal.Label H) (Enum.labels d)
all-labels d = All.tabulate (λ {w} mem → subst-label (Enum.e-label d (index mem)) (sym (AnyP.lookup-index mem)))
  where
  subst-label : ∀ {u w} → Pascal.Label H u → u ≡ w → Pascal.Label H w
  subst-label l refl = l

degreeStates-all : ∀ d → All (λ x → degree x ≡ d × Bounded H x) (degreeStates d)
degreeStates-all d = AllP.map⁺ (All.map (λ {M} lab → degree-occupation M (proj₁ lab) , label-bounded H M lab) (all-labels d))

states-all : ∀ m → All (Inv m) (states m)
states-all zero = All.[]
states-all (suc m) = AllP.++⁺ (All.map (λ { (p , q , b) → p , ℕP.≤-trans q (ℕP.n≤1+n m) , b }) (states-all m))
  (All.map (λ { {x} (e , b) → ℕP.≤-trans (ℕP.0<1+n {n = m}) (ℕP.≤-reflexive (sym e)) , ℕP.≤-reflexive e , b })
    (degreeStates-all (suc m)))

-- `occupation` is injective on the increasing words of a fixed degree.
occupied-cong : ∀ {d} {x y : State n} (p : x ≡ y) (ex : degree x ≡ d) (ey : degree y ≡ d) → occupied x ex ≡ occupied y ey
occupied-cong {x = x} refl ex ey = cong (occupied x) (ℕP.≡-irrelevant ex ey)

occupation-injective : ∀ {d} (a b : Word n d) → Pascal.Label H a → Pascal.Label H b → occupation a ≡ occupation b → a ≡ b
occupation-injective a b la lb p = trans (sym (occupied-occupation a (proj₁ la) ea))
  (trans (occupied-cong p ea eb) (occupied-occupation b (proj₁ lb) eb))
  where ea = degree-occupation a (proj₁ la)
        eb = degree-occupation b (proj₁ lb)

unique-map-on : ∀ {A B : Set} (f : A → B) (P : A → Set) → (∀ a b → P a → P b → f a ≡ f b → a ≡ b) →
  ∀ xs → All P xs → Unique xs → Unique (map f xs)
unique-map-on f P inj [] _ _ = AP.[]
unique-map-on f P inj (x ∷ xs) (px All.∷ pxs) (ux AP.∷ u) =
  AllP.map⁺ (All.zipWith (λ { {y} (py , nxy) fe → nxy (inj x y px py fe) }) (pxs , ux)) AP.∷ unique-map-on f P inj xs pxs u

unique-degreeStates : ∀ d → Unique (degreeStates d)
unique-degreeStates d = unique-map-on occupation (Pascal.Label H) occupation-injective (Enum.labels d) (all-labels d)
  (UP.filter⁺ (Downset.Label? {n} {d} Pascal.energy H) (LE.unique-allWords ℤR n d))

unique-states : ∀ m → Unique (states m)
unique-states zero = AP.[]
unique-states (suc m) = UP.++⁺ (unique-states m) (unique-degreeStates (suc m)) disj
  where
  disj : ∀ {v} → v ∈ states m × v ∈ degreeStates (suc m) → ⊥
  disj {v} (p , q) = ℕP.1+n≰n (subst-≤ (proj₁ (All.lookup (degreeStates-all (suc m)) q))
    (proj₁ (proj₂ (All.lookup (states-all m) p))))
    where subst-≤ : ∀ {a b k} → a ≡ b → a ≤ k → b ≤ k
          subst-≤ refl x = x

-- States of degree ≤ n: all nonempty states of energy ≤ H occur.
size : ℕ
size = length (states n)

es : Fin size → State n
es = lookup (states n)

es-inv : ∀ i → Inv n (es i)
es-inv i = All.lookup (states-all n) (∈-lookup {xs = states n} i)

es-injective : ∀ {i j} → es i ≡ es j → i ≡ j
es-injective = LE.lookup-injective ℤR (unique-states n)

------------------------------------------------------------------------
-- The matrices

open import Arithmetic.CrossingBridge R using (fromℤ-sum; fromℤ-I; reflℤ)
open import Arithmetic.IntegerTransport R using (fromℤ; fromℤ-*)
private module RR = CommutativeRing R
open MB RR.semiring using (Matrix; _·_; _≋_; I; sum; sum-cong-≋)
open import Relation.Binary.Reasoning.Setoid RR.setoid

-- The identity matrix of the states, as a matrix over ℤ.
blockwise-δ-I : ∀ i j → blockwise (λ d → δ {n} {d}) (es i) (es j) ≡ Z.I i j
blockwise-δ-I i j = go (i FP.≟ j)
  where
  go : (q : Dec (i ≡ j)) → blockwise (λ d → δ {n} {d}) (es i) (es j) ≡ Z.I i j
  go (yes refl) = trans (blockwise-δ-same (es i)) (sym (I-same i))
  go (no ne) = trans (blockwise-δ-diff (es i) (es j) (λ e → ne (es-injective e))) (sym (I-off i j ne))

C B : Matrix size size
C i j = fromℤ (pairing-states H (es i) (es j))
B i j = fromℤ (pairing⁻¹-states H (es i) (es j))

-- The state-form Pascal inverse is a left inverse of the pairing matrix.
step : ∀ i j → Z.sum (λ k → pairing⁻¹-states H (es i) (es k) ℤ.* pairing-states H (es k) (es j)) ≡ Z.I i j
step i j = trans (sum-lookup F (states n))
  (trans (sym (stateSum-enumerate F))
    (trans (left-inverse-states H (es i) (es j) (proj₂ (proj₂ (es-inv i))) (proj₂ (proj₂ (es-inv j))) (proj₁ (es-inv j)))
      (blockwise-δ-I i j)))
  where F = λ z → pairing⁻¹-states H (es i) z ℤ.* pairing-states H z (es j)

left : B · C ≋ I
left i j = begin
  sum (λ k → B i k RR.* C k j)
    ≈⟨ sum-cong-≋ {size} (λ k → RR.sym (fromℤ-* (pairing⁻¹-states H (es i) (es k)) (pairing-states H (es k) (es j)))) ⟩
  sum (λ k → fromℤ (pairing⁻¹-states H (es i) (es k) ℤ.* pairing-states H (es k) (es j)))
    ≈⟨ RR.sym (fromℤ-sum size _) ⟩
  fromℤ (Z.sum (λ k → pairing⁻¹-states H (es i) (es k) ℤ.* pairing-states H (es k) (es j)))
    ≈⟨ reflℤ (cong fromℤ (step i j)) ⟩
  fromℤ (Z.I i j)
    ≈⟨ fromℤ-I i j ⟩
  I i j ∎

-- A crossing paired by the state pairing matrix C gives a crossing of the
-- row-mapped cuts with the identity pairing.
open import Arithmetic.Crossing RR.commutativeSemiring using (Cut; Works)
open import Arithmetic.CrossingRowMap RR.commutativeSemiring using (row)
open import Arithmetic.CrossingInverse RR.commutativeSemiring using (Paired; invert)

crossing : ∀ {r s k} (f : Cut size k r) (g : Cut size k s) → Paired C f g → Works (row B f) (row B g)
crossing = invert B C left
