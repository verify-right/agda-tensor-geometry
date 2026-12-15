{-# OPTIONS --safe --without-K #-}
-- The subspace lattice of F₂² as kernel-presented subspaces, and its Harder–Narasimhan series.
module Presentation.F2Example where

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Product.Base using (_,_; ∃; _×_)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Ring.FiniteTable using (modular; laws?; ring)

F₂ : CommutativeRing 0ℓ 0ℓ
F₂ = ring (modular 1) (from-yes (laws? (modular 1)))

open CommutativeRing F₂ using (isCommutativeRing) renaming (_*_ to _⊗_; 1# to 𝟙; 0# to 𝟘)

inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙
inverse fz ¬z = ⊥-elim (¬z refl)
inverse (fs fz) _ = fs fz , refl

nontrivial : 𝟙 ≢ 𝟘
nontrivial ()

open import Presentation.Subspace isCommutativeRing inverse nontrivial 2

-- Constraint matrices.
Top : Sub
Top = 0 , λ ()

Bot : Sub
Bot = 2 , λ { fz fz → fs fz ; fz (fs fz) → fz ; (fs fz) fz → fz ; (fs fz) (fs fz) → fs fz }

-- the lines spanned by (1,0), (0,1), (1,1)
LA LB LC : Sub
LA = 1 , λ { fz fz → fz ; fz (fs fz) → fs fz }
LB = 1 , λ { fz fz → fs fz ; fz (fs fz) → fz }
LC = 1 , λ { fz fz → fs fz ; fz (fs fz) → fs fz }

dims : dim Top ≡ 2 × dim Bot ≡ 0 × dim LA ≡ 1
dims = refl , refl , refl

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false; T)

isLeft : ∀ {a b} {X : Set a} {Y : Set b} → X ⊎ Y → Bool
isLeft (inj₁ _) = true
isLeft (inj₂ _) = false

-- Proof by computation: `A ≤? B` evaluates to `inj₁`.
by-check : ∀ A B → T (isLeft (A ≤? B)) → A ≤ B
by-check A B t with A ≤? B
... | inj₁ p = p

Bot≤LA : Bot ≤ LA
Bot≤LA = by-check Bot LA _

LA≤Top : LA ≤ Top
LA≤Top = by-check LA Top _

------------------------------------------------------------------------
-- A Harder–Narasimhan series on the subspaces of F₂².
--
-- Degree D(x) = 3·dim(x∧A) + dim(x∧B) + dim(x∧C), the weighted meet degree of the lines
-- A = ⟨(1,0)⟩, B = ⟨(0,1)⟩, C = ⟨(1,1)⟩ with weights 3,1,1. Then D(0) = 0, D(A) = 3, D(B) = D(C) = 1,
-- D(F₂²) = 5. The series 0 ⊂ A ⊂ F₂² has slopes 3 > 2.

open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_)
open import Data.Integer.Base using (+_; +<+; 1ℤ)
open import Data.Nat.Base using (s≤s; z≤n)
import HN.WeightedDegree as WD
import HN.Covers as Cov
import HN.Series as Ser

μ : List (ℕ × Sub)
μ = (3 , LA) ∷ (1 , LB) ∷ (1 , LC) ∷ []

module W = WD.Core subspaces dimension
open WD.Core subspaces dimension using (Dμ; Dμ-cong; Dμ-super)

D : Sub → _
D = Dμ μ

module C = Cov.Core subspaces dimension strict D (Dμ-cong μ) (Dμ-super μ)
open Ser.Core subspaces dimension strict D (Dμ-cong μ) (Dμ-super μ) using (HNFrom; nilF; stepF; breakpoints; HN)

≤-id : ∀ {A : Sub} → A ≤ A
≤-id _ k = k

series : HN Bot Top
series = stepF {a = Bot} {m = LA} {b = Top} (C.cover-semistable {Bot} {LA} Bot≤LA refl) LA≤Top (+<+ (s≤s z≤n))
           (stepF {a = LA} {m = Top} {b = Top} (C.cover-semistable {LA} {Top} LA≤Top refl) (≤-id {Top}) (+<+ (s≤s (s≤s (s≤s z≤n))))
             (nilF {a = Top} {b = Top} (≤-id {Top} , ≤-id {Top})))

breakpoints-series : breakpoints series ≡ LA ∷ Top ∷ []
breakpoints-series = refl

------------------------------------------------------------------------
-- Joint-grade matrix of the chains 0 ⊂ A ⊂ F₂² and 0 ⊂ B ⊂ F₂² (A = ⟨(1,0)⟩, B = ⟨(0,1)⟩).
-- A ∧ B = 0, so all mass lies in the cells (A/0, F₂²/B) and (F₂²/A, B/0), each of multiplicity 1.

import Lattice.JointGrade as JG
open import Data.Nat.Base using (ℕ; zero; suc)

chainA chainB : ℕ → Sub
chainA zero = Bot
chainA (suc zero) = LA
chainA (suc (suc _)) = Top
chainB zero = Bot
chainB (suc zero) = LB
chainB (suc (suc _)) = Top

module J = JG.Chains subspaces

-- Chain monotonicity, decided by computing `_≤?_`.
A↑ : ∀ i → chainA i ≤ chainA (suc i)
A↑ zero = Bot≤LA
A↑ (suc zero) = LA≤Top
A↑ (suc (suc _)) = ≤-id {Top}

B↑ : ∀ j → chainB j ≤ chainB (suc j)
B↑ zero = by-check Bot LB _
B↑ (suc zero) = by-check LB Top _
B↑ (suc (suc _)) = ≤-id {Top}

m : ℕ → ℕ → ℕ
m = J.m dimension chainA chainB A↑ B↑

m00 : m 0 0 ≡ 0
m00 = refl
m01 : m 0 1 ≡ 1
m01 = refl
m10 : m 1 0 ≡ 1
m10 = refl
m11 : m 1 1 ≡ 0
m11 = refl

-- Total mass 2 = dim F₂²: the rectangular sum reconstructs r 2 2 (Chains.reconstruct).
mass : JG.rect m 2 2 ≡ 2
mass = refl

------------------------------------------------------------------------
-- Objective gap: HN series 0 ⊂ A ⊂ F₂² (grades 3, 2) against the flag 0 ⊂ B ⊂ F₂² with grades 1, −1.
-- pair = 3·(−1) + 2·1 = −1, ID(F) = 1·1 + (−1)·4 = −3, D2 = 4² + 1² = 17,
-- J(F) = 2 + 6 = 8, J(H) = 13 − 26 = −13, and 8 − (−13) = 21 = 17 + 2·(−1 + 3).

import HN.Objective as Obj
open import Data.Integer.Base using (ℤ; -[1+_]; +_) renaming (_≤_ to _≤ᶻ_)
module O = Obj.Core subspaces dimension strict D (Dμ-cong μ) (Dμ-super μ)
open Obj

grades : ℕ → ℤ
grades zero = + 1
grades (suc _) = -[1+ 0 ]

grades↓ : ∀ k → grades (suc k) ≤ᶻ grades k
grades↓ zero = Data.Integer.Base.-≤+
grades↓ (suc k) = Data.Integer.Base.-≤- z≤n

Blo : ∀ j → Bot ≤ chainB j
Blo zero = ≤-id {Bot}
Blo (suc zero) = by-check Bot LB _
Blo (suc (suc _)) = by-check Bot Top _

Bhi : ∀ j → chainB j ≤ Top
Bhi zero = by-check Bot Top _
Bhi (suc zero) = by-check LB Top _
Bhi (suc (suc _)) = ≤-id {Top}

module PB = O.Pairing series chainB B↑
module GB = PB.Graded 2 grades

pair-value : GB.pairH ≡ -[1+ 0 ]
pair-value = refl

ID-value : GB.ID ≡ -[1+ 2 ]
ID-value = refl

D2-value : GB.Flag.D2 (Blo) (Bhi) (≤-id {Bot}) (≤-id {Top}) grades↓ ≡ + 17
D2-value = refl
