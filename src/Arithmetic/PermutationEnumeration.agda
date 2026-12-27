{-# OPTIONS --safe --without-K #-}

-- A duplicate-free list of all permutations of Fin n.
--
-- allPerms 0 = [id];  allPerms (n+1) = [ insert 0 j p | j ∈ Fin (n+1), p ∈ allPerms n ]
-- where `insert 0 j p` maps 0 to j and otherwise looks like p (`Data.Fin.Permutation.insert`).
-- Permutations are compared pointwise (`Data.Fin.Permutation._≈_`), without function extensionality:
--   * `allPerms-complete`: every permutation of Fin n equals a listed one pointwise;
--   * `allPerms-unique`:   distinct list entries differ at some point.
-- The decomposition π = insert 0 (π 0) (remove 0 π) is `insert-remove` of the standard library;
-- the lists are the coset decomposition S_{n+1} = ⊔_j (0 j)-shifted copies of S_n.
-- Reference: Sagan, The Symmetric Group (2nd ed.), §1.1 (one-line notation, S_n ⊃ S_{n-1}).
module Arithmetic.PermutationEnumeration where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; punchIn)
open import Data.Fin.Properties using (punchIn-injective)
import Data.Fin.Permutation as FP
open FP using (Permutation; insert; remove; _⟨$⟩ʳ_)
open import Data.List.Base using (List; []; _∷_; _++_; map; allFin)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.Any as Any
import Data.List.Relation.Unary.Any.Properties as AnyP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as APP
import Data.List.Relation.Unary.Unique.Propositional as UniqueP
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniquePP
import Data.List.Membership.Propositional.Properties as MemPP
import Data.List.Relation.Unary.Unique.Setoid.Properties as UniqueSP
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (∃; _,_)
open import Level using (0ℓ)

PermSetoid : ℕ → Setoid 0ℓ 0ℓ
PermSetoid n = record
  { Carrier = Permutation n n
  ; _≈_ = FP._≈_
  ; isEquivalence = record { refl = λ _ → refl ; sym = λ e i → sym (e i) ; trans = λ e f i → trans (e i) (f i) }
  }

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- insert 0 j is a congruence and is injective

insert-zero : ∀ (j : Fin (suc n)) (p : Permutation n n) → insert zero j p ⟨$⟩ʳ zero ≡ j
insert-zero j p = refl

insert-cong : ∀ (j : Fin (suc n)) {p q : Permutation n n} → p FP.≈ q → insert zero j p FP.≈ insert zero j q
insert-cong j e zero    = refl
insert-cong j {p} {q} e (suc k) =
  trans (FP.insert-punchIn zero j p k) (trans (cong (punchIn j) (e k)) (sym (FP.insert-punchIn zero j q k)))

insert-inj : ∀ (j : Fin (suc n)) {p q : Permutation n n} → insert zero j p FP.≈ insert zero j q → p FP.≈ q
insert-inj j {p} {q} e k =
  punchIn-injective j (p ⟨$⟩ʳ k) (q ⟨$⟩ʳ k)
    (trans (sym (FP.insert-punchIn zero j p k)) (trans (e (suc k)) (FP.insert-punchIn zero j q k)))

------------------------------------------------------------------------
-- blocks

blocks : List (Permutation n n) → List (Fin (suc n)) → List (Permutation (suc n) (suc n))
blocks P []       = []
blocks P (j ∷ js) = map (insert zero j) P ++ blocks P js

blocks-zero : ∀ (P : List (Permutation n n)) (js : List (Fin (suc n))) →
              All (λ y → Any (y ⟨$⟩ʳ zero ≡_) js) (blocks P js)
blocks-zero P []       = []
blocks-zero P (j ∷ js) = AllP.++⁺ (blk P) (All.map there (blocks-zero P js))
  where
  blk : ∀ Q → All (λ y → Any (y ⟨$⟩ʳ zero ≡_) (j ∷ js)) (map (insert zero j) Q)
  blk []      = []
  blk (q ∷ Q) = here refl ∷ blk Q

-- no member of a later block equals a member of the block of j
later-distinct : ∀ {js : List (Fin (suc n))} (j : Fin (suc n)) → All (j ≢_) js → ∀ {y : Permutation (suc n) (suc n)} →
                 Any (y ⟨$⟩ʳ zero ≡_) js → ∀ {x} → x ⟨$⟩ʳ zero ≡ j → ¬ (x FP.≈ y)
later-distinct j (m ∷ ns) (here ye)   xz e = m (trans (sym xz) (trans (e zero) ye))
later-distinct j (m ∷ ns) {y} (there any) {x} xz e = later-distinct j ns {y} any {x} xz e

blocks-unique : ∀ {P : List (Permutation n n)} → UniqueS.Unique (PermSetoid n) P →
                ∀ {js : List (Fin (suc n))} → UniqueP.Unique js → UniqueS.Unique (PermSetoid (suc n)) (blocks P js)
blocks-unique uP {[]}     uj = []
blocks-unique {P = P} uP {j ∷ js} (jn ∷ ujs) =
  APP.++⁺ (UniqueSP.map⁺ (PermSetoid _) (PermSetoid _) {f = insert zero j} (insert-inj j) uP)
          (blocks-unique uP ujs)
          (sep P)
  where
  sep : ∀ Q → All (λ x → All (λ y → ¬ x FP.≈ y) (blocks P js)) (map (insert zero j) Q)
  sep []      = []
  sep (q ∷ Q) = All.map (λ {y} any → later-distinct j jn {y} any {insert zero j q} refl) (blocks-zero P js) ∷ sep Q

blocks-∈ : ∀ {P : List (Permutation n n)} {js : List (Fin (suc n))} {j} {q} → Any (j ≡_) js → Any (q FP.≈_) P →
           Any (insert zero j q FP.≈_) (blocks P js)
blocks-∈ {j = j} {q} (here refl) a = AnyP.++⁺ˡ (blk a)
  where
  blk : ∀ {Q} → Any (q FP.≈_) Q → Any (insert zero j q FP.≈_) (map (insert zero j) Q)
  blk (here e)  = here (insert-cong j e)
  blk (there a) = there (blk a)
blocks-∈ {P = P} {js = j₀ ∷ js} (there i) a = AnyP.++⁺ʳ (map (insert zero j₀) P) (blocks-∈ i a)

------------------------------------------------------------------------
-- all permutations

allPerms : ∀ n → List (Permutation n n)
allPerms zero    = FP.id ∷ []
allPerms (suc n) = blocks (allPerms n) (allFin (suc n))

allPerms-unique : ∀ n → UniqueS.Unique (PermSetoid n) (allPerms n)
allPerms-unique zero    = [] ∷ []
allPerms-unique (suc n) = blocks-unique (allPerms-unique n) (UniquePP.allFin⁺ (suc n))

allPerms-complete : ∀ n (π : Permutation n n) → Any (π FP.≈_) (allPerms n)
allPerms-complete zero π = here (λ ())
allPerms-complete (suc n) π =
  Any.map (λ {y} e k → trans (sym (FP.insert-remove zero π k)) (e k))
    (blocks-∈ (MemPP.∈-allFin (π ⟨$⟩ʳ zero)) (allPerms-complete n (remove zero π)))
