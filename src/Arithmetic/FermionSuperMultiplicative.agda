{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionSuperMultiplicative where

-- Almost-supermultiplicativity of the fermionic state count
-- (C2 plan, Corollaries 3 and 4; fermionic-state-count-C2-reviewed.md §2).
--
-- `section` (Arithmetic.ResidueInjection) interleaves m states of degree k
-- on n modes into one state of degree m·k on n·m modes, and its energy is
-- exactly m·Σⱼ energy Sⱼ.  Counting the injective image gives
--
--   Corollary 3:  Π_j Q n k Hⱼ ≤ Q (n·m) (m·k) (m·Σⱼ Hⱼ).
--
-- Together with the class pigeonhole D n H ≤ (r+1)·Q n k* H (k* ≤ r) for
-- H < (r+1)²:
--
--   Corollary 4:  D n H ^ m ≤ (r+1)^m · D (n·m) (m·(m·H)).

open import Arithmetic.ClassCount using (cls; class-pigeonhole)
open import Arithmetic.EnergyCounting using (argmax; argmax-≤)
open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (energy; enumerate; complete)
open import Arithmetic.FermionStateCount
open import Arithmetic.ListCardinality using (length-inj; tuples; prodLength; length-tuples; Within; ∈-tuples; UniqueAll; Unique-tuples)
open import Arithmetic.ResidueInjection using (sum; sum-replicate; section; section-injective; degree-section-equal; energy-section-equal)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n)
open import Data.Nat.Properties using (_≟_; _≤?_; ≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; *-monoʳ-≤; *-mono-≤; ^-distribʳ-*; ^-monoˡ-≤; *-assoc)
open import Data.Vec.Base using (Vec; []; _∷_; map; replicate)
open import Data.Vec.Relation.Unary.All as VAll using ()
open import Data.List.Base using (List; []; _∷_; filter; length)
open import Data.List.Relation.Unary.All as LAll using ()
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻; ∈-cartesianProductWith⁻)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (filter⁺)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst; subst₂)

------------------------------------------------------------------------
-- Tuples: membership converse

tuples-∈ : ∀ {A : Set} {m} (ls : Vec (List A) m) {v : Vec A m} → v ∈ tuples ls → Within v ls
tuples-∈ []        {[]} _ = Within.[]
tuples-∈ (l ∷ ls) mem with ∈-cartesianProductWith⁻ _∷_ l (tuples ls) mem
... | _ , _ , x∈ , w∈ , refl = x∈ Within.∷ tuples-∈ ls w∈

------------------------------------------------------------------------
-- Corollary 3

classes : ∀ {m} (n k : ℕ) → Vec ℕ m → Vec (List (State n)) m
classes n k = map (λ H → filter (λ x → degree x ≟ k) (enumerate {n} H))

prodQ : ∀ {m} (n k : ℕ) → Vec ℕ m → ℕ
prodQ n k []       = 1
prodQ n k (H ∷ Hs) = Q n k H * prodQ n k Hs

prodLength-classes : ∀ {m} (n k : ℕ) (Hs : Vec ℕ m) → prodLength (classes n k Hs) ≡ prodQ n k Hs
prodLength-classes n k []       = refl
prodLength-classes n k (H ∷ Hs) = cong (Q n k H *_) (prodLength-classes n k Hs)

Unique-class : ∀ (n k H : ℕ) → Unique (filter (λ x → degree x ≟ k) (enumerate {n} H))
Unique-class n k H = filter⁺ (λ x → degree x ≟ k) {xs = enumerate {n} H} (Unique-enumerate n H)

UniqueAll-classes : ∀ {m} (n k : ℕ) (Hs : Vec ℕ m) → UniqueAll (classes n k Hs)
UniqueAll-classes n k []       = UniqueAll.[]
UniqueAll-classes n k (H ∷ Hs) = Unique-class n k H UniqueAll.∷ UniqueAll-classes n k Hs

private
  -- Components of an element of the product: degree k, total energy ≤ ΣH.
  good : ∀ {m} (n k : ℕ) (Hs : Vec ℕ m) {v : Vec (State n) m} → Within v (classes n k Hs)
    → VAll.All (λ S → degree S ≡ k) v × sum (map energy v) ≤ sum Hs
  good n k []       Within.[] = VAll.[] , z≤n
  good n k (H ∷ Hs) (x∈ Within.∷ w) =
    dx VAll.∷ proj₁ ih , +-mono-≤ ex (proj₂ ih)
    where
    p = ∈-filter⁻ (λ y → degree y ≟ k) {xs = enumerate {n} H} x∈
    dx = proj₂ p
    ex = proj₂ (∈-filter⁻ (λ y → energy y ≤? H) {xs = Arithmetic.FermionEnergy.allStates n} (proj₁ p))
    ih = good n k Hs w

cor3 : ∀ {m} (n k : ℕ) (Hs : Vec ℕ m) → prodQ n k Hs ≤ Q (n * m) (m * k) (m * sum Hs)
cor3 {m} n k Hs =
  subst (_≤ Q (n * m) (m * k) (m * sum Hs)) (trans (length-tuples cs) (prodLength-classes n k Hs))
    (length-inj {f = section {n} {m}} {xs = tuples cs} {ys = filter (λ y → degree y ≟ m * k) (enumerate {n * m} (m * sum Hs))} section-injective (Unique-tuples (UniqueAll-classes n k Hs)) sub)
  where
  cs = classes n k Hs
  sub : ∀ {v} → v ∈ tuples cs → section v ∈ filter (λ y → degree y ≟ m * k) (enumerate {n * m} (m * sum Hs))
  sub {v} mem with good n k Hs (tuples-∈ cs mem)
  ... | dall , eb =
    ∈-filter⁺ (λ y → degree y ≟ m * k)
      (complete {n * m} (m * sum Hs) (section v)
        (≤-trans (≤-reflexive (energy-section-equal dall)) (*-monoʳ-≤ m eb)))
      (degree-section-equal dall)

------------------------------------------------------------------------
-- Corollary 4

prodQ-replicate : ∀ m (n k H : ℕ) → prodQ n k (replicate m H) ≡ Q n k H ^ m
prodQ-replicate zero    n k H = refl
prodQ-replicate (suc m) n k H = cong (Q n k H *_) (prodQ-replicate m n k H)

-- Q^m ≤ Q of the m-section.
cor3-power : ∀ m (n k H : ℕ) → Q n k H ^ m ≤ Q (n * m) (m * k) (m * (m * H))
cor3-power m n k H =
  subst₂ _≤_ (prodQ-replicate m n k H) (cong (λ s → Q (n * m) (m * k) (m * s)) (sum-replicate m H))
    (cor3 n k (replicate m H))

-- D n H ≤ (r+1)·Q n k* H for some k* ≤ r.
pigeonhole : ∀ n r H → H < suc r * suc r
  → ∃[ k ] k ≤ r × D n H ≤ suc r * Q n k H
pigeonhole n r H H< =
  argmax W r , argmax-≤ W r ,
  class-pigeonhole degree r (enumerate {n} H) (LAll.tabulate (degree-support {n} {r} {H} H<))
  where
  W : ℕ → ℕ
  W k = Q n k H

-- Corollary 4: D n H ^ m ≤ (r+1)^m · D (n·m) (m·(m·H)), for H < (r+1)².
cor4 : ∀ m n r H → H < suc r * suc r → D n H ^ m ≤ suc r ^ m * D (n * m) (m * (m * H))
cor4 m n r H H< with pigeonhole n r H H<
... | k , _ , le =
  ≤-trans (^-monoˡ-≤ m le)
    (≤-trans (≤-reflexive (^-distribʳ-* m (suc r) (Q n k H)))
      (*-monoʳ-≤ (suc r ^ m)
        (≤-trans (cor3-power m n k H) (Q≤D (n * m) (m * k) (m * (m * H))))))
