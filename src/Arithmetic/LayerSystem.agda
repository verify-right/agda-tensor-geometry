{-# OPTIONS --safe --without-K #-}
-- Convex sequences of complexes and layer systems (LAY-1).
--
-- A sequence K₀,…,K_{t−1} of subsets of 2^[n] is convex if
--     i < j < k  and  U ∈ K_i ∩ K_k  imply  U ∈ K_j .
-- It is a layer system if moreover no U is a facet (maximal face) of two
-- different terms.  Both properties are decidable for finite sequences of
-- decidable predicates.  Sequences are ℕ-indexed functions with a length t;
-- only indices below t are meaningful.
-- Reference: G. Kalai and D. J. Kleitman, A quasi-polynomial bound for the
-- diameter of graphs of polyhedra, Bull. AMS 26 (1992), layer systems.
module Arithmetic.LayerSystem where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties as BP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_→?_; _×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeWeighted using (Pred; _⊆ᶜ_; ⊆ᶜ-refl)

Seq : ℕ → Set
Seq n = ℕ → Pred n

------------------------------------------------------------------------
-- Finite decision procedures

-- ∀ i < t
all<? : ∀ t {P : ℕ → Set} → (∀ i → Dec (P i)) → Dec (∀ i → i < t → P i)
all<? zero    P? = yes (λ i ())
all<? (suc t) {P} P? with P? t | all<? t P?
... | no ¬p | _     = no (λ h → ¬p (h t (s≤s ℕP.≤-refl)))
... | yes _ | no ¬q = no (λ h → ¬q (λ i i<t → h i (ℕP.m<n⇒m<1+n i<t)))
... | yes p | yes q = yes (λ i i<st → go i (ℕP.m<1+n⇒m<n∨m≡n i<st))
  where go : ∀ i → i < t ⊎ i ≡ t → P i
        go i (inj₁ i<t) = q i i<t
        go .t (inj₂ refl) = p

-- ∀ U : Cube n
all-cube? : ∀ {n} {P : Cube n → Set} → (∀ U → Dec (P U)) → Dec (∀ U → P U)
all-cube? {zero}  {P} P? with P? []
... | yes p = yes (λ { [] → p })
... | no ¬p = no (λ h → ¬p (h []))
all-cube? {suc n} {P} P? with all-cube? (λ S → P? (false ∷ S)) | all-cube? (λ S → P? (true ∷ S))
... | no ¬p | _     = no (λ h → ¬p (λ S → h (false ∷ S)))
... | yes _ | no ¬q = no (λ h → ¬q (λ S → h (true ∷ S)))
... | yes p | yes q = yes (λ { (false ∷ S) → p S ; (true ∷ S) → q S })

⊆ᶜ? : ∀ {n} (U V : Cube n) → Dec (U ⊆ᶜ V)
⊆ᶜ? {zero}  []           []           = yes tt
⊆ᶜ? {suc n} (false ∷ U) (_ ∷ V)       = ⊆ᶜ? U V
⊆ᶜ? {suc n} (true ∷ U)  (true ∷ V)    = ⊆ᶜ? U V
⊆ᶜ? {suc n} (true ∷ U)  (false ∷ V)   = no (λ ())

------------------------------------------------------------------------
-- Convex sequences

Convex : ∀ {n} → ℕ → Seq n → Set
Convex t K = ∀ i → i < t → ∀ j → j < t → ∀ k → k < t → i < j → j < k →
  ∀ U → K i U ≡ true → K k U ≡ true → K j U ≡ true

convex? : ∀ {n} t (K : Seq n) → Dec (Convex t K)
convex? t K =
  all<? t (λ i → all<? t (λ j → all<? t (λ k →
    (i ℕP.<? j) →? ((j ℕP.<? k) →? all-cube? (λ U →
      (K i U BP.≟ true) →? ((K k U BP.≟ true) →? (K j U BP.≟ true)))))))

------------------------------------------------------------------------
-- Layer systems

-- U is a facet of K.
Maximal : ∀ {n} → Pred n → Cube n → Set
Maximal K U = K U ≡ true × (∀ V → U ⊆ᶜ V → K V ≡ true → V ⊆ᶜ U)

maximal? : ∀ {n} (K : Pred n) U → Dec (Maximal K U)
maximal? K U = (K U BP.≟ true) ×? all-cube? (λ V → ⊆ᶜ? U V →? ((K V BP.≟ true) →? ⊆ᶜ? V U))

-- Convex, and no set is a facet of two different terms.
LayerSystem : ∀ {n} → ℕ → Seq n → Set
LayerSystem t K = Convex t K ×
  (∀ i → i < t → ∀ j → j < t → ∀ U → Maximal (K i) U → Maximal (K j) U → i ≡ j)

layer? : ∀ {n} t (K : Seq n) → Dec (LayerSystem t K)
layer? {n} t K = convex? t K ×? all<? t (λ i → all<? t (λ j → all-cube? (λ U →
  maximal? (K i) U →? (maximal? (K j) U →? (i ℕP.≟ j)))))
