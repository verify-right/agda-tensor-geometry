{-# OPTIONS --safe --without-K #-}
-- Presentations of specialization profiles as a typed resource observation (`Algebra.ResourceObservation`).
--
-- Objects: polynomial matrices of any shape (propositional equality). Grade: the length Rk of a presentation, in
-- (ℕ, +). A witness of M at grade g is a presentation `Profile (smith M) Rk w` with Rk ≤ g, for the chosen
-- Smith form `smith M`; the presentation w lists the t-orders of M in any order.
--   * `profile-observation`: the observation;
--   * `dsum-closed`: direct sum is `Closed₂` with grade addition (RA + RB);
--   * `kron-closed`: Kronecker product is `Closed₂` with grade multiplication (RA · RB).
-- Both are `dsum-compose` and `kron-compose` of `Algebra.SpecializationProfile.Presented`.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.PresentedObservation {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse 1≢0 using (Profile)
open import Algebra.SpecializationProfile.Presented isField _≟_ inverse 1≢0 using (dsum-compose; kron-compose)
open import Algebra.ResourceObservation using (Observation; Closed₂; ℕ-po)
open import Matrix.DirectSum polyRing using (dsum)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using () renaming (_⊗_ to _⊗ₘ_)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
import Algebra.SmithShape polyRing as S
open S using (Result)
open import Data.Nat.Base as ℕ using (ℕ; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality as P using (setoid; subst)

-- Matrices of any shape.
Shaped : Set
Shaped = Σ ℕ λ m → Σ ℕ λ n → Matrix m n

_⊞_ _⊠_ : Shaped → Shaped → Shaped
(m , n , M) ⊞ (p , q , N) = m ℕ.+ p , n ℕ.+ q , dsum M N
(m , n , M) ⊠ (p , q , N) = m ℕ.* p , n ℕ.* q , M ⊗ₘ N

module _ (smith : ∀ {m n} (M : Matrix m n) → Result M) where

  profile-observation : Observation (setoid Shaped) ℕ-po _
  profile-observation = record
    { W = λ { (m , n , M) g → Σ ℕ λ Rk → Σ (Fin Rk → ℕ) λ w → (Rk ≤ g) × Profile (smith M) Rk w }
    ; W-cong = λ eq → subst (λ x → _) eq
    ; relax = λ le (Rk , w , le′ , Pr) → Rk , w , ℕP.≤-trans le′ le , Pr }

  dsum-closed : Closed₂ profile-observation _⊞_ ℕ._+_
  dsum-closed = record { compose = λ { {_ , _ , M} {_ , _ , N} (RA , wA , leA , PA) (RB , wB , leB , PB) →
    RA ℕ.+ RB , _ , ℕP.+-mono-≤ leA leB , dsum-compose (smith M) (smith N) (smith (dsum M N)) PA PB } }

  kron-closed : Closed₂ profile-observation _⊠_ ℕ._*_
  kron-closed = record { compose = λ { {_ , _ , M} {_ , _ , N} (RA , wA , leA , PA) (RB , wB , leB , PB) →
    RA ℕ.* RB , _ , ℕP.*-mono-≤ leA leB , kron-compose (smith M) (smith N) (smith (M ⊗ₘ N)) PA PB } }
