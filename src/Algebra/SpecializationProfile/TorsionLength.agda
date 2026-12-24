{-# OPTIONS --safe --without-K #-}
-- δ is the t-primary torsion length of a presented module.
--
-- For A over K[t] and any Smith form `normal r` of an equivalent presentation, δ (normal r) j is the
-- t-adic length of the torsion of coker A once j = rk is the number of nonzero pivots. It depends only
-- on the module: if A and B present the same module (each factors through the other,
-- `Freyd.RelativeImage.Through`), their δ agree at every j below both ranks.
-- Proof: `Algebra.SmithLocalLength.local-length-presentation` at the uniformizer t, rewritten by
-- `Algebra.SpecializationProfile.δ-vsum`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III §7 and Ch. XIII §4.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.TorsionLength {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.PolynomialEuclidean isField _≟_ inverse 1≢0 using (euclidean; measure)
import Algebra.SmithLocalLength polyRing euclidean measure as L
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 using (T; δ; rk; factor-nz; δ-vsum)
import Algebra.SmithShape polyRing as S
open S using (Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Freyd.RelativeImage polyRing using (Through)
open import Data.Nat.Base as ℕ using (ℕ; _≤_)
import Data.Nat.Properties as ℕP
import Relation.Binary.PropositionalEquality as P


private variable m n p : ℕ

-- Equal presentations of a module have equal δ below both ranks.
δ-presentation : {A : Matrix m n} {B : Matrix p n} (r : Result A) (t : Result B) →
  Through A B → Through B A → ∀ j (le : j ≤ rk (S.Result.normal r)) (le′ : j ≤ rk (S.Result.normal t)) →
  δ (S.Result.normal r) j P.≡ δ (S.Result.normal t) j
δ-presentation r t f g j le le′ =
  P.trans (P.sym (δ-vsum (S.Result.normal r) j le))
    (P.trans (L.local-length-presentation T r t f g j _ _) (δ-vsum (S.Result.normal t) j le′))
