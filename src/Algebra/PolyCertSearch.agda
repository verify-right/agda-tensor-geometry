{-# OPTIONS --safe --without-K #-}
-- Search the b^n cells of [1,M]^n. The result is a common rational
-- assignment within 1/N of every inequality, or a root refutation.
module Algebra.PolyCertSearch where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.StrassenPreorder using (natCast)
open import Algebra.PolyCertCone using (Cone; Ref)
open import Algebra.PolyCertTree using (Cone-mono)
open import Algebra.PolyCertSubdivision using (subdivide; Cells)
open import Algebra.PolyCertCorner using (Row; Fits; budget)
open import Algebra.PolyCertDecide using (diff; decide)
open import Data.Nat.Base using (ℕ; suc; _≤_; _∸_; s≤s; z≤n) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; lookup; allFin)
open import Data.Vec.Properties using (lookup-allFin)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Sum.Base as Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality.Core as P using (subst; _≡_)
open import Level using (_⊔_)

record Point {n : ℕ} (N M : ℕ) (rs : List (Row (Fin n))) : Set where
  constructor point
  field
    b : ℕ
    positive : 1 ≤ b
    grid : b ≡ suc (budget N (M +ₙ (M ∸ 1)) (M ∸ 1) rs)
    T : Vec ℕ n
    lower : ∀ i → b ≤ lookup T i
    upper : ∀ i → lookup T i ≤ b *ₙ M
    fits : All (Fits N b (lookup T)) rs

module _ {c ℓ n} (K : CommutativeRing c ℓ) (x : Fin n → CommutativeRing.Carrier K) where
  open CommutativeRing K
  private
    nat = natCast commutativeSemiring

  search : ∀ {Γ : Carrier → Set (c ⊔ ℓ)} N M → 1 ≤ M →
    (∀ i → Cone K x Γ (x i - 1#)) → (∀ i → Cone K x Γ (nat M - x i)) →
    (rs : List (Row (Fin n))) → All (λ r → Cone K x Γ (diff K x r)) rs →
    Point N M rs ⊎ Ref K x Γ
  search {Γ} N M mp low high rs rows =
    subdivide K x Pt b M bp mp low high (allFin n) finish
    where
    Pt = Point N M rs
    h = M ∸ 1
    -- The supplied corners need only satisfy T ≤ bM. Enlarge the
    -- derivative box by h so even the last upper endpoint is covered.
    size = budget N (M +ₙ h) h rs
    b = suc size
    bp : 1 ≤ b
    bp = s≤s z≤n
    finish : Cells K x Pt Γ (λ i → nat b * x i) b M (allFin n)
    finish {Δ} weaken T l u lo hi =
      Sum.map₁ (point b bp P.refl T l u)
        (decide K x {Δ} N b (M +ₙ h) h bp (lookup T) top
          (λ i → subst (λ j → Cone K x Δ (nat b * x j - nat (lookup T i))) (lookup-allFin i) (lo i))
          (λ i → subst (λ j → Cone K x Δ (nat (lookup T i +ₙ h) - nat b * x j)) (lookup-allFin i) (hi i))
          rs (N.n≤1+n size) (All.map (Cone-mono K x Pt weaken) rows))
      where
      top : ∀ i → lookup T i +ₙ h ≤ b *ₙ (M +ₙ h)
      top i = N.≤-trans (N.+-mono-≤ (u i) (N.m≤n*m h b))
        (N.≤-reflexive (P.sym (N.*-distribˡ-+ b M h)))
