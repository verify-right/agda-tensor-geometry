{-# OPTIONS --safe --without-K #-}
-- A row (p,q) asserts q(X) ≲ p(X). The returned point tests these
-- premises and U(t) ≤ V(t) + 1/N simultaneously. The other branch
-- returns the actual multiplier, before any asymptotic comparison.
module Algebra.PolyCertComparison where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.AsymptoticComparison using (AsymptoticLe)
open import Algebra.AsymptoticCatalytic using (catalytic-asymptotic)
open import Algebra.StrassenPreorder using (natCast; IsStrassenPreorder)
open import Algebra.PolyCertSyntax using (Poly; ev)
open import Algebra.PolyCertInterval using (compile)
open import Algebra.PolyCertCompile using (val; val-compile)
open import Algebra.PolyCertCorner using (Row)
open import Algebra.PolyCertSearch using (Point)
open import Algebra.PolyCertAlternative using (alternative; Holds)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.List.Base using (List; map; _∷_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; lookup; allFin)
open import Data.Vec.Properties using (map-lookup-allFin)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (cong)

Rule : ℕ → Set
Rule n = Poly n × Poly n

row : ∀ {n} → Rule n → Row (Fin n)
row {n} (p , q) = compile p (allFin n) , compile q (allFin n)

Test : ∀ {n} → ℕ → ℕ → List (Rule n) → Poly n → Poly n → Set
Test N M rs U V = Point N M (row (V , U) ∷ map row rs)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ)
    {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′} (S : IsStrassenPreorder R _≲_)
    (least : ∀ a → CommutativeSemiring.0# R ≲ a)
    {n : ℕ} (X : Vec (CommutativeSemiring.Carrier R) n) where
  open CommutativeSemiring R
  open IsStrassenPreorder S

  Valid : Rule n → Set ℓ′
  Valid (p , q) = ev R q X ≲ ev R p X

  private
    x = lookup X
    v = λ p → val R x (compile p (allFin n))
    agree : ∀ p → v p ≈ ev R p X
    agree p = trans (val-compile R x p (allFin n)) (reflexive (cong (ev R p) (map-lookup-allFin X)))

    lift : ∀ {r} → Valid r → Holds R S x (row r)
    lift {p , q} h = ≲-trans (≲-reflexive (agree q)) (≲-trans h (≲-reflexive (sym (agree p))))

    back : ∀ U V → (Σ Carrier λ k → (1# ≲ k) × ((v V * k) ≲ (v U * k))) →
      Σ Carrier λ k → (1# ≲ k) × ((ev R V X * k) ≲ (ev R U X * k))
    back U V (k , pos , h) = k , pos ,
      ≲-trans (≲-reflexive (*-congʳ (sym (agree V)))) (≲-trans h (≲-reflexive (*-congʳ (agree U))))

  module _ (N M : ℕ) (np : 1 ≤ N) (mp : 1 ≤ M)
    (lo : ∀ i → 1# ≲ x i) (hi : ∀ i → x i ≲ natCast R M)
    (rs : List (Rule n)) (ok : All Valid rs) (U V : Poly n) (active : 1# ≲ ev R U X) where

    compare : Test N M rs U V ⊎ (Σ Carrier λ k → (1# ≲ k) × ((ev R V X * k) ≲ (ev R U X * k)))
    compare = Sum.map₂ (back U V) (alternative R S x least N M np mp lo hi
      (map row rs) (map⁺ {f = row} (All.map {P = Valid} {Q = λ r → Holds R S x (row r)} (λ {r} → lift {r}) ok)) (compile U (allFin n)) (compile V (allFin n))
      (≲-trans active (≲-reflexive (sym (agree U)))))

    catalyst : (Test N M rs U V → ⊥) →
      Σ Carrier λ k → (1# ≲ k) × ((ev R V X * k) ≲ (ev R U X * k))
    catalyst exclude = Sum.[ (λ t → ⊥-elim (exclude t)) , (λ k → k) ] compare

    -- Bound the computed catalyst only after extracting it. Its size
    -- need not be controlled uniformly across different grid searches.
    asymptotic : (Test N M rs U V → ⊥) →
      AsymptoticLe R isPreorder mul-mono (ev R V X) (ev R U X)
    asymptotic exclude = forget (catalyst exclude)
      where
      forget : (Σ Carrier λ k → (1# ≲ k) × ((ev R V X * k) ≲ (ev R U X * k))) →
        AsymptoticLe R isPreorder mul-mono (ev R V X) (ev R U X)
      forget (k , pos , h) with bounded k
      ... | m , b = catalytic-asymptotic R S {ev R U X} {ev R V X} {k} {m} pos b h
