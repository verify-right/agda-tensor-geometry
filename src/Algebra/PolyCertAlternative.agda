{-# OPTIONS --safe --without-K #-}
-- A finite list of witnessed polynomial inequalities yields either a
-- joint rational test point for the opposite query, or a positive
-- catalyst in the original semiring. No order test on the carrier.
module Algebra.PolyCertAlternative where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; IsStrassenPreorder)
import Algebra.GrothendieckRing as GR
open import Algebra.PolyCertRing using (completion)
import Algebra.PolyCertCone as C
import Algebra.PolyCertEval as E
open import Algebra.PolyCertInterval using (Expr)
open import Algebra.PolyCertCorner using (Row)
open import Algebra.PolyCertCompile using (val; ι-val)
open import Algebra.PolyCertDecide using (diff)
open import Algebra.PolyCertSearch using (Point; search)
open import Algebra.PolyCertDischarge using (rep-row)
open import Algebra.PolyCertTranslate using (cast-nat; extract)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base as Sum using (_⊎_)
open import Level using (_⊔_)
open import Relation.Binary.Core using (Rel)

private
  data Label {I : Set} (rs : List (Row I)) : Set where
    low high : I → Label rs
    given : ∀ r → r ∈ rs → Label rs

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ)
         {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′} (S : IsStrassenPreorder R _≲_)
         {n : ℕ} (X : Fin n → CommutativeSemiring.Carrier R) where
  open CommutativeSemiring R using (Carrier; _*_; 1#; 0#)
  private
    K = completion R
    G = GR.G R
    ι = GR.ι R
    x = λ i → ι (X i)
    v = val R X
    _≈_ = GR._≈ᴳ_ R
    _⊖_ : Carrier → Carrier → G
    a ⊖ b = GR._+ᴳ_ R (ι a) (GR.-ᴳ_ R (ι b))
    image : ∀ i → Σ Carrier λ a → x i ≈ ι a
    image i = X i , GR.≈ᴳ-refl R

    agree : ∀ p q → diff K x (p , q) ≈ (v p ⊖ v q)
    agree p q = GR.+ᴳ-cong R (ι-val R S X p) (GR.neg-cong R (ι-val R S X q))

  Holds : Row (Fin n) → Set ℓ′
  Holds (p , q) = v q ≲ v p

  alternative : (∀ a → 0# ≲ a) → ∀ N M → 1 ≤ N → 1 ≤ M →
    (∀ i → 1# ≲ X i) → (∀ i → X i ≲ natCast R M) →
    ∀ rs → All Holds rs → ∀ U V → 1# ≲ v U →
    Point N M ((V , U) ∷ rs) ⊎ (Σ Carrier λ k → (1# ≲ k) × ((v V * k) ≲ (v U * k)))
  alternative least N M _ mp lo hi rs valid U V active =
    Sum.map₂ (extract R S x image {Γ} least represent (v U) (v V) active)
      (search K x {Δ} N M mp
        (λ i → C.row (C.old (low i , GR.≈ᴳ-refl R)))
        (λ i → C.row (C.old (high i , GR.+ᴳ-cong R
          (GR.≈ᴳ-trans R (cast-nat R S M) (E.ι-nat R S M)) (GR.≈ᴳ-refl R))))
        ((V , U) ∷ rs) (C.row (C.new (agree V U)) ∷ All.tabulate reason))
    where
    sides : Label rs → Carrier × Carrier
    sides (low i) = X i , 1#
    sides (high i) = natCast R M , X i
    sides (given (p , q) _) = v p , v q

    pair : Carrier × Carrier → G
    pair (a , b) = a ⊖ b

    Γ : G → Set (c ⊔ ℓ)
    Γ g = Σ (Label rs) λ j → g ≈ pair (sides j)

    Δ = C._+row_ K x Γ (v V ⊖ v U)

    witness : ∀ j → E.Rep R S (pair (sides j))
    witness (low i) = rep-row R S (lo i)
    witness (high i) = rep-row R S (hi i)
    witness (given (p , q) m) = rep-row R S (All.lookup valid m)

    represent : ∀ {g} → Γ g → E.Rep R S g
    represent (j , eq) = E.rep L Z z Z≲L Z≲n (GR.≈ᴳ-trans R eq e)
      where
      open E.Rep (witness j) renaming (eq to e)

    reason : ∀ {r} → r ∈ rs → C.Cone K x Δ (diff K x r)
    reason {p , q} m = C.row (C.old (given (p , q) m , agree p q))
