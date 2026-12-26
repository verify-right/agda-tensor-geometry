{-# OPTIONS --safe --without-K #-}
-- m·m′ direct copies of Z restrict to m copies of m′ copies of Z, by selector matrices (height 0):
--     copiesCopies : SelRestricts (copies (m · m′) Z) (copies m (copies m′ Z))
-- Proof: copies (a + b) Z ⪰ direct (copies a Z) (copies b Z) (`copies-add`, by induction on a with associativity of
-- the direct sum, `SelRestricts-assoc`), then induction on m using `SelRestricts-direct`.
module Arithmetic.DyadicRestrictionCopiesOfCopies where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc)
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionAssoc
open import Arithmetic.DyadicRestrictionCopies using (copiesMaps; copies-act)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct; left; right)
open import Matrix.DirectSum QP.+-*-commutativeRing using (Zm)

private variable
  ds : Shape

zipAB : ∀ (f g : ℕ → ℕ) ds → Zip _+ₙ_ (map f ds) (map g ds) (map (λ d → f d +ₙ g d) ds)
zipAB f g []       = end
zipAB f g (d ∷ ds) = leg (zipAB f g ds)

zipPre : ∀ (g : ℕ → ℕ) ds → Zip _+ₙ_ ds (map g ds) (map (λ d → d +ₙ g d) ds)
zipPre g []       = end
zipPre g (d ∷ ds) = leg (zipPre g ds)

------------------------------------------------------------------------
-- Zero copies are a unit

right-0 : ∀ b ds → right (zipAB (0 ×ₙ_) (b ×ₙ_) ds) ≋ᵐ idMaps (map (b ×ₙ_) ds)
right-0 b []       = []
right-0 b (d ∷ ds) = (λ i j → refl) ∷ right-0 b ds

left-0 : ∀ b ds (O : Tensor (map (0 ×ₙ_) ds)) → (∀ x → O x ≡ 0ℚ) →
  ∀ x → act (left (zipAB (0 ×ₙ_) (b ×ₙ_) ds)) O x ≡ 0ℚ
left-0 b []       O z tt       = z tt
left-0 b (d ∷ ds) O z (j , js) = refl

copies-unit : ∀ b (Z : Tensor ds) →
  SelRestricts (copies b Z) (direct (zipAB (0 ×ₙ_) (b ×ₙ_) _) (copies 0 Z) (copies b Z))
copies-unit {ds} b Z = restricts (idMaps _) eq , SelMaps-id _
  where
  eq : ∀ x → act (idMaps _) (copies b Z) x ≡ direct (zipAB (0 ×ₙ_) (b ×ₙ_) ds) (copies 0 Z) (copies b Z) x
  eq x = trans (act-id _ (copies b Z) x)
    (sym (trans (cong₂ ℚ._+_ (left-0 b ds (copies 0 Z) (λ _ → refl) x)
                 (trans (act-cong {As = right (zipAB (0 ×ₙ_) (b ×ₙ_) ds)} (right-0 b ds) (λ _ → refl) x) (act-id _ (copies b Z) x)))
                (QP.+-identityˡ _)))

------------------------------------------------------------------------
-- Copies add

copies-add : ∀ a b (Z : Tensor ds) →
  SelRestricts (copies (a +ₙ b) Z) (direct (zipAB (a ×ₙ_) (b ×ₙ_) _) (copies a Z) (copies b Z))
copies-add zero    b Z = copies-unit b Z
copies-add {ds} (suc a) b Z =
  SelRestricts-trans
    (SelRestricts-direct (zipSuc ds (a +ₙ b)) (zipPre (λ d → a ×ₙ d +ₙ b ×ₙ d) ds) (SelRestricts-refl Z) (copies-add a b Z))
    (SelRestricts-assoc (zipSuc ds a) (zipAB (suc a ×ₙ_) (b ×ₙ_) ds) (zipAB (a ×ₙ_) (b ×ₙ_) ds)
      (zipPre (λ d → a ×ₙ d +ₙ b ×ₙ d) ds) Z (copies a Z) (copies b Z))

------------------------------------------------------------------------
-- Copies of copies

SelMaps-copies0 : ∀ {es ds} (As : Maps es ds) → SelMaps (copiesMaps zero As)
SelMaps-copies0 []       = []
SelMaps-copies0 (A ∷ As) = (λ ()) ∷ SelMaps-copies0 As

zeroMaps : ∀ m ds → Maps (map (m ×ₙ_) ds) ds
zeroMaps m []       = []
zeroMaps m (d ∷ ds) = Zm ∷ zeroMaps m ds

copiesCopies : ∀ m m′ (Z : Tensor ds) → SelRestricts (copies (m ×ₙ m′) Z) (copies m (copies m′ Z))
copiesCopies {ds} zero m′ Z =
  restricts (copiesMaps zero (zeroMaps m′ ds)) (λ x → copies-act zero (zeroMaps m′ ds) Z x) ,
  SelMaps-copies0 (zeroMaps m′ ds)
copiesCopies {ds} (suc m) m′ Z =
  SelRestricts-trans (copies-add m′ (m ×ₙ m′) Z)
    (SelRestricts-direct (zipAB (m′ ×ₙ_) ((m ×ₙ m′) ×ₙ_) ds) (zipSuc (map (m′ ×ₙ_) ds) m)
      (SelRestricts-refl (copies m′ Z)) (copiesCopies m m′ Z))

-- The restriction needed for transitivity of ⪯M: its maps have entries of height 0.
HtRestricts-copies-copies : ∀ m m′ (Z : Tensor ds) → HtRestricts 0 (copies (m ×ₙ m′) Z) (copies m (copies m′ Z))
HtRestricts-copies-copies m m′ Z = SelRestricts→Ht (copiesCopies m m′ Z)

------------------------------------------------------------------------
-- Dimension bound

-- m ≤ 2^a and every leg dimension ≤ 2^b give leg dimensions m·d ≤ 2^(a+b) for m copies.
Dims-copies : ∀ {a b m ds} → m ≤ 2 ^ a → Dims b ds → Dims (a +ₙ b) (map (m ×ₙ_) ds)
Dims-copies {a} {b} {m} le []         = []
Dims-copies {a} {b} {m} le (dle ∷ dims) =
  NP.≤-trans (NP.*-mono-≤ {_} {2 ^ a} le dle) (NP.≤-reflexive {2 ^ a ×ₙ 2 ^ b} {2 ^ (a +ₙ b)} (sym (NP.^-distribˡ-+-* 2 a b))) ∷ Dims-copies {a} {b} {m} le dims
