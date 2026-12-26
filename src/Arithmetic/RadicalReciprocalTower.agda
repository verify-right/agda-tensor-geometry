{-# OPTIONS --safe --without-K #-}
-- Reciprocals in the radical tower ℚ[√p₁]…[√pₖ] (Arithmetic.RadicalTowerOrder).
--
-- An `Inverse K` gives d⁻¹ with d·d⁻¹ = 1 for every d ≠ 0 in the ordered domain K.
-- No zero test is needed beyond the hypothesis d ≢ 0: the inverse is a function of d and
-- of the proof of d ≢ 0.
--
-- Step (conjugation).  Let K have an inverse, p > 0 and Irr K p (a² = p b² ⇒ a = b = 0).
-- For (a , b) = a + b√p ≠ 0 put N = a² − p b².  Then N ≠ 0 by Irr K p, and
--     (a + b√p)(a − b√p) N⁻¹ = (a² − p b²) N⁻¹ = 1.
-- Hence K[√p] (Arithmetic.RadicalOrderOver.Order.Ext) has an inverse.
--
-- Induction on the radicands gives an inverse on every level of `tower ps G`, starting from
-- ℚ with `1/_` (Data.Rational.Properties.*-inverseʳ).  This is the textbook fact that a
-- finite tower of quadratic extensions of a field is a field, written without a zero test
-- on K: only nonzero elements are inverted.
module Arithmetic.RadicalReciprocalTower where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Arithmetic.RadicalIrrStep using (Irr)
open import Arithmetic.RadicalOrderOver using (module Order)
open import Arithmetic.RadicalTowerOrder using (Level; Good; tower; next; Pos; Indep)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1/_; ≢-nonZero)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

record Inverse (K : OrderedDomain) : Set where
  open OrderedDomain K using (Carrier; _*_; 0#; 1#)
  field
    inv : ∀ d → d ≢ 0# → Carrier
    inv-r : ∀ d (nz : d ≢ 0#) → d * inv d nz ≡ 1#

-- ℚ
ℚ-inverse : Inverse ℚ-domain
ℚ-inverse = record
  { inv = λ d nz → (1/ d) {{≢-nonZero nz}}
  ; inv-r = λ d nz → Q.*-inverseʳ d {{≢-nonZero nz}} }

-- the conjugation step
module Quadratic (K : OrderedDomain) (I : Inverse K) (p : OrderedDomain.Carrier K)
  (0<p : Lemmas._<_ K (OrderedDomain.0# K) p) (irrP : Irr K p) where
  open OrderedDomain K using (Carrier; _+_; _*_; -_; 0#; 1#)
  open Lemmas K
  open Inverse I
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  module X = Order K
  module E = X.Ext p 0<p irrP

  norm : Carrier → Carrier → Carrier
  norm a b = a * a + - (p * (b * b))

  norm≢0 : ∀ a b → (a , b) ≢ (0# , 0#) → norm a b ≢ 0#
  norm≢0 a b nz n0 with irrP a b (trans (solve 3 (λ a p b → (a :* a) := (((a :* a) :+ (:- (p :* (b :* b)))) :+ (p :* (b :* b)))) refl a p b)
                                       (trans (cong (_+ p * (b * b)) n0) (+-identityˡ _)))
  ... | refl , refl = nz refl

  ext-inv : Inverse E.extension
  ext-inv = record { inv = λ { (a , b) nz → i a b nz } ; inv-r = λ { (a , b) nz → r a b nz } }
    where
    i : ∀ a b → (a , b) ≢ (0# , 0#) → E.R
    i a b nz = a * inv (norm a b) (norm≢0 a b nz) , - b * inv (norm a b) (norm≢0 a b nz)
    r : ∀ a b (nz : (a , b) ≢ (0# , 0#)) → (a , b) E.⊗ i a b nz ≡ (1# , 0#)
    r a b nz = cong₂ _,_
      (trans (solve 4 (λ a b p j → ((a :* (a :* j)) :+ (p :* (b :* ((:- b) :* j)))) := (((a :* a) :+ (:- (p :* (b :* b)))) :* j)) refl a b p (inv (norm a b) _))
             (inv-r (norm a b) (norm≢0 a b nz)))
      (solve 3 (λ a b j → ((a :* ((:- b) :* j)) :+ (b :* (a :* j))) := con (+ 0)) refl a b (inv (norm a b) _))

-- every level of the tower
tower-inverse : ∀ ps (G : Good ps) → Inverse (Level.K (tower ps G))
tower-inverse [] G = ℚ-inverse
tower-inverse (p ∷ ps) (G , pos , Ip) = Quadratic.ext-inv K (tower-inverse ps G) q 0<q (irr p Ip)
  where
  open Level (tower ps G)
  open Embedding embedding
  open Lemmas K using (_<_; ≤-trans; ≤-reflexive)
  open OrderedDomain K using (0#)
  q = ι p
  0<q : 0# < q
  0<q = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (proj₁ pos)) , λ e → proj₂ pos (sym (ι-inj0 (sym e)))
