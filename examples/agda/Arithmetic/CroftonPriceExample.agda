{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.CroftonPrice: the wire e = p − q = (3,4), ‖e‖ = 5.
--
-- K = ℚ, since all ray lengths below are rational. The counterclockwise rays
-- (4,−3) = −J e, (1,0), (0,1), (−4,3) = J e bound three sectors. The sum of
-- their weights telescopes to φ_e(−Je) − φ_e(Je) = 5 + 5. The other half
-- circle gives another 10, so ∮|⟨u,e⟩| = 20 = 4‖e‖ and (1/4)·20 = ‖e‖.
module Arithmetic.CroftonPriceExample where

open import Arithmetic.CroftonPrice
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _/_; _≤_; NonZero)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Data.Empty using (⊥)
open import Arithmetic.ConvexSplit using (Point)
open import Relation.Nullary.Decidable using (from-yes)

ℚ-emb : Embedding ℚ-domain
ℚ-emb = record
  { ι = λ x → x ; ι-0 = refl ; ι-1 = refl ; ι-+ = λ _ _ → refl ; ι-* = λ _ _ → refl
  ; ι-≤ = λ h → h ; ι-inj0 = λ h → h }

open Lengths ℚ-domain ℚ-emb using (IsLenK; mkLen)

5ℚ : ℚ
5ℚ = + 5 / 1

e₁ e₂ : ℚ
e₁ = + 3 / 1
e₂ = + 4 / 1

0≤5 : 0ℚ ≤ 5ℚ
0≤5 = from-yes (0ℚ Q.≤? 5ℚ)

len5 : IsLenK (e₁ , e₂) 5ℚ
len5 = mkLen 0≤5 refl

5≢0 : 5ℚ ≢ 0ℚ
5≢0 ()

open Wire ℚ-domain ℚ-emb e₁ e₂ 5ℚ len5 5≢0

-- rays of the half circle from −J e to J e, with their rational lengths
ray₁ ray₂ : Ray ℚ-domain ℚ-emb
ray₁ = ray ((+ 1 / 1) , 0ℚ) 1ℚ (mkLen (from-yes (0ℚ Q.≤? 1ℚ)) refl) (λ ())
ray₂ = ray (0ℚ , (+ 1 / 1)) 1ℚ (mkLen (from-yes (0ℚ Q.≤? 1ℚ)) refl) (λ ())

-- Total weight of the three sectors (−Je,(1,0)), ((1,0),(0,1)), ((0,1),Je) equals 10/1.
half-circle : _≈_ ℚ-domain ℚ-emb (chainSum ℚ-domain ℚ-emb (e₁ , e₂) rJ′ ray₁ (ray₂ ∷ rJ ∷ [])) (fr ℚ-domain ℚ-emb (5ℚ ℚ.+ 5ℚ))
half-circle = half-wire {rJ′} {ray₁} {ray₂ ∷ rJ ∷ []} φ-J′ φ-J

-- A wire has one cut term: (rank of the prefix {p}, weight of the gap q − p).
wire-terms : cutTerms {Point} (λ _ → 3) (λ d → d) (λ a b → a) [] ((e₁ , e₂) ∷ (0ℚ , 0ℚ) ∷ [])
           ≡ (3 , (0ℚ , 0ℚ)) ∷ []
wire-terms = refl
