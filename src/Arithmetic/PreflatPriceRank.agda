{-# OPTIONS --safe --without-K #-}

-- The finite Crofton price depends on the rank function only through the ranks of the
-- terms. The sectors, the prefixes and the weights of the terms do not depend on it.
-- Three rank functions with a pointwise relation between their values therefore give
-- price lists that agree term by term in the weights and are related in the ranks.
-- Evaluating in prime vectors then transfers laws about ranks to laws about prices:
--
--   ev-zero   a rank function that vanishes gives price value 0        (λ(0) = 0)
--   ev-mul    rk₁ = rk₂ · rk₃ with rk₂, rk₃ ≥ 1 gives ev₁ = ev₂ + ev₃  (λ(mn) = λ(m)+λ(n))
--   ev-mono   1 ≤ rk₁ ≤ rk₂ gives ev₁ ≤v ev₂ if every weight is nonnegative
--
-- The weights are those of `price (λ _ → 1)`; `weights-of` transfers any property of them
-- to the price of another rank function.
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.Product.Base using (Σ)

module Arithmetic.PreflatPriceRank (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonPrice using (cutTerms)
open import Arithmetic.CroftonSectors using (sectors; orderOn; _⊟_; _⊞_)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.FracOrderedGroup using (fracOrdered)
import Arithmetic.PrimeVec as PV
import Arithmetic.PrimeVecCarrier as PC
import Arithmetic.PrimeVecEv as X
open import Arithmetic.OrderedAbGroup using (OrderedAbGroup)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.Nat.Base using (ℕ; _≤_; _*_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open TS.WithTotal K E tl using (price; sectorTerms)

private
  G : OrderedAbGroup
  G = fracOrdered K E
  Frac = CP.Frac K E
  module V = PV G
  module VC = PC G
  module EV = X G

-- Three term lists with the same weights; the ranks are related by R.
data Tri (R : ℕ → ℕ → ℕ → Set) : List (ℕ × Frac) → List (ℕ × Frac) → List (ℕ × Frac) → Set where
  []  : Tri R [] [] []
  _∷_ : ∀ {a b c w L M N} → R a b c → Tri R L M N → Tri R ((a , w) ∷ L) ((b , w) ∷ M) ((c , w) ∷ N)

Tri-++ : ∀ {R L M N L′ M′ N′} → Tri R L M N → Tri R L′ M′ N′ → Tri R (L ++ L′) (M ++ M′) (N ++ N′)
Tri-++ [] t′ = t′
Tri-++ (r ∷ t) t′ = r ∷ Tri-++ t t′

Tri-cal : ∀ {R L M N} → Tri R L M N →
  Tri R (TS.calibrate K E L) (TS.calibrate K E M) (TS.calibrate K E N)
Tri-cal [] = []
Tri-cal (r ∷ t) = r ∷ Tri-cal t

module _ {R : ℕ → ℕ → ℕ → Set} (rk₁ rk₂ rk₃ : List Point → ℕ) (rel : ∀ L → R (rk₁ L) (rk₂ L) (rk₃ L)) where

  Tri-cut : ∀ (w : Point → Frac) pre L →
    Tri R (cutTerms rk₁ w _⊟_ pre L) (cutTerms rk₂ w _⊟_ pre L) (cutTerms rk₃ w _⊟_ pre L)
  Tri-cut w pre [] = []
  Tri-cut w pre (p ∷ []) = []
  Tri-cut w pre (p ∷ q ∷ ps) = rel (pre ++ p ∷ []) ∷ Tri-cut w (pre ++ p ∷ []) (q ∷ ps)

  Tri-concat : ∀ sites ss →
    Tri R (concatMap (sectorTerms rk₁ sites) ss) (concatMap (sectorTerms rk₂ sites) ss)
          (concatMap (sectorTerms rk₃ sites) ss)
  Tri-concat sites [] = []
  Tri-concat sites ((A , B) ∷ ss) = Tri-++ (Tri-cut _ [] _) (Tri-concat sites ss)

  Tri-price : ∀ sites → Tri R (price rk₁ sites) (price rk₂ sites) (price rk₃ sites)
  Tri-price sites = Tri-cal (Tri-concat sites (sectors sites))

------------------------------------------------------------------------
-- Evaluation in prime vectors

open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Properties.CommutativeSemigroup
open V using (_≐_; _⊕_; 𝟎; _≤v_; lam)
open OrderedAbGroup G using (P)
private
  module VM = CommutativeMonoid VC.vecMonoid
  module CS = Algebra.Properties.CommutativeSemigroup (CommutativeMonoid.commutativeSemigroup VC.vecMonoid)

ev-zero : ∀ {L M N} → Tri (λ a _ _ → a ≡ 0) L M N → EV.ev L ≐ 𝟎
ev-zero [] = VM.refl {𝟎}
ev-zero (_∷_ {a} {w = w} {L} e t) =
  VM.trans {lam w a ⊕ EV.ev L} {𝟎 ⊕ 𝟎} {𝟎}
    (VM.∙-cong {lam w a} {𝟎} {EV.ev L} {𝟎} (VM.trans {lam w a} {lam w 0} {𝟎} (VC.lam-≡ w e) (VC.lam-0 w)) (ev-zero t))
    (VM.identityˡ 𝟎)

ev-mul : ∀ {L M N} → Tri (λ a b c → a ≡ b * c × 1 ≤ b × 1 ≤ c) L M N →
  EV.ev L ≐ EV.ev M ⊕ EV.ev N
ev-mul [] = VM.sym {𝟎 ⊕ 𝟎} {𝟎} (VM.identityˡ 𝟎)
ev-mul (_∷_ {a} {b} {c} {w} {L} {M} {N} (e , 1≤b , 1≤c) t) =
  VM.trans {lam w a ⊕ EV.ev L} {(lam w b ⊕ lam w c) ⊕ (EV.ev M ⊕ EV.ev N)}
    {(lam w b ⊕ EV.ev M) ⊕ (lam w c ⊕ EV.ev N)}
    (VM.∙-cong {lam w a} {lam w b ⊕ lam w c} {EV.ev L} {EV.ev M ⊕ EV.ev N}
      (VM.trans {lam w a} {lam w (b * c)} {lam w b ⊕ lam w c} (VC.lam-≡ w e) (VC.lam-mul′ w 1≤b 1≤c)) (ev-mul t))
    (CS.medial (lam w b) (lam w c) (EV.ev M) (EV.ev N))

ev-mono : ∀ {L M N} → Tri (λ a b _ → 1 ≤ a × a ≤ b) L M N →
  All (λ t → P (proj₂ t)) L → EV.ev L ≤v EV.ev M
ev-mono [] _ = V.≤v-refl {𝟎}
ev-mono (_∷_ {a} {b} {w = w} {L} {M} (1≤a , a≤b) t) (pw All.∷ ps) =
  VC.⊕-mono-≤v {lam w a} {lam w b} {EV.ev L} {EV.ev M} (VC.lam-mono {w} {a} {b} pw 1≤a a≤b) (ev-mono t ps)

-- Weights do not depend on the rank function.
Tri-weights : ∀ {R L M N} → Tri R L M N → All (λ t → P (proj₂ t)) L → All (λ t → P (proj₂ t)) M
Tri-weights [] _ = All.[]
Tri-weights (_ ∷ t) (pw All.∷ ps) = pw All.∷ Tri-weights t ps

-- Every term of the price has a nonnegative weight. This is the geometric input of
-- monotonicity: the weight of a gap in a sector is nonnegative for the sorted sites
-- (`CroftonWeight.weight-nonneg`). Its use for the sectors of arbitrary site lists
-- is not proved in this library.
WeightsNonneg : Set
WeightsNonneg = ∀ sites → All (λ t → P (proj₂ t)) (price (λ _ → 1) sites)
