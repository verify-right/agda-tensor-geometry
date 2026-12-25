{-# OPTIONS --safe --without-K #-}
-- The closed sector list of `Arithmetic.CroftonSectors` split at ±m′.
--
-- Let U = U₁ ++ m ∷ U₂ be the sorted list of upper rays (`AllPairs Sorted`)
-- and let f be its head, f ∷ X′ = U₁ ++ [m]. The circle is U ++ (−U), closed
-- by f. Its sectors are three consecutive runs of consecutive pairs
--
--   X = U₁ ++ [m]                          cross m · ≤ 0   (sign −)
--   Y = m ∷ U₂ ++ −U₁ ++ [−m]              cross m · ≥ 0   (sign +)
--   Z = −m ∷ −U₂ ++ [f]                    cross m · ≤ 0   (sign −)
--
-- Theorem `circle-pairs`. cyc (U ++ −U) ≡ adj X ++ (adj Y ++ adj Z).
-- Theorem `signs`. On X and Z every ray x has cross m x ≤ 0, on Y every ray
-- has 0 ≤ cross m x. Hence each pair of a run has one weak sign
-- (`adj-all`). The runs Z, X join at f: `glue` adj Z ++ adj X ≡ adj (−m ∷ −U₂ ++ X),
-- a chain from −m to m.
module Arithmetic.CroftonCircleList where

open import Arithmetic.CroftonComplete using (≤0-of-sorted; cross-self; le0⁻; ge0⁻)
open import Arithmetic.CroftonSectors using (adj; cyc)
open import Arithmetic.ProjectionChain using (Vec; cross; neg; Sorted)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-assoc; map-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; -_; _*_; _-_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- adj of concatenations

adj-join : ∀ P y Q → adj (P ++ y ∷ Q) ≡ adj (P ++ y ∷ []) ++ adj (y ∷ Q)
adj-join []           y Q = refl
adj-join (a ∷ [])     y Q = refl
adj-join (a ∷ b ∷ P)  y Q = cong ((a , b) ∷_) (adj-join (b ∷ P) y Q)

lastV : Vec → List Vec → Vec
lastV x []       = x
lastV x (y ∷ ys) = lastV y ys

lastV-snoc : ∀ x xs y → lastV x (xs ++ y ∷ []) ≡ y
lastV-snoc x []       y = refl
lastV-snoc x (z ∷ xs) y = lastV-snoc z xs y

adj-all : ∀ {S : Vec → Set} {L} → All S L → All (λ p → S (proj₁ p) × S (proj₂ p)) (adj L)
adj-all {S} {[]}         []                = []
adj-all {S} {x ∷ []}     (_ ∷ [])          = []
adj-all {S} {x ∷ y ∷ L}  (sx ∷ sy ∷ sL)    = (sx , sy) ∷ adj-all {S} {y ∷ L} (sy ∷ sL)

------------------------------------------------------------------------
-- The three runs

-- X = U₁ ++ [m], Y, Z as lists of rays
runX : List Vec → Vec → List Vec
runX U₁ m = U₁ ++ m ∷ []

runY : List Vec → Vec → List Vec → List Vec
runY U₁ m U₂ = (m ∷ (U₂ ++ map neg U₁)) ++ neg m ∷ []

runZ : Vec → Vec → List Vec → List Vec
runZ f m U₂ = neg m ∷ (map neg U₂ ++ f ∷ [])

-- Reshaping of the closed circle list.
reshape : ∀ U₁ m U₂ f → ((U₁ ++ m ∷ U₂) ++ map neg (U₁ ++ m ∷ U₂)) ++ f ∷ []
  ≡ U₁ ++ m ∷ ((U₂ ++ map neg U₁) ++ neg m ∷ (map neg U₂ ++ f ∷ []))
reshape U₁ m U₂ f =
  trans (++-assoc (U₁ ++ m ∷ U₂) (map neg (U₁ ++ m ∷ U₂)) (f ∷ []))
   (trans (++-assoc U₁ (m ∷ U₂) (map neg (U₁ ++ m ∷ U₂) ++ f ∷ []))
    (cong (λ t → U₁ ++ m ∷ t)
      (trans (cong (λ t → U₂ ++ t ++ f ∷ []) (map-++ neg U₁ (m ∷ U₂)))
        (trans (cong (U₂ ++_) (++-assoc (map neg U₁) (neg m ∷ map neg U₂) (f ∷ [])))
          (sym (++-assoc U₂ (map neg U₁) (neg m ∷ (map neg U₂ ++ f ∷ []))))))))

circle-pairs-gen : ∀ U₁ m U₂ f →
  adj (((U₁ ++ m ∷ U₂) ++ map neg (U₁ ++ m ∷ U₂)) ++ f ∷ [])
  ≡ adj (runX U₁ m) ++ (adj (runY U₁ m U₂) ++ adj (runZ f m U₂))
circle-pairs-gen U₁ m U₂ f =
  trans (cong adj (reshape U₁ m U₂ f))
    (trans (adj-join U₁ m ((U₂ ++ map neg U₁) ++ neg m ∷ (map neg U₂ ++ f ∷ [])))
      (cong (adj (runX U₁ m) ++_) (adj-join (m ∷ (U₂ ++ map neg U₁)) (neg m) (map neg U₂ ++ f ∷ []))))

-- The head of X is f: cyc closes the circle with f.
circle-pairs : ∀ U₁ m U₂ f X′ → U₁ ++ m ∷ [] ≡ f ∷ X′ →
  cyc ((U₁ ++ m ∷ U₂) ++ map neg (U₁ ++ m ∷ U₂))
  ≡ adj (runX U₁ m) ++ (adj (runY U₁ m U₂) ++ adj (runZ f m U₂))
circle-pairs [] m U₂ .m [] refl = circle-pairs-gen [] m U₂ m
circle-pairs (a ∷ U₁) m U₂ .a X′ refl = circle-pairs-gen (a ∷ U₁) m U₂ a

-- Z and X join at f into a chain from −m to m.
glue : ∀ U₁ m U₂ f X′ → U₁ ++ m ∷ [] ≡ f ∷ X′ →
  adj (runZ f m U₂) ++ adj (runX U₁ m) ≡ adj (neg m ∷ (map neg U₂ ++ runX U₁ m))
glue U₁ m U₂ f X′ eq =
  trans (cong (λ X → adj (runZ f m U₂) ++ adj X) eq)
    (trans (sym (adj-join (neg m ∷ map neg U₂) f X′))
      (cong (λ X → adj (neg m ∷ (map neg U₂ ++ X))) (sym eq)))

------------------------------------------------------------------------
-- Signs of the runs

private
  cross-negʳ′ : ∀ m x → cross m (neg x) ≡ - cross m x
  cross-negʳ′ (m₁ , m₂) (x₁ , x₂) = go m₁ m₂ x₁ x₂
    where go : ∀ m₁ m₂ x₁ x₂ → m₁ * (- x₂) - m₂ * (- x₁) ≡ - (m₁ * x₂ - m₂ * x₁)
          go = solve-∀

  nonpos⇒neg-nonneg : ∀ {c} → c ≤ 0ℚ → 0ℚ ≤ - c
  nonpos⇒neg-nonneg {c} h = Q.neg-antimono-≤ h

  nonneg⇒neg-nonpos : ∀ {c} → 0ℚ ≤ c → - c ≤ 0ℚ
  nonneg⇒neg-nonpos {c} h = Q.neg-antimono-≤ h

-- S⁻ m x : cross m x ≤ 0 ;  S⁺ m x : 0 ≤ cross m x
S⁻ S⁺ : Vec → Vec → Set
S⁻ m x = cross m x ≤ 0ℚ
S⁺ m x = 0ℚ ≤ cross m x

neg⁻ : ∀ {m x} → S⁻ m x → S⁺ m (neg x)
neg⁻ {m} {x} h = subst (0ℚ ≤_) (sym (cross-negʳ′ m x)) (nonpos⇒neg-nonneg h)

neg⁺ : ∀ {m x} → S⁺ m x → S⁻ m (neg x)
neg⁺ {m} {x} h = subst (_≤ 0ℚ) (sym (cross-negʳ′ m x)) (nonneg⇒neg-nonpos h)

all-neg⁻ : ∀ {m L} → All (S⁻ m) L → All (S⁺ m) (map neg L)
all-neg⁻ {m} {[]}     []       = []
all-neg⁻ {m} {x ∷ L} (s ∷ ss) = neg⁻ {m} {x} s ∷ all-neg⁻ {m} {L} ss

all-neg⁺ : ∀ {m L} → All (S⁺ m) L → All (S⁻ m) (map neg L)
all-neg⁺ {m} {[]}     []       = []
all-neg⁺ {m} {x ∷ L} (s ∷ ss) = neg⁺ {m} {x} s ∷ all-neg⁺ {m} {L} ss

split-sorted : ∀ U₁ {m U₂} → AllPairs Sorted (U₁ ++ m ∷ U₂) → All (λ a → Sorted a m) U₁ × All (Sorted m) U₂
split-sorted []        (s ∷ _)  = [] , s
split-sorted (a ∷ U₁) {m} {U₂} (sa ∷ rest) =
  (All.head (proj₂ (AllP.++⁻ U₁ sa)) ∷ proj₁ ih) , proj₂ ih
  where ih = split-sorted U₁ rest

sorted⁻ : ∀ {m L} → All (λ a → Sorted a m) L → All (S⁻ m) L
sorted⁻ {m} {[]}     []       = []
sorted⁻ {m} {a ∷ L} (s ∷ ss) = ≤0-of-sorted {a} {m} s ∷ sorted⁻ {m} {L} ss

m⁰ : ∀ m → cross m m ≡ 0ℚ
m⁰ m = cross-self m

signs-X : ∀ {U₁ m U₂} → AllPairs Sorted (U₁ ++ m ∷ U₂) → All (S⁻ m) (runX U₁ m)
signs-X {U₁} {m} {U₂} ap = AllP.++⁺ {P = S⁻ m} {xs = U₁} {ys = m ∷ []} (sorted⁻ {m} {U₁} (proj₁ (split-sorted U₁ ap)))
                              (Q.≤-reflexive (m⁰ m) ∷ [])

neg-m : ∀ m → cross m (neg m) ≡ 0ℚ
neg-m m = trans (cross-negʳ′ m m) (cong -_ (m⁰ m))

++⁺′ : ∀ {S : Vec → Set} {xs ys} → All S xs → All S ys → All S (xs ++ ys)
++⁺′ {S} = AllP.++⁺ {P = S}

signs-Y : ∀ {U₁ m U₂} → AllPairs Sorted (U₁ ++ m ∷ U₂) → All (S⁺ m) (runY U₁ m U₂)
signs-Y {U₁} {m} {U₂} ap =
  Q.≤-reflexive (sym (m⁰ m)) ∷ ++⁺′ {S⁺ m} {U₂ ++ map neg U₁} {neg m ∷ []} (++⁺′ {S⁺ m} {U₂} {map neg U₁} pU₂ nU₁) (Q.≤-reflexive (sym (neg-m m)) ∷ [])
  where
  pU₂ : All (S⁺ m) U₂
  pU₂ = proj₂ (split-sorted U₁ ap)
  nU₁ : All (S⁺ m) (map neg U₁)
  nU₁ = all-neg⁻ {m} {U₁} (sorted⁻ {m} {U₁} (proj₁ (split-sorted U₁ ap)))

signs-Z : ∀ {U₁ m U₂ f X′} → AllPairs Sorted (U₁ ++ m ∷ U₂) → U₁ ++ m ∷ [] ≡ f ∷ X′ → All (S⁻ m) (runZ f m U₂)
signs-Z {U₁} {m} {U₂} {f} {X′} ap eq =
  Q.≤-reflexive (neg-m m) ∷ ++⁺′ {S⁻ m} {map neg U₂} {f ∷ []} (all-neg⁺ {m} {U₂} (proj₂ (split-sorted U₁ ap)))
    (All.head (subst (All (S⁻ m)) eq (signs-X ap)) ∷ [])
