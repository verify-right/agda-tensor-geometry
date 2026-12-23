{-# OPTIONS --safe --without-K #-}
-- The monotone chain of a strictly ordered list of points (Andrew, 1979),
-- parametrised by the direction of the order.
--
-- Fix a strict order `_≺_` on points such that, for p ≺ b ≺ a, the pop lemmas
-- hold (Arithmetic.HullPop for the order of Arithmetic.LexOrder). For a list
-- ps with AllPairs _≺_ ps, `build ps` is a sublist of ps, kept by strict left
-- turns, built by processing ps from the end:
--
--   push p (b ∷ a ∷ s) = p ∷ b ∷ a ∷ s   if 0 < orient p b a,
--                      = push p (a ∷ s)  otherwise.
--
-- Theorem `build-convex`. All consecutive triples of build ps turn strictly left.
-- Theorem `build-above`.  Every z ∈ ps lies in the slab of an edge a→b of
--   build ps (a ⪯ z ⪯ b) on its left, or z is the only point of the chain.
-- Further `build-∈` (chain ⊆ ps), `build-head`, `build-bot` (the first and the
-- last point are kept).

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.HullEdges using (Convex; bot)
open import Arithmetic.Orientation using (orient)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Data.Bool.Base using (Bool; true; false)
open import Relation.Nullary.Decidable using (yes; no; ⌊_⌋)

module Arithmetic.HullChain
  (_≺_ : Point → Point → Set)
  (≺-trans : ∀ {a b c} → a ≺ b → b ≺ c → a ≺ c)
  (pop₁ : ∀ {p b a z} → p ≺ b → b ≺ a → (b ≺ z ⊎ b ≡ z) → (z ≺ a ⊎ z ≡ a) →
    0ℚ ≤ orient b a z → orient p b a ≤ 0ℚ → 0ℚ ≤ orient p a z)
  (pop₂ : ∀ {p a c z} → p ≺ a → a ≺ c → (p ≺ z ⊎ p ≡ z) → (z ≺ a ⊎ z ≡ a) →
    0ℚ ≤ orient p a z → orient p a c ≤ 0ℚ → 0ℚ ≤ orient p c z)
  where

_⪯_ : Point → Point → Set
a ⪯ b = a ≺ b ⊎ a ≡ b

private
  ≺-⪯ : ∀ {a b c} → a ≺ b → b ⪯ c → a ≺ c
  ≺-⪯ h (inj₁ k) = ≺-trans h k
  ≺-⪯ h (inj₂ refl) = h

  ⪯-≺ : ∀ {a b c} → a ⪯ b → b ≺ c → a ≺ c
  ⪯-≺ (inj₁ h) k = ≺-trans h k
  ⪯-≺ (inj₂ refl) k = k

------------------------------------------------------------------------
-- The chain

pb : Point → Point → List Point → List Point
pb p b [] = p ∷ b ∷ []
pb p b T@(a ∷ s) with 0ℚ Q.<? orient p b a
... | yes _ = p ∷ b ∷ T
... | no _ = pb p a s

push : Point → List Point → List Point
push p [] = p ∷ []
push p (b ∷ T) = pb p b T

build : List Point → List Point
build = foldr push []

-- z lies on the left of an edge a→b of the chain, between a and b, or z is
-- the last point.
Above : List Point → Point → Set
Above [] z = ⊥
Above (a ∷ []) z = z ≡ a
Above (a ∷ b ∷ s) z = (a ≺ b × a ⪯ z × z ⪯ b × 0ℚ ≤ orient a b z) ⊎ Above (b ∷ s) z

------------------------------------------------------------------------
-- Convexity

convex-tail : ∀ b S → Convex (b ∷ S) → Convex S
convex-tail b [] _ = tt
convex-tail b (a ∷ []) _ = tt
convex-tail b (a ∷ c ∷ s) h = proj₂ h

convex-pb : ∀ p b T → Convex (b ∷ T) → Convex (pb p b T)
convex-pb p b [] _ = tt
convex-pb p b T@(a ∷ s) c with 0ℚ Q.<? orient p b a
... | yes h = h , c
... | no _ = convex-pb p a s (convex-tail b T c)

convex-push : ∀ p S → Convex S → Convex (push p S)
convex-push p [] _ = tt
convex-push p (b ∷ T) c = convex-pb p b T c

build-convex : ∀ ps → Convex (build ps)
build-convex [] = tt
build-convex (p ∷ ps) = convex-push p (build ps) (build-convex ps)

------------------------------------------------------------------------
-- Shape: order, members, head, last point

ap-tail : ∀ {x xs} → AllPairs _≺_ (x ∷ xs) → AllPairs _≺_ xs
ap-tail (_ ∷ h) = h

all-tail : ∀ {x xs} {P : Point → Set} → All P (x ∷ xs) → All P xs
all-tail (_ ∷ h) = h

asc-pb : ∀ p b T → All (p ≺_) (b ∷ T) → AllPairs _≺_ (b ∷ T) → AllPairs _≺_ (pb p b T)
asc-pb p b [] (h ∷ _) (_ ∷ _) = (h ∷ []) ∷ ([] ∷ [])
asc-pb p b T@(a ∷ s) hp hs with 0ℚ Q.<? orient p b a
... | yes _ = hp ∷ hs
... | no _ = asc-pb p a s (all-tail hp) (ap-tail hs)

push-asc : ∀ p S → All (p ≺_) S → AllPairs _≺_ S → AllPairs _≺_ (push p S)
push-asc p [] _ _ = [] ∷ []
push-asc p (b ∷ T) hp hs = asc-pb p b T hp hs

∈-pb : ∀ p b T {x} → x ∈ pb p b T → x ≡ p ⊎ x ∈ (b ∷ T)
∈-pb p b [] (here e) = inj₁ e
∈-pb p b [] (there m) = inj₂ m
∈-pb p b T@(a ∷ s) m with 0ℚ Q.<? orient p b a
∈-pb p b T@(a ∷ s) (here e) | yes _ = inj₁ e
∈-pb p b T@(a ∷ s) (there m) | yes _ = inj₂ m
... | no _ with ∈-pb p a s m
...   | inj₁ e = inj₁ e
...   | inj₂ m′ = inj₂ (there m′)

push-∈ : ∀ p S {x} → x ∈ push p S → x ≡ p ⊎ x ∈ S
push-∈ p [] (here e) = inj₁ e
push-∈ p (b ∷ T) m = ∈-pb p b T m

head-pb : ∀ p b T → ∃ λ S′ → pb p b T ≡ p ∷ S′
head-pb p b [] = b ∷ [] , refl
head-pb p b T@(a ∷ s) with 0ℚ Q.<? orient p b a
... | yes _ = b ∷ T , refl
... | no _ = head-pb p a s

bot-pb : ∀ p b T → bot p (proj₁ (head-pb p b T)) ≡ bot p (b ∷ T)
bot-pb p b [] = refl
bot-pb p b T@(a ∷ s) with 0ℚ Q.<? orient p b a
... | yes _ = refl
... | no _ = bot-pb p a s

push-head : ∀ p S → ∃ λ S′ → push p S ≡ p ∷ S′
push-head p [] = [] , refl
push-head p (b ∷ T) = head-pb p b T

push-bot : ∀ p S → bot p (proj₁ (push-head p S)) ≡ bot p S
push-bot p [] = refl
push-bot p (b ∷ T) = bot-pb p b T

build-head : ∀ p ps → ∃ λ C → build (p ∷ ps) ≡ p ∷ C
build-head p ps = push-head p (build ps)

bot-build : ∀ p ps → bot p (build ps) ≡ bot p ps
bot-build p [] = refl
bot-build p (q ∷ qs) = trans (cong (bot p) (proj₂ (push-head q (build qs))))
  (trans (push-bot q (build qs)) (bot-build q qs))

build-∈ : ∀ ps {x} → x ∈ build ps → x ∈ ps
build-∈ [] ()
build-∈ (p ∷ ps) m with push-∈ p (build ps) m
... | inj₁ e = here e
... | inj₂ m′ = there (build-∈ ps m′)

all-build : ∀ {p} ps → All (p ≺_) ps → All (p ≺_) (build ps)
all-build ps hp = All.tabulate (λ m → All.lookup hp (build-∈ ps m))

build-asc : ∀ ps → AllPairs _≺_ ps → AllPairs _≺_ (build ps)
build-asc [] _ = []
build-asc (p ∷ ps) (hp ∷ hs) = push-asc p (build ps) (all-build ps hp) (build-asc ps hs)

------------------------------------------------------------------------
-- Every point lies above an edge of the chain

private
  orient-end : ∀ p q → orient p q p ≡ 0ℚ
  orient-end (p₁ , p₂) (q₁ , q₂) = lem p₁ p₂ q₁ q₂
    where
    lem : ∀ p₁ p₂ q₁ q₂ → (q₁ - p₁) * (p₂ - p₂) - (q₂ - p₂) * (p₁ - p₁) ≡ 0ℚ
    lem = solve-∀

  ap-head : ∀ {x xs} → AllPairs _≺_ (x ∷ xs) → All (x ≺_) xs
  ap-head (h ∷ _) = h

-- z in the slab of p→a and left of it stays above the chain after p is
-- pushed on a ∷ s.
slab-push : ∀ p a s z → All (p ≺_) (a ∷ s) → AllPairs _≺_ (a ∷ s) →
  p ⪯ z → z ⪯ a → 0ℚ ≤ orient p a z → Above (push p (a ∷ s)) z
slab-push p a [] z hp hs pz za f = inj₁ (All.head hp , pz , za , f)
slab-push p a (c ∷ s) z hp hs pz za f with 0ℚ Q.<? orient p a c
... | yes _ = inj₁ (All.head hp , pz , za , f)
... | no ¬h = slab-push p c s z (all-tail hp) (ap-tail hs) pz (inj₁ (⪯-≺ za (All.head (ap-head hs))))
  (pop₂ (All.head hp) (All.head (ap-head hs)) pz za f (Q.≮⇒≥ ¬h))

above-pb : ∀ p b T z → All (p ≺_) (b ∷ T) → AllPairs _≺_ (b ∷ T) → Above (b ∷ T) z → Above (pb p b T) z
above-pb p b [] z _ _ h = inj₂ h
above-pb p b T@(a ∷ s) z hp hs h with 0ℚ Q.<? orient p b a
... | yes _ = inj₂ h
... | no ¬t with h
...   | inj₂ h′ = above-pb p a s z (all-tail hp) (ap-tail hs) h′
...   | inj₁ (_ , bz , za , g) = slab-push p a s z (all-tail hp) (ap-tail hs)
          (inj₁ (≺-⪯ (All.head hp) bz)) za
          (pop₁ (All.head hp) (All.head (ap-head hs)) bz za g (Q.≮⇒≥ ¬t))

above-push : ∀ p S z → All (p ≺_) S → AllPairs _≺_ S → Above S z → Above (push p S) z
above-push p [] z _ _ ()
above-push p (b ∷ T) z hp hs h = above-pb p b T z hp hs h

above-head′ : ∀ p S′ → AllPairs _≺_ (p ∷ S′) → Above (p ∷ S′) p
above-head′ p [] _ = refl
above-head′ p (b ∷ s) (h ∷ _) = inj₁ (All.head h , inj₂ refl , inj₁ (All.head h) , Q.≤-reflexive (sym (orient-end p b)))

above-head : ∀ p S → All (p ≺_) S → AllPairs _≺_ S → Above (push p S) p
above-head p S hp hs = subst (λ L → Above L p) (sym (proj₂ (push-head p S)))
  (above-head′ p (proj₁ (push-head p S)) (subst (AllPairs _≺_) (proj₂ (push-head p S)) (push-asc p S hp hs)))

build-above : ∀ ps → AllPairs _≺_ ps → ∀ {z} → z ∈ ps → Above (build ps) z
build-above (p ∷ ps) (hp ∷ hs) (here refl) = above-head p (build ps) (all-build ps hp) (build-asc ps hs)
build-above (p ∷ ps) (hp ∷ hs) (there m) =
  above-push p (build ps) _ (all-build ps hp) (build-asc ps hs) (build-above ps hs m)

-- Either z is a chain point, or z lies in the slab of a chain edge a→b, a ≺ b.
above-mem : ∀ C z → Above C z →
  z ∈ C ⊎ ∃ λ a → ∃ λ b → a ∈ C × b ∈ C × a ≺ b × a ⪯ z × z ⪯ b × 0ℚ ≤ orient a b z
above-mem [] z ()
above-mem (a ∷ []) z refl = inj₁ (here refl)
above-mem (a ∷ b ∷ s) z (inj₁ (ab , az , zb , f)) = inj₂ (a , b , here refl , there (here refl) , ab , az , zb , f)
above-mem (a ∷ b ∷ s) z (inj₂ h) with above-mem (b ∷ s) z h
... | inj₁ m = inj₁ (there m)
... | inj₂ (u , v , um , vm , r) = inj₂ (u , v , there um , there vm , r)
