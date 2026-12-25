{-# OPTIONS --safe --without-K #-}
-- Sites with repetitions: `orderOn m` of a list is the duplicate expansion of `orderOn m` of its
-- deduplication.
--
-- `dedupSites` keeps the first occurrence of every site (Data.List.Base.deduplicate). `adjDedup` merges
-- adjacent equal sites. Fix a key ⟨m,·⟩ that is injective on the sites (`Inj m sites`).
--
-- Theorem `orderOn-dedup`.  adjDedup (orderOn m sites) ≡ orderOn m (dedupSites sites).
--
-- Proof. Both sides are lists of the same members that are strictly increasing for ⟨m,·⟩:
--  * the left side because a sorted list has ⟨m,a⟩ ≤ ⟨m,b⟩ for a before b, merging equal neighbours removes
--    the equal keys, and injectivity turns distinct sites into distinct keys (`adjDedup-strict`);
--  * the right side because `orderOn m` is a sorted permutation of the duplicate-free list
--    `dedupSites sites` (Arithmetic.CroftonOrderOn).
-- Two strictly increasing lists with the same members are equal (`strict-unique`).
module Arithmetic.CroftonDedupOrder where

open import Arithmetic.CroftonOrderOn using (orderOn-↭; orderOn-sorted)
open import Arithmetic.CroftonSectors using (orderOn)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; deduplicate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-deduplicate⁻; ∈-deduplicate⁺)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭⇒↭ₛ; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PS
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.DecPropositional.Properties using (deduplicate-!)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (≡-dec)
open import Data.Rational.Base using (ℚ; _≤_; _<_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; setoid)
open import Relation.Binary.Definitions using (DecidableEquality; Tri; tri<; tri≈; tri>)
open import Relation.Nullary.Decidable using (Dec; yes; no)

_≟v_ : DecidableEquality Vec
_≟v_ = ≡-dec Q._≟_ Q._≟_

-- Keep the first occurrence of every site.
dedupSites : List Vec → List Vec
dedupSites = deduplicate _≟v_

-- Merge adjacent equal sites.
keep : ∀ {p q : Vec} → Dec (p ≡ q) → Vec → List Vec → List Vec
keep (yes _) p r = r
keep (no _)  p r = p ∷ r

adjDedup : List Vec → List Vec
adjDedup []           = []
adjDedup (p ∷ [])     = p ∷ []
adjDedup (p ∷ q ∷ ps) = keep (p ≟v q) p (adjDedup (q ∷ ps))

-- The key ⟨m,·⟩ is injective on the members of L.
Inj : Vec → List Vec → Set
Inj m L = ∀ {a b} → a ∈ L → b ∈ L → dot m a ≡ dot m b → a ≡ b

Sorted : Vec → List Vec → Set
Sorted m = AllPairs (λ a b → dot m a ≤ dot m b)

Strict : Vec → List Vec → Set
Strict m = AllPairs (λ a b → dot m a < dot m b)

-- adjDedup has the members of the list.
keep-∈⁻ : ∀ {x p q ps} (d : Dec (p ≡ q)) → (x ∈ adjDedup (q ∷ ps) → x ∈ q ∷ ps) →
  x ∈ keep d p (adjDedup (q ∷ ps)) → x ∈ p ∷ q ∷ ps
keep-∈⁻ (yes refl) ih h         = there (ih h)
keep-∈⁻ (no _)     ih (here e)  = here e
keep-∈⁻ (no _)     ih (there h) = there (ih h)

keep-∈⁺ : ∀ {x p q ps} (d : Dec (p ≡ q)) → (x ∈ q ∷ ps → x ∈ adjDedup (q ∷ ps)) →
  x ∈ p ∷ q ∷ ps → x ∈ keep d p (adjDedup (q ∷ ps))
keep-∈⁺ (yes refl) ih (here e)  = ih (here e)
keep-∈⁺ (yes refl) ih (there h) = ih h
keep-∈⁺ (no _)     ih (here e)  = here e
keep-∈⁺ (no _)     ih (there h) = there (ih h)

adjDedup-∈⁻ : ∀ {x} L → x ∈ adjDedup L → x ∈ L
adjDedup-∈⁻ []           ()
adjDedup-∈⁻ (p ∷ [])     h = h
adjDedup-∈⁻ (p ∷ q ∷ ps) h = keep-∈⁻ (p ≟v q) (adjDedup-∈⁻ (q ∷ ps)) h

adjDedup-∈⁺ : ∀ {x} L → x ∈ L → x ∈ adjDedup L
adjDedup-∈⁺ []           ()
adjDedup-∈⁺ (p ∷ [])     h = h
adjDedup-∈⁺ (p ∷ q ∷ ps) h = keep-∈⁺ (p ≟v q) (adjDedup-∈⁺ (q ∷ ps)) h

-- The first site survives merging.
private
  keep-head : ∀ {q s ps} (d : Dec (q ≡ s)) → Σ (List Vec) (λ r → adjDedup (s ∷ ps) ≡ s ∷ r) →
    Σ (List Vec) (λ r → keep d q (adjDedup (s ∷ ps)) ≡ q ∷ r)
  keep-head (yes refl) h = h
  keep-head (no _) _     = _ , refl

adjDedup-head : ∀ q ps → Σ (List Vec) (λ r → adjDedup (q ∷ ps) ≡ q ∷ r)
adjDedup-head q []        = [] , refl
adjDedup-head q (s ∷ ps)  = keep-head {q} {s} {ps} (q ≟v s) (adjDedup-head s ps)

-- A sorted list with injective key has strictly increasing keys after merging equal neighbours.
private
  lt3 : ∀ {a b c : ℚ} → a ≤ b → b ≤ c → a ≢ b → a < c
  lt3 {a} {b} {c} ab bc a≢b = Q.<-≤-trans (lt2 (Q.<-cmp a b)) bc
    where
    lt2 : Tri (a < b) (a ≡ b) (b < a) → a < b
    lt2 (tri< h _ _) = h
    lt2 (tri≈ _ e _) = ⊥-elim (a≢b e)
    lt2 (tri> _ _ h) = ⊥-elim (Q.<-irrefl refl (Q.<-≤-trans h ab))

  keep-strict : ∀ m p q ps (d : Dec (p ≡ q)) → Strict m (adjDedup (q ∷ ps)) →
    (p ≢ q → All (λ z → dot m p < dot m z) (adjDedup (q ∷ ps))) → Strict m (keep d p (adjDedup (q ∷ ps)))
  keep-strict m p q ps (yes _) s _ = s
  keep-strict m p q ps (no n)  s a = a n ∷ s

adjDedup-strict : ∀ m L → Sorted m L → Inj m L → Strict m (adjDedup L)
adjDedup-strict m []           _ _ = []
adjDedup-strict m (p ∷ [])     _ _ = [] ∷ []
adjDedup-strict m (p ∷ q ∷ ps) (ap ∷ sq@(aq ∷ _)) inj =
  keep-strict m p q ps (p ≟v q) (adjDedup-strict m (q ∷ ps) sq (λ a b → inj (there a) (there b)))
    (λ p≢q → All.tabulate (λ {z} z∈ → step p≢q (adjDedup-∈⁻ (q ∷ ps) z∈)))
  where
  qz : ∀ {z} → z ∈ q ∷ ps → dot m q ≤ dot m z
  qz (here refl) = Q.≤-refl
  qz (there h)   = All.lookup aq h
  step : ∀ {z} → p ≢ q → z ∈ q ∷ ps → dot m p < dot m z
  step p≢q z∈ = lt3 (All.lookup ap (here refl)) (qz z∈) (λ e → p≢q (inj (here refl) (there (here refl)) e))

∉[] : ∀ {x : Vec} → x ∈ [] → ⊥
∉[] ()

-- Strictly increasing lists with the same members are equal.
strict-unique : ∀ m {l₁ l₂} → Strict m l₁ → Strict m l₂ →
  (∀ x → x ∈ l₁ → x ∈ l₂) → (∀ x → x ∈ l₂ → x ∈ l₁) → l₁ ≡ l₂
strict-unique m {[]}     {[]}     _ _ _ _ = refl
strict-unique m {[]}     {y ∷ _}  _ _ _ f = ⊥-elim (∉[] (f y (here refl)))
strict-unique m {x ∷ _}  {[]}     _ _ f _ = ⊥-elim (∉[] (f x (here refl)))
strict-unique m {x ∷ xs} {y ∷ ys} (ax ∷ sx) (ay ∷ sy) f g = cong₂ _∷_ x≡y (strict-unique m sx sy f′ g′)
  where
  x≡y : x ≡ y
  x≡y with f x (here refl) | g y (here refl)
  ... | here e  | _        = e
  ... | there h | here e   = sym e
  ... | there h | there h′ = ⊥-elim (Q.<-asym (All.lookup ay h) (All.lookup ax h′))
  f′ : ∀ z → z ∈ xs → z ∈ ys
  f′ z h with f z (there h)
  ... | there h′ = h′
  ... | here e   = ⊥-elim (Q.<-irrefl refl (subst (λ w → dot m x < dot m w) (trans e (sym x≡y)) (All.lookup ax h)))
  g′ : ∀ z → z ∈ ys → z ∈ xs
  g′ z h with g z (there h)
  ... | there h′ = h′
  ... | here e   = ⊥-elim (Q.<-irrefl refl (subst (λ w → dot m y < dot m w) (trans e x≡y) (All.lookup ay h)))

private
  sorted-unique-strict : ∀ m L → Sorted m L → AllPairs _≢_ L → Inj m L → Strict m L
  sorted-unique-strict m []       _ _ _ = []
  sorted-unique-strict m (x ∷ xs) (a ∷ sa) (u ∷ su) inj =
    All.tabulate (λ {z} z∈ → lt3 (All.lookup a z∈) Q.≤-refl (λ e → All.lookup u z∈ (inj (here refl) (there z∈) e)))
    ∷ sorted-unique-strict m xs sa su (λ a b → inj (there a) (there b))

  ≢-resp-↭ : ∀ {l l′ : List Vec} → l ↭ l′ → AllPairs _≢_ l → AllPairs _≢_ l′
  ≢-resp-↭ p = PS.AllPairs-resp-↭ (setoid Vec) (λ n e → n (sym e))
    ((λ e n h → n (trans h (sym e))) , (λ e n h → n (trans e h))) (↭⇒↭ₛ p)

-- Theorem `orderOn-dedup`.
orderOn-dedup : ∀ m sites → Inj m sites → adjDedup (orderOn m sites) ≡ orderOn m (dedupSites sites)
orderOn-dedup m sites inj = strict-unique m lhs rhs fwd bwd
  where
  O  = orderOn m sites
  D  = dedupSites sites
  OD = orderOn m D
  injO : Inj m O
  injO a b e = inj (∈-resp-↭ (orderOn-↭ m sites) a) (∈-resp-↭ (orderOn-↭ m sites) b) e
  injOD : Inj m OD
  injOD a b e = inj (∈-deduplicate⁻ _≟v_ sites (∈-resp-↭ (orderOn-↭ m D) a))
                    (∈-deduplicate⁻ _≟v_ sites (∈-resp-↭ (orderOn-↭ m D) b)) e
  lhs : Strict m (adjDedup O)
  lhs = adjDedup-strict m O (orderOn-sorted m sites) injO
  rhs : Strict m OD
  rhs = sorted-unique-strict m OD (orderOn-sorted m D) (≢-resp-↭ (↭-sym (orderOn-↭ m D)) (deduplicate-! _≟v_ sites)) injOD
  fwd : ∀ x → x ∈ adjDedup O → x ∈ OD
  fwd x h = ∈-resp-↭ (↭-sym (orderOn-↭ m D)) (∈-deduplicate⁺ _≟v_ (∈-resp-↭ (orderOn-↭ m sites) (adjDedup-∈⁻ O h)))
  bwd : ∀ x → x ∈ OD → x ∈ adjDedup O
  bwd x h = adjDedup-∈⁺ O (∈-resp-↭ (↭-sym (orderOn-↭ m sites)) (∈-deduplicate⁻ _≟v_ sites (∈-resp-↭ (orderOn-↭ m D) h)))
