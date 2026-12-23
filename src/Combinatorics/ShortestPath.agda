{-# OPTIONS --safe --without-K #-}
-- Breadth-first search with a certificate in a finite decidable digraph on `Fin n`.
--
-- `Reach k x` : x is reached from a source by a walk of at most k arcs.  The search yields
--   `found`   a sink t first reached at level k, with a walk vtx 0 … vtx k = t in which
--             `vtx i` is first reached at level i (so the walk has no shortcut), or
--   `closed`  a level k that contains no sink and is closed under arcs.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Nullary using (Dec)
module Combinatorics.ShortestPath {n : ℕ}
  (Arc : Fin n → Fin n → Set) (Arc? : ∀ u v → Dec (Arc u v))
  (Src Snk : Fin n → Set) (Src? : ∀ x → Dec (Src x)) (Snk? : ∀ x → Dec (Snk x)) where

open import Data.Nat.Base using (zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; +-suc; m≤n⇒m≤1+n; _≟_; suc-injective; <-irrefl; +-identityʳ; n<1+n; <-trans; <-cmp)
open import Data.Fin.Properties using (any?)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂; ∃)
open import Data.Product.Relation.Unary.All using ()
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Nullary.Decidable using (does; _×?_; _⊎?_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Combinatorics.FinSet

Reach : ℕ → Fin n → Set
Reach zero x = Src x
Reach (suc k) x = Reach k x ⊎ Σ (Fin n) λ u → Reach k u × Arc u x

Reach? : ∀ k x → Dec (Reach k x)
Reach? zero x = Src? x
Reach? (suc k) x = Reach? k x ⊎? any? (λ u → Reach? k u ×? Arc? u x)

reach-suc : ∀ k {x} → Reach k x → Reach (suc k) x
reach-suc k = inj₁

reach-≤ : ∀ {i j} x → i ≤ j → Reach i x → Reach j x
reach-≤ {zero} {zero} x z≤n r = r
reach-≤ {zero} {suc j} x z≤n r = reach-suc j (reach-≤ {zero} {j} x z≤n r)
reach-≤ {suc i} {suc j} x (s≤s h) (inj₁ r) = inj₁ (reach-≤ x h r)
reach-≤ {suc i} {suc j} x (s≤s h) (inj₂ (u , ru , a)) = inj₂ (u , reach-≤ u h ru , a)

-- The level masks.
R : ℕ → Mask n
R k x = does (Reach? k x)

R-true : ∀ k x → R k x ≡ true → Reach k x
R-true k x e with Reach? k x
... | yes p = p
R-true k x () | no _

R-⇐ : ∀ k x → Reach k x → R k x ≡ true
R-⇐ k x p with Reach? k x
... | yes _ = refl
... | no np = ⊥-elim (np p)

R-false : ∀ k x → ¬ Reach k x → R k x ≡ false
R-false k x np with Reach? k x
... | yes p = ⊥-elim (np p)
... | no _ = refl

R-⊆ : ∀ k → R k ⊆ R (suc k)
R-⊆ k x p = R-⇐ (suc k) x (reach-suc k (R-true k x p))

cnt-R≤n : ∀ k → cnt (R k) ≤ n
cnt-R≤n k = subst (cnt (R k) ≤_) (cnt-true' n) (cnt-mono {A = R k} {B = λ _ → true} (λ x _ → refl))
  where
  open import Combinatorics.FinCount using (cnt-true)
  cnt-true' : ∀ m → cnt {m} (λ _ → true) ≡ m
  cnt-true' = cnt-true

------------------------------------------------------------------------
-- Search

NoSink : ℕ → Set
NoSink k = ∀ s → Snk s → ¬ Reach k s

Closed : ℕ → Set
Closed k = ∀ u v → Reach k u → Arc u v → Reach k v

data Result : Set where
  found : ∀ k t → Snk t → Reach k t → (∀ j → j < k → NoSink j) → Result
  closed : ∀ k → NoSink k → Closed k → Result

-- Decide whether level k contains a sink.
sink? : ∀ k → Dec (Σ (Fin n) λ s → Snk s × Reach k s)
sink? k = any? (λ s → Snk? s ×? Reach? k s)

search : ∀ f k → k ≤ cnt (R k) → n ≤ k + f → (∀ j → j < k → NoSink j) → Result
search f k inv fuel acc with sink? k
... | yes (s , sn , r) = found k s sn r acc
... | no nos with any? (λ x → Reach? (suc k) x ×? ¬? (Reach? k x))
... | no stable = closed k (λ s sn r → nos (s , sn , r)) cl
  where
  cl : Closed k
  cl u v ru a with Reach? k v
  ... | yes rv = rv
  ... | no nrv = ⊥-elim (stable (v , inj₂ (u , ru , a) , nrv))
... | yes (x , rx , nrx) = go f fuel
  where
  inv' : suc k ≤ cnt (R (suc k))
  inv' = ≤-trans (s≤s inv) (cnt-strict (R-⊆ k) x (R-⇐ (suc k) x rx) (R-false k x nrx))
  acc' : ∀ j → j < suc k → NoSink j
  acc' j (s≤s h) with j ≟ k
  ... | yes refl = λ s sn r → nos (s , sn , r)
  ... | no ne = acc j (lt h ne)
    where lt : ∀ {j k} → j ≤ k → ¬ (j ≡ k) → j < k
          lt {zero} {zero} z≤n ne = ⊥-elim (ne refl)
          lt {zero} {suc k} z≤n ne = s≤s z≤n
          lt {suc j} {suc k} (s≤s h) ne = s≤s (lt h (λ e → ne (cong suc e)))
  go : ∀ f → n ≤ k + f → Result
  go zero fl = ⊥-elim (<-irrefl refl (≤-trans (≤-trans inv' (cnt-R≤n (suc k))) (subst (n ≤_) (+-identityʳ k) fl)))
  go (suc f') fl = search f' (suc k) inv' (subst (n ≤_) (+-suc k f') fl) acc'

start : Result
start = search n 0 z≤n ≤-refl (λ j ())

------------------------------------------------------------------------
-- Walks of exact levels

Lev : ℕ → Fin n → Set
Lev j v = Reach j v × (∀ i → i < j → ¬ Reach i v)

record Walk (j : ℕ) (v : Fin n) : Set where
  field
    vtx : ℕ → Fin n
    at : vtx j ≡ v
    src0 : Src (vtx 0)
    arcs : ∀ i → suc i ≤ j → Arc (vtx i) (vtx (suc i))
    lev : ∀ i → i ≤ j → Lev i (vtx i)

eqN? : ∀ a b → (a ≡ b) ⊎ ¬ (a ≡ b)
eqN? a b with a ≟ b
... | yes e = inj₁ e
... | no ne = inj₂ ne

upN : (ℕ → Fin n) → ℕ → Fin n → ℕ → Fin n
upN f j v i with i ≟ j
... | yes _ = v
... | no _ = f i

upN-self : ∀ f j v → upN f j v j ≡ v
upN-self f j v with j ≟ j
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

upN-other : ∀ f j v i → ¬ (i ≡ j) → upN f j v i ≡ f i
upN-other f j v i ne with i ≟ j
... | yes e = ⊥-elim (ne e)
... | no _ = refl

back : ∀ j v → Lev j v → Walk j v
back zero v (r , _) = record
  { vtx = λ _ → v ; at = refl ; src0 = r ; arcs = λ i () ; lev = λ { zero z≤n → r , (λ i ()) } }
back (suc j) v (inj₁ r , nr) = ⊥-elim (nr j ≤-refl r)
back (suc j) v (inj₂ (u , ru , a) , nr) = record
  { vtx = vtx' ; at = upN-self W.vtx (suc j) v ; src0 = src0' ; arcs = arcs' ; lev = lev' }
  where
  levu : Lev j u
  levu = ru , λ i i<j ri → nr j ≤-refl (reach-≤ v i<j (inj₂ (u , ri , a)))
  module W = Walk (back j u levu)
  vtx' : ℕ → Fin n
  vtx' = upN W.vtx (suc j) v
  ne0 : ∀ {i} → i ≤ j → ¬ (i ≡ suc j)
  ne0 {i} h e = <-irrefl refl (subst (_≤ j) e h)
  src0' : Src (vtx' 0)
  src0' = subst Src (sym (upN-other W.vtx (suc j) v 0 (λ ()))) W.src0
  n≢suc : ¬ (j ≡ suc j)
  n≢suc e = <-irrefl e (n<1+n j)
  le-neq : ∀ {i j} → i ≤ j → ¬ (i ≡ j) → suc i ≤ j
  le-neq {zero} {zero} z≤n ne = ⊥-elim (ne refl)
  le-neq {zero} {suc j} z≤n ne = s≤s z≤n
  le-neq {suc i} {suc j} (s≤s h) ne = s≤s (le-neq h (λ e → ne (cong suc e)))
  pred-ne : ∀ {i j} → i ≤ suc j → ¬ (i ≡ suc j) → i ≤ j
  pred-ne {zero} _ _ = z≤n
  pred-ne {suc i} {zero} (s≤s z≤n) ne = ⊥-elim (ne refl)
  pred-ne {suc i} {suc j} (s≤s h) ne = s≤s (pred-ne h (λ e → ne (cong suc e)))
  arcs' : ∀ i → suc i ≤ suc j → Arc (vtx' i) (vtx' (suc i))
  arcs' i (s≤s h) with eqN? i j
  ... | inj₁ refl = subst₂ Arc (sym (trans (upN-other W.vtx (suc i) v i n≢suc) W.at)) (sym (upN-self W.vtx (suc i) v)) a
  ... | inj₂ ne = subst₂ Arc (sym (upN-other W.vtx (suc j) v i (ne0 h))) (sym (upN-other W.vtx (suc j) v (suc i) (λ e → ne (suc-injective e))))
                  (W.arcs i (le-neq h ne))
  lev' : ∀ i → i ≤ suc j → Lev i (vtx' i)
  lev' i h with eqN? i (suc j)
  ... | inj₁ refl = subst (Lev (suc j)) (sym (upN-self W.vtx (suc j) v)) (inj₂ (u , ru , a) , nr)
  ... | inj₂ ne = subst (Lev i) (sym (upN-other W.vtx (suc j) v i ne)) (W.lev i (pred-ne h ne))

------------------------------------------------------------------------
-- Properties of a shortest walk

module Shortest {k t} (W : Walk k t) (acc : ∀ j → j < k → NoSink j) where
  open Walk W

  -- No arc skips ahead along the walk.
  no-shortcut : ∀ a b → suc (suc a) ≤ b → b ≤ k → ¬ Arc (vtx a) (vtx b)
  no-shortcut a b ab bk arc = proj₂ (lev b bk) (suc a) ab (inj₂ (vtx a , proj₁ (lev a (≤-trans (n≤1+n a) (≤-trans (n≤1+n (suc a)) (≤-trans ab bk)))) , arc))

  not-src : ∀ j → 0 < j → j ≤ k → ¬ Src (vtx j)
  not-src j pos jk s = proj₂ (lev j jk) 0 pos s

  not-sink : ∀ j → j < k → ¬ Snk (vtx j)
  not-sink j jk sn = acc j jk (vtx j) sn (proj₁ (lev j (≤-trans (n≤1+n j) jk)))

  inj : ∀ a b → a ≤ k → b ≤ k → vtx a ≡ vtx b → a ≡ b
  inj a b ak bk e with <-cmp a b
  ... | tri< lt _ _ = ⊥-elim (proj₂ (lev b bk) a lt (subst (Reach a) e (proj₁ (lev a ak))))
  ... | tri≈ _ eq _ = eq
  ... | tri> _ _ gt = ⊥-elim (proj₂ (lev a ak) b gt (subst (Reach b) (sym e) (proj₁ (lev b bk))))
