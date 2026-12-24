{-# OPTIONS --safe --without-K #-}
-- Total variation of the chain of projections of sorted unit vectors.
--
-- Let a₁,…,a_m be unit vectors of the closed upper half plane (`Upper`), sorted by angle
-- (⟨aⱼ × aₖ ≥ 0⟩ for j before k), and a_{m+1} = −a₁. For every member a = a_i of the list
--
--   Σⱼ |⟨a_{j+1} − aⱼ, a⟩| = 2.                                        (chain-variation)
--
-- Reason: s_j = ⟨a_j,a⟩ rises from s₁ to s_i = 1 and then falls to s_{m+1} = −s₁
-- (Arithmetic.UnitChord.chord-sign⁺/⁻ for the steps, `closing` for the last step), so the
-- variation telescopes to (1 − s₁) + (1 + s₁).  Over the circle, this is Cauchy–Crofton for
-- the inscribed 2m-gon with vertices ±aⱼ.  It holds in every ordered domain: no angles,
-- division or square roots are involved.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedOperations using (standard; Operations; module Laws)
module Arithmetic.UnitChain (K : OrderedDomain) where

open OrderedDomain K
open Lemmas K hiding (_<_)
open Operations (standard K) using (_<_)
open S using (solve; _:+_; _:*_; :-_; _:=_; con)
open import Arithmetic.UnitChord K
import Arithmetic.ChainSpreadOver K (standard K) as C
import Arithmetic.ProjectionChainOver K (standard K) as P
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-∃++)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)
private module Q = Laws K (standard K)

-- Unit vector in the upper half plane.
Good : V → Set
Good z = Unit z × P.Upper z

-- p is before q in the counterclockwise order.
Before : V → V → Set
Before p q = 0# ≤ crossV p q

------------------------------------------------------------------------
-- Small facts

private
  pos⇒nz : ∀ {x} → 0# < x → x ≡ 0# → ⊥
  pos⇒nz {x} h e = Q.<⇒≱ h (≤-reflexive e)

  pos-neg : ∀ {x} → 0# < x → 0# < - x → ⊥
  pos-neg {x} h g = Q.<⇒≱ h (≤0 (Q.<⇒≤ g))

  neg-zero : ∀ {x} → - x ≡ 0# → x ≡ 0#
  neg-zero {x} e = trans (sym (Q.neg-involutive x)) (trans (cong -_ e) Q.-0≡0)

upper-not-neg : ∀ {p q} → P.Upper p → P.Upper q → q ≡ negV p → ⊥
upper-not-neg {p₁ , p₂} {q₁ , q₂} (inj₁ h) (inj₁ g) e = pos-neg h (subst (0# <_) (cong proj₂ e) g)
upper-not-neg {p₁ , p₂} {q₁ , q₂} (inj₁ h) (inj₂ (z , _)) e = pos⇒nz h (neg-zero (trans (sym (cong proj₂ e)) z))
upper-not-neg {p₁ , p₂} {q₁ , q₂} (inj₂ (z , _)) (inj₁ g) e = pos⇒nz g (trans (cong proj₂ e) (trans (cong -_ z) Q.-0≡0))
upper-not-neg {p₁ , p₂} {q₁ , q₂} (inj₂ (_ , h)) (inj₂ (_ , g)) e = pos-neg h (subst (0# <_) (cong proj₁ e) g)

dot-sub : ∀ q p a → dotV (subV q p) a ≡ dotV q a + - dotV p a
dot-sub (q₁ , q₂) (p₁ , p₂) (a₁ , a₂) =
  solve 6 (λ q₁ q₂ p₁ p₂ a₁ a₂ → ((q₁ :+ :- p₁) :* a₁ :+ (q₂ :+ :- p₂) :* a₂) :=
    ((q₁ :* a₁ :+ q₂ :* a₂) :+ :- (p₁ :* a₁ :+ p₂ :* a₂))) refl q₁ q₂ p₁ p₂ a₁ a₂

cross-neg : ∀ p a → crossV (negV p) a ≡ - crossV p a
cross-neg (p₁ , p₂) (a₁ , a₂) = solve 4 (λ p₁ p₂ a₁ a₂ → ((:- p₁) :* a₂ :+ :- ((:- p₂) :* a₁)) := (:- (p₁ :* a₂ :+ :- (p₂ :* a₁)))) refl p₁ p₂ a₁ a₂

cross-flip : ∀ p q → crossV q p ≡ - crossV p q
cross-flip (p₁ , p₂) (q₁ , q₂) = solve 4 (λ p₁ p₂ q₁ q₂ → (q₁ :* p₂ :+ :- (q₂ :* p₁)) := (:- (p₁ :* q₂ :+ :- (p₂ :* q₁)))) refl p₁ p₂ q₁ q₂

unit-neg : ∀ {p} → Unit p → Unit (negV p)
unit-neg {p₁ , p₂} u = trans (solve 2 (λ x y → ((:- x) :* (:- x) :+ (:- y) :* (:- y)) := (x :* x :+ y :* y)) refl p₁ p₂) u

cross-self : ∀ p → crossV p p ≡ 0#
cross-self (p₁ , p₂) = solve 2 (λ x y → (x :* y :+ :- (y :* x)) := con (+ 0)) refl p₁ p₂

0≤1 : 0# ≤ 1#
0≤1 = ≤-trans (square≥0 1#) (≤-reflexive (solve 0 (con (+ 1) :* con (+ 1) := con (+ 1)) refl))

------------------------------------------------------------------------
-- Colinear unit vectors of the upper half plane agree

colinear-dot : ∀ {h a} → Good h → Good a → crossV h a ≡ 0# → 0# ≤ dotV h a
colinear-dot {h@(h₁ , h₂)} {a@(a₁ , a₂)} (uh , Uh) (ua , Ua) c0 with ≤-total 0# (dotV h a)
... | inj₁ ok = ok
... | inj₂ _ with no-zero-divisors {dotV h a + - 1#} {dotV h a + 1#} fac
  where
  lagr : dotV h a * dotV h a + crossV h a * crossV h a ≡ dotV h h * dotV a a
  lagr = solve 4 (λ h₁ h₂ a₁ a₂ → ((h₁ :* a₁ :+ h₂ :* a₂) :* (h₁ :* a₁ :+ h₂ :* a₂) :+ (h₁ :* a₂ :+ :- (h₂ :* a₁)) :* (h₁ :* a₂ :+ :- (h₂ :* a₁))) :=
                   ((h₁ :* h₁ :+ h₂ :* h₂) :* (a₁ :* a₁ :+ a₂ :* a₂))) refl h₁ h₂ a₁ a₂
  sq1 : dotV h a * dotV h a ≡ 1#
  sq1 = trans (sym (trans (cong (λ t → dotV h a * dotV h a + t) (trans (cong (λ t → t * t) c0) (*-zeroˡ 0#))) (+-identityʳ _)))
        (trans lagr (trans (cong₂ _*_ uh ua) (solve 0 (con (+ 1) :* con (+ 1) := con (+ 1)) refl)))
  fac : (dotV h a + - 1#) * (dotV h a + 1#) ≡ 0#
  fac = trans (solve 2 (λ d o → ((d :+ :- o) :* (d :+ o)) := (d :* d :+ :- (o :* o))) refl (dotV h a) 1#)
          (trans (cong (λ t → t + - (1# * 1#)) sq1) (trans (cong (λ t → 1# + - t) (solve 0 (con (+ 1) :* con (+ 1) := con (+ 1)) refl)) (+-inverseʳ 1#)))
... | inj₁ m1 = ≤-trans 0≤1 (≤-reflexive (sym (trans (solve 2 (λ d o → d := ((d :+ :- o) :+ o)) refl (dotV h a) 1#) (trans (cong (λ t → t + 1#) m1) (+-identityˡ 1#)))))
... | inj₂ p1 = ⊥-elim (k≢0 {h} {a} uh ua (λ e → upper-not-neg Uh Ua e) (trans (cong (λ t → 1# + t) (sum0⇒neg′ p1)) (+-inverseʳ 1#)))
  where sum0⇒neg′ : dotV h a + 1# ≡ 0# → dotV h a ≡ - 1#
        sum0⇒neg′ e = trans (solve 2 (λ d o → d := ((d :+ o) :+ :- o)) refl (dotV h a) 1#) (trans (cong (_+ - 1#) e) (+-identityˡ (- 1#)))

------------------------------------------------------------------------
-- Increments ⟨q − p, a⟩ along a path

incs : V → V → List V → List Carrier
incs a p [] = []
incs a p (q ∷ qs) = dotV (subV q p) a ∷ incs a q qs

lastV : V → List V → V
lastV p [] = p
lastV p (q ∷ qs) = lastV q qs

sum-incs : ∀ a p qs → C.sumK (incs a p qs) ≡ dotV (lastV p qs) a + - dotV p a
sum-incs a p [] = sym (+-inverseʳ (dotV p a))
sum-incs a p (q ∷ qs) = trans (cong₂ _+_ (dot-sub q p a) (sum-incs a q qs))
  (solve 3 (λ x y z → ((x :+ :- y) :+ (z :+ :- x)) := (z :+ :- y)) refl (dotV q a) (dotV p a) (dotV (lastV q qs) a))

incs-++ : ∀ a p qs rs → incs a p (qs ++ rs) ≡ incs a p qs ++ incs a (lastV p qs) rs
incs-++ a p [] rs = refl
incs-++ a p (q ∷ qs) rs = cong (dotV (subV q p) a ∷_) (incs-++ a q qs rs)

lastV-snoc : ∀ p qs r → lastV p (qs ++ r ∷ []) ≡ r
lastV-snoc p [] r = refl
lastV-snoc p (q ∷ qs) r = lastV-snoc q qs r

------------------------------------------------------------------------
-- Rising and falling stretches

-- Before a: every step rises.
rise : ∀ a p qs → All Good (p ∷ qs) → AllPairs Before (p ∷ qs) → All (λ z → 0# ≤ crossV z a) (p ∷ qs) →
  All (0# ≤_) (incs a p qs)
rise a p [] _ _ _ = []
rise a p (q ∷ qs) (gp ∷ gq ∷ gqs) ((Rpq ∷ _) ∷ sorted) (cp ∷ cq ∷ cqs) =
  chord-sign⁺ (proj₁ gp) (proj₁ gq) (λ e → upper-not-neg (proj₂ gp) (proj₂ gq) e) Rpq
    (subst (0# ≤_) (sym (cross-add p q a)) (add⁺ cp cq))
  ∷ rise a q qs (gq ∷ gqs) sorted (cq ∷ cqs)

-- After a: every step falls.
fall : ∀ a p qs → All Good (p ∷ qs) → AllPairs Before (p ∷ qs) → All (λ z → crossV z a ≤ 0#) (p ∷ qs) →
  All (_≤ 0#) (incs a p qs)
fall a p [] _ _ _ = []
fall a p (q ∷ qs) (gp ∷ gq ∷ gqs) ((Rpq ∷ _) ∷ sorted) (cp ∷ cq ∷ cqs) =
  chord-sign⁻ (proj₁ gp) (proj₁ gq) (λ e → upper-not-neg (proj₂ gp) (proj₂ gq) e) Rpq
    (subst (_≤ 0#) (sym (cross-add p q a)) (≤-trans (+-mono-≤ cp cq) (≤-reflexive (+-identityˡ 0#))))
  ∷ fall a q qs (gq ∷ gqs) sorted (cq ∷ cqs)

dot-neg : ∀ p a → dotV (negV p) a ≡ - dotV p a
dot-neg (p₁ , p₂) (a₁ , a₂) = solve 4 (λ p₁ p₂ a₁ a₂ → ((:- p₁) :* a₁ :+ (:- p₂) :* a₂) := (:- (p₁ :* a₁ :+ p₂ :* a₂))) refl p₁ p₂ a₁ a₂

cross-neg₂ : ∀ p q → crossV p (negV q) ≡ - crossV p q
cross-neg₂ (p₁ , p₂) (q₁ , q₂) = solve 4 (λ p₁ p₂ q₁ q₂ → (p₁ :* (:- q₂) :+ :- (p₂ :* (:- q₁))) := (:- (p₁ :* q₂ :+ :- (p₂ :* q₁)))) refl p₁ p₂ q₁ q₂

neg-inj : ∀ {p q : V} → negV p ≡ negV q → p ≡ q
neg-inj {p₁ , p₂} {q₁ , q₂} e = cong₂ _,_ (trans (sym (Q.neg-involutive p₁)) (trans (cong -_ (cong proj₁ e)) (Q.neg-involutive q₁)))
                                         (trans (sym (Q.neg-involutive p₂)) (trans (cong -_ (cong proj₂ e)) (Q.neg-involutive q₂)))

veq? : ∀ (x y : V) → (x ≡ y) ⊎ (x ≢ y)
veq? (x₁ , x₂) (y₁ , y₂) with x₁ ≟ y₁ | x₂ ≟ y₂
... | yes a | yes b = inj₁ (cong₂ _,_ a b)
... | no a | _ = inj₂ (λ e → a (cong proj₁ e))
... | _ | no b = inj₂ (λ e → b (cong proj₂ e))

-- Closing step from the last vector l to −h, with h first and a between h and l.
closing : ∀ {h l a : V} → Good h → Good l → Good a → Before h l → 0# ≤ crossV h a → crossV l a ≤ 0# →
  dotV (subV (negV h) l) a ≤ 0#
closing {h} {l} {a} gh gl ga Rhl ha la with veq? h l
... | inj₁ hl = subst (λ z → dotV (subV (negV h) z) a ≤ 0#) hl
      (≤-trans (≤-reflexive (trans (dot-sub (negV h) h a) (cong (_+ - dotV h a) (dot-neg h a)))) (≤-trans (+-mono-≤ (Q.nonneg-neg d) (Q.nonneg-neg d)) (≤-reflexive (+-identityˡ 0#))))
  where
  c0 : crossV h a ≡ 0#
  c0 = ≤-antisym (subst (λ z → crossV z a ≤ 0#) (sym hl) la) ha
  d : 0# ≤ dotV h a
  d = colinear-dot gh ga c0
... | inj₂ hl = chord-sign⁻ (proj₁ gl) (unit-neg (proj₁ gh)) (λ e → hl (neg-inj e)) {a}
      (subst (0# ≤_) (sym (trans (cross-neg₂ l h) (trans (cong -_ (cross-flip h l)) (Q.neg-involutive _)))) Rhl)
      (subst (_≤ 0#) (sym (trans (cross-add l (negV h) a) (cong (λ t → crossV l a + t) (cross-neg h a))))
        (≤-trans (+-mono-≤ la (Q.nonneg-neg ha)) (≤-reflexive (+-identityˡ 0#))))

------------------------------------------------------------------------
-- Lists

private
  all-pre : ∀ {P : V → Set} xs y zs → All P (xs ++ y ∷ zs) → All P (xs ++ y ∷ [])
  all-pre [] y zs (py ∷ _) = py ∷ []
  all-pre (x ∷ xs) y zs (px ∷ pxs) = px ∷ all-pre xs y zs pxs

  all-post : ∀ {P : V → Set} xs y zs → All P (xs ++ y ∷ zs) → All P (y ∷ zs)
  all-post [] y zs p = p
  all-post (x ∷ xs) y zs (_ ∷ pxs) = all-post xs y zs pxs

  all-before : ∀ {R : V → V → Set} xs y zs → AllPairs R (xs ++ y ∷ zs) → All (λ x → R x y) xs
  all-before [] y zs _ = []
  all-before (x ∷ xs) y zs (px ∷ pxs) =
    All.lookup px (∈-++⁺ʳ xs (here refl)) ∷ all-before xs y zs pxs
    where open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)

  pairs-pre : ∀ {R : V → V → Set} xs y zs → AllPairs R (xs ++ y ∷ zs) → AllPairs R (xs ++ y ∷ [])
  pairs-pre [] y zs _ = [] ∷ []
  pairs-pre (x ∷ xs) y zs (px ∷ pxs) = all-pre xs y zs px ∷ pairs-pre xs y zs pxs

  pairs-post : ∀ {R : V → V → Set} xs y zs → AllPairs R (xs ++ y ∷ zs) → AllPairs R (y ∷ zs)
  pairs-post [] y zs p = p
  pairs-post (x ∷ xs) y zs (_ ∷ pxs) = pairs-post xs y zs pxs

  lastV-∈ : ∀ p qs → lastV p qs ∈ (p ∷ qs)
  lastV-∈ p [] = here refl
  lastV-∈ p (q ∷ qs) = there (lastV-∈ q qs)

  after-all : ∀ {a zs} → AllPairs Before (a ∷ zs) → All (λ z → crossV z a ≤ 0#) (a ∷ zs)
  after-all {a} (pa ∷ _) = ≤-reflexive (cross-self a) ∷ All.map (λ {z} r → ≤-trans (≤-reflexive (cross-flip a z)) (Q.nonneg-neg r)) pa

-- Steps after a, including the closing step to −h, fall.
post : ∀ a h zs → Good h → Good a → All Good zs → AllPairs Before (a ∷ zs) → All (λ z → 0# ≤ crossV h z) (a ∷ zs) →
  All (_≤ 0#) (incs a a (zs ++ negV h ∷ []))
post a h zs gh ga gzs sorted bh =
  subst (All (_≤ 0#)) (sym (incs-++ a a zs (negV h ∷ [])))
    (++⁺ (fall a a zs (ga ∷ gzs) sorted aft)
         (closing gh (All.lookup (ga ∷ gzs) lm) ga (All.lookup bh lm) (All.head bh) (All.lookup aft lm) ∷ []))
  where
  aft = after-all sorted
  lm = lastV-∈ a zs

------------------------------------------------------------------------
-- Total variation

chain-variation : ∀ h rest a → a ∈ (h ∷ rest) → Good a → All Good (h ∷ rest) → AllPairs Before (h ∷ rest) →
  C.absSum (incs a h (rest ++ negV h ∷ [])) ≡ 1# + 1#
chain-variation h rest .h (here refl) ga (gh ∷ grest) (bh ∷ sorted) =
  trans (C.absSum-nonPos (post h h rest gh ga grest (bh ∷ sorted) (≤-reflexive (sym (cross-self h)) ∷ bh)))
    (trans (cong -_ (sum-incs h h (rest ++ negV h ∷ [])))
      (trans (cong (λ t → - (t + - dotV h h)) (trans (cong (λ z → dotV z h) (lastV-snoc h rest (negV h))) (trans (dot-neg h h) (cong -_ (proj₁ ga)))))
        (trans (cong (λ t → - (- 1# + - t)) (proj₁ ga)) (solve 0 (:- ((:- con (+ 1)) :+ :- con (+ 1)) := (con (+ 1) :+ con (+ 1))) refl))))
chain-variation h rest a (there a∈) ga gall@(gh ∷ grest) sorted@(bh ∷ srest) with ∈-∃++ a∈
... | ys , zs , refl =
  trans (cong (λ l → C.absSum (incs a h l)) eqpath)
  (trans (cong C.absSum (incs-++ a h A B))
  (trans (C.absSum-++ (incs a h A) (incs a (lastV h A) B))
  (trans (cong₂ _+_ (trans (C.absSum-nonNeg pre) (sum-incs a h A)) (trans (C.absSum-nonPos (subst (λ l → All (_≤ 0#) (incs a l B)) (sym lA) pst)) (cong -_ (sum-incs a (lastV h A) B))))
         arith)))
  where
  A = ys ++ a ∷ []
  B = zs ++ negV h ∷ []
  eqpath : (ys ++ a ∷ zs) ++ negV h ∷ [] ≡ A ++ B
  eqpath = trans (++-assoc ys (a ∷ zs) (negV h ∷ [])) (sym (++-assoc ys (a ∷ []) B))
  lA : lastV h A ≡ a
  lA = lastV-snoc h ys a
  pre : All (0# ≤_) (incs a h A)
  pre = rise a h A (all-pre (h ∷ ys) a zs gall) (pairs-pre (h ∷ ys) a zs sorted)
        (++⁺ (all-before (h ∷ ys) a zs sorted) (≤-reflexive (sym (cross-self a)) ∷ []))
  pst : All (_≤ 0#) (incs a a B)
  pst = post a h zs gh ga (All.tail (all-post ys a zs grest)) (pairs-post (h ∷ ys) a zs sorted) (all-post ys a zs bh)
  lB : lastV a B ≡ negV h
  lB = lastV-snoc a zs (negV h)
  arith : (dotV (lastV h A) a + - dotV h a) + - (dotV (lastV (lastV h A) B) a + - dotV (lastV h A) a) ≡ 1# + 1#
  arith rewrite lA | lB =
    trans (cong₂ (λ x y → (x + - dotV h a) + - (y + - x)) (proj₁ ga) (dot-neg h a))
      (solve 1 (λ s → ((con (+ 1) :+ :- s) :+ :- ((:- s) :+ :- con (+ 1))) := (con (+ 1) :+ con (+ 1))) refl (dotV h a))
