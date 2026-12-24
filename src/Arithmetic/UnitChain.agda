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
