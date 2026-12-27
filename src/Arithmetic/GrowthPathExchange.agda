{-# OPTIONS --safe --without-K #-}
-- Swaps of growth paths are exchanges of consecutive entries.
--
-- Let t and u be growth paths of the shape ν, read as fillings (`Arithmetic.GrowthPathFilling.entry`).  `Exchange ν E E′` says
-- that E′ arises from E by exchanging the entry x in the box (r, c) with the entry x + 1 in the box (s, e), where r < s and
-- e < c: the entry in the upper right box is raised.
--
-- Results.
--   * `swap⇒exchange`:  if `Swap t u` (`Arithmetic.SYTConnect`), then t = u, or t is exchanged to u, or u to t.  The case t = u
--     occurs because `Swap` also admits two consecutive boxes of one row.
--   * `exchange⇒swap`:  if t is exchanged to u, then `Swap t u`.
--
-- Proof.  A swap of the last two boxes puts n − 1 and n − 2 into the ends of the rows k and k′; the end of the lower row lies
-- further left, because a corner row is longer than all rows below it.  A swap of earlier boxes keeps the last box.
module Arithmetic.GrowthPathExchange where

open import Data.Nat.Base as ℕ using (ℕ; suc; _<_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (_≟_; <-cmp)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.YoungDiagram
open import Arithmetic.SYTConnect using (Swap; swap-top; swap-under; Partition-≡; Corner-irrelevant; dec-comm; corner-dec)
open import Arithmetic.GrowthPathFilling

private variable
  a n m : ℕ

record Exchange (ν : Vec ℕ a) (E E′ : Filling a) : Set where
  field
    x        : ℕ
    r s      : Fin a
    c e      : ℕ
    above    : r Fin.< s
    leftward : e < c
    in-upper : c < lookup ν r
    in-lower : e < lookup ν s
    upper    : E r c ≡ x
    lower    : E s e ≡ suc x
    upper′   : E′ r c ≡ suc x
    lower′   : E′ s e ≡ x
    others   : ∀ {q j} → j < lookup ν q → ¬ (q ≡ r × j ≡ c) → ¬ (q ≡ s × j ≡ e) → E q j ≡ E′ q j

------------------------------------------------------------------------
-- The last two boxes

-- A corner row is longer than the rows below it.
corner-longer : ∀ {ν : Vec ℕ a} {k} → Decreasing ν → Corner ν k → ∀ {s} → k Fin.< s → lookup ν s < lookup ν k
corner-longer {ν = ν} {k} d c {s} lt = NP.≤-<-trans (subst (ℕ._≤ lookup (dec ν k) k) (dec-other ν (λ e → NP.<-irrefl (cong toℕ (sym e)) lt))
  (decreasing-lookup (dec-decr c d) lt)) (end-in c)

ends-leftward : ∀ {ν : Vec ℕ a} {k k′} → Decreasing ν → Corner ν k → Corner ν k′ → k Fin.< k′ → end ν k′ < end ν k
ends-leftward d c c′ lt = NP.≤-pred (subst₂ _<_ (dec-same c′) (dec-same c) (corner-longer d c lt))

-- Removing the end of one row keeps the ends of the others.
end-dec : ∀ (ν : Vec ℕ a) {k k′} → ¬ k ≡ k′ → end (dec ν k) k′ ≡ end ν k′
end-dec ν {k} {k′} ne = trans (cong (λ μ → lookup μ k′) (dec-comm ν k k′)) (dec-other (dec ν k′) (λ e → ne (sym e)))

module TwoSteps {ν : Partition a} {k k′ : Fin a} (c₁ : Corner (rows ν) k) (c₂ : Corner (dec (rows ν) k) k′) (t : SYT m (remove (remove ν c₁) c₂)) where
  path : SYT (suc (suc m)) ν
  path = grow c₁ (grow c₂ t)

  last : entry path k (end (rows ν) k) ≡ suc m
  last = entry-end {ν = ν} c₁ (grow c₂ t) (refl , refl)

  second : ¬ k ≡ k′ → entry path k′ (end (rows ν) k′) ≡ m
  second ne = trans (entry-smaller {ν = ν} c₁ (grow c₂ t) (λ h → ne (sym (proj₁ h))))
    (entry-end {ν = remove ν c₁} c₂ t (refl , sym (end-dec (rows ν) ne)))

  earlier : ∀ {q j} → ¬ (q ≡ k × j ≡ end (rows ν) k) → ¬ (q ≡ k′ × j ≡ end (dec (rows ν) k) k′) → entry path q j ≡ entry t q j
  earlier h h′ = trans (entry-smaller {ν = ν} c₁ (grow c₂ t) h) (entry-smaller {ν = remove ν c₁} c₂ t h′)

entry-subst : ∀ {μ ν : Partition a} (e : μ ≡ ν) (t : SYT m μ) r j → entry (subst (SYT m) e t) r j ≡ entry t r j
entry-subst refl t r j = refl

module Top {ν : Partition a} {k k′ : Fin a} (c₁ : Corner (rows ν) k) (c₂ : Corner (dec (rows ν) k) k′)
  (c₁′ : Corner (rows ν) k′) (c₂′ : Corner (dec (rows ν) k′) k) (t : SYT m (remove (remove ν c₁) c₂)) where

  same-shape : remove (remove ν c₁) c₂ ≡ remove (remove ν c₁′) c₂′
  same-shape = Partition-≡ (dec-comm (rows ν) k k′)

  private
    module P = TwoSteps {ν = ν} c₁ c₂ t
    module Q = TwoSteps {ν = ν} c₁′ c₂′ (subst (SYT m) same-shape t)

  rest : ¬ k ≡ k′ → ∀ {q j} → ¬ (q ≡ k × j ≡ end (rows ν) k) → ¬ (q ≡ k′ × j ≡ end (rows ν) k′) → entry P.path q j ≡ entry Q.path q j
  rest ne {q} {j} h h′ = trans (P.earlier h (λ (p , e) → h′ (p , trans e (end-dec (rows ν) ne))))
    (trans (sym (entry-subst same-shape t q j)) (sym (Q.earlier h′ (λ (p , e) → h (p , trans e (end-dec (rows ν) (λ i → ne (sym i))))))))

  -- The last box of the first path lies in the lower row.
  lower-first : k′ Fin.< k → Exchange (rows ν) (entry P.path) (entry Q.path)
  lower-first lt = record { above = lt ; leftward = ends-leftward (decr ν) c₁′ c₁ lt ; in-upper = end-in c₁′ ; in-lower = end-in c₁
    ; upper = P.second ne ; lower = P.last ; upper′ = Q.last ; lower′ = Q.second (λ e → ne (sym e)) ; others = λ _ h h′ → rest ne h′ h }
    where
    ne : ¬ k ≡ k′
    ne e = NP.<-irrefl (cong toℕ (sym e)) lt

  upper-first : k Fin.< k′ → Exchange (rows ν) (entry Q.path) (entry P.path)
  upper-first lt = record { above = lt ; leftward = ends-leftward (decr ν) c₁ c₁′ lt ; in-upper = end-in c₁ ; in-lower = end-in c₁′
    ; upper = Q.second (λ e → ne (sym e)) ; lower = Q.last ; upper′ = P.last ; lower′ = P.second ne ; others = λ _ h h′ → sym (rest ne h h′) }
    where
    ne : ¬ k ≡ k′
    ne e = NP.<-irrefl (cong toℕ e) lt

-- Two boxes of one row: the swap changes nothing.
one-row : ∀ {ν : Partition a} {k} (c₁ c₁′ : Corner (rows ν) k) (c₂ c₂′ : Corner (dec (rows ν) k) k) (t : SYT m (remove (remove ν c₁) c₂)) →
  ∀ e → grow {ν = ν} c₁ (grow c₂ t) ≡ grow c₁′ (grow c₂′ (subst (SYT m) e t))
one-row {ν = ν} {k} c₁ c₁′ c₂ c₂′ t e = unique _ _ (λ {q} {j} lt → agree (place c₁ lt))
  where
  module P = TwoSteps {ν = ν} c₁ c₂ t
  module Q = TwoSteps {ν = ν} c₁′ c₂′ (subst (SYT _) e t)
  agree : ∀ {q j} → (q ≡ k × j ≡ end (rows ν) k) ⊎ j < lookup (dec (rows ν) k) q → entry P.path q j ≡ entry Q.path q j
  agree (inj₁ (refl , refl)) = trans P.last (sym Q.last)
  agree {q} {j} (inj₂ lt) = inner (place c₂ lt)
    where
    inner : (q ≡ k × j ≡ end (dec (rows ν) k) k) ⊎ j < lookup (dec (dec (rows ν) k) k) q → entry P.path q j ≡ entry Q.path q j
    inner (inj₁ h) = trans (entry-below {ν = ν} c₁ (grow c₂ t) lt) (trans (entry-end {ν = remove ν c₁} c₂ t h)
      (sym (trans (entry-below {ν = ν} c₁′ (grow c₂′ (subst (SYT _) e t)) lt) (entry-end {ν = remove ν c₁′} c₂′ (subst (SYT _) e t) h))))
    inner (inj₂ l) = trans (P.earlier (not-end c₁ lt) (not-end c₂ l)) (trans (sym (entry-subst e t q j)) (sym (Q.earlier (not-end c₁ lt) (not-end c₂ l))))

------------------------------------------------------------------------
-- Swaps are exchanges

exchange-under : ∀ {ν : Partition a} {k} (c : Corner (rows ν) k) {t u : SYT n (remove ν c)} → Exchange (dec (rows ν) k) (entry t) (entry u) →
  Exchange (rows ν) (entry (grow {ν = ν} c t)) (entry (grow {ν = ν} c u))
exchange-under {ν = ν} {k} c {t} {u} X = record { above = X.above ; leftward = X.leftward ; in-upper = widen c X.in-upper ; in-lower = widen c X.in-lower
  ; upper = trans (below t X.in-upper) X.upper ; lower = trans (below t X.in-lower) X.lower
  ; upper′ = trans (below u X.in-upper) X.upper′ ; lower′ = trans (below u X.in-lower) X.lower′
  ; others = λ lt h h′ → others (place c lt) h h′ }
  where
  module X = Exchange X
  below : ∀ (w : SYT _ (remove ν c)) {q j} → j < lookup (dec (rows ν) k) q → entry (grow {ν = ν} c w) q j ≡ entry w q j
  below w = entry-below {ν = ν} c w
  others : ∀ {q j} → (q ≡ k × j ≡ end (rows ν) k) ⊎ j < lookup (dec (rows ν) k) q → ¬ (q ≡ X.r × j ≡ X.c) → ¬ (q ≡ X.s × j ≡ X.e) →
    entry (grow {ν = ν} c t) q j ≡ entry (grow {ν = ν} c u) q j
  others (inj₁ h) _ _ = trans (entry-end {ν = ν} c t h) (sym (entry-end {ν = ν} c u h))
  others (inj₂ lt) h h′ = trans (below t lt) (trans (X.others lt h h′) (sym (below u lt)))

swap⇒exchange : ∀ {ν : Partition a} {t u : SYT n ν} → Swap t u →
  t ≡ u ⊎ Exchange (rows ν) (entry t) (entry u) ⊎ Exchange (rows ν) (entry u) (entry t)
swap⇒exchange (swap-top {ν = ν} {k} {k′} c₁ c₂ c₁′ c₂′ t) = go (<-cmp k k′)
  where
  module T = Top {ν = ν} c₁ c₂ c₁′ c₂′ t
  go : Tri (k Fin.< k′) (k ≡ k′) (k′ Fin.< k) → _
  go (tri< lt _ _) = inj₂ (inj₂ (T.upper-first lt))
  go (tri≈ _ e _) = inj₁ (equal e c₂ c₁′ c₂′ t T.same-shape)
    where
    equal : ∀ {k′} → k ≡ k′ → (c₂ : Corner (dec (rows ν) k) k′) (c₁′ : Corner (rows ν) k′) (c₂′ : Corner (dec (rows ν) k′) k)
      (t : SYT _ (remove (remove ν c₁) c₂)) → ∀ e → grow {ν = ν} c₁ (grow c₂ t) ≡ grow c₁′ (grow c₂′ (subst (SYT _) e t))
    equal refl c₂ c₁′ c₂′ t e = one-row {ν = ν} c₁ c₁′ c₂ c₂′ t e
  go (tri> _ _ lt) = inj₂ (inj₁ (T.lower-first lt))
swap⇒exchange (swap-under {ν = ν} c {t} {u} s) = go (swap⇒exchange s)
  where
  go : t ≡ u ⊎ Exchange (dec (rows ν) _) (entry t) (entry u) ⊎ Exchange (dec (rows ν) _) (entry u) (entry t) → _
  go (inj₁ e) = inj₁ (cong (grow c) e)
  go (inj₂ (inj₁ X)) = inj₂ (inj₁ (exchange-under {ν = ν} c {t} {u} X))
  go (inj₂ (inj₂ X)) = inj₂ (inj₂ (exchange-under {ν = ν} c {u} {t} X))

------------------------------------------------------------------------
-- Exchanges are swaps

-- E′ is determined by E and the two boxes.
exchange-unique : ∀ {ν : Vec ℕ a} {E E′ E″ : Filling a} (X : Exchange ν E E′) (Y : Exchange ν E E″) →
  Exchange.r X ≡ Exchange.r Y → Exchange.c X ≡ Exchange.c Y → Exchange.s X ≡ Exchange.s Y → Exchange.e X ≡ Exchange.e Y → Agree ν E′ E″
exchange-unique {ν = ν} {E} {E′} {E″} X Y pr pc ps pe {q} {j} lt = go (q ≟ X.r) (j NP.≟ X.c) (q ≟ X.s) (j NP.≟ X.e)
  where
  module X = Exchange X
  module Y = Exchange Y
  x-same : X.x ≡ Y.x
  x-same = trans (sym X.upper) (trans (cong₂ E pr pc) Y.upper)
  other : ¬ (q ≡ X.r × j ≡ X.c) → ¬ (q ≡ X.s × j ≡ X.e) → E′ q j ≡ E″ q j
  other h h′ = trans (sym (X.others lt h h′)) (Y.others lt (λ (p , p′) → h (trans p (sym pr) , trans p′ (sym pc))) (λ (p , p′) → h′ (trans p (sym ps) , trans p′ (sym pe))))
  at-upper : q ≡ X.r × j ≡ X.c → E′ q j ≡ E″ q j
  at-upper (refl , refl) = trans X.upper′ (trans (cong suc x-same) (trans (sym Y.upper′) (sym (cong₂ E″ pr pc))))
  at-lower : q ≡ X.s × j ≡ X.e → E′ q j ≡ E″ q j
  at-lower (refl , refl) = trans X.lower′ (trans x-same (trans (sym Y.lower′) (sym (cong₂ E″ ps pe))))
  second : ¬ (q ≡ X.r × j ≡ X.c) → Dec (q ≡ X.s) → Dec (j ≡ X.e) → E′ q j ≡ E″ q j
  second h (yes p) (yes p′) = at-lower (p , p′)
  second h (yes _) (no n) = other h (λ i → n (proj₂ i))
  second h (no n) _ = other h (λ i → n (proj₁ i))
  go : Dec (q ≡ X.r) → Dec (j ≡ X.c) → Dec (q ≡ X.s) → Dec (j ≡ X.e) → E′ q j ≡ E″ q j
  go (yes p) (yes p′) _ _ = at-upper (p , p′)
  go (yes _) (no n) d d′ = second (λ i → n (proj₂ i)) d d′
  go (no n) _ d d′ = second (λ i → n (proj₁ i)) d d′

-- An exchange of smaller entries leaves the last box alone.
exchange-restrict : ∀ {ν : Partition a} {k} (c : Corner (rows ν) k) {t u : SYT n (remove ν c)} →
  (X : Exchange (rows ν) (entry (grow {ν = ν} c t)) (entry (grow {ν = ν} c u))) → suc (Exchange.x X) < n → Exchange (dec (rows ν) k) (entry t) (entry u)
exchange-restrict {n = n} {ν = ν} {k} c {t} {u} X lt = record { above = X.above ; leftward = X.leftward ; in-upper = up ; in-lower = low
  ; upper = trans (sym (below t up)) X.upper ; lower = trans (sym (below t low)) X.lower
  ; upper′ = trans (sym (below u up)) X.upper′ ; lower′ = trans (sym (below u low)) X.lower′
  ; others = λ l h h′ → trans (sym (below t l)) (trans (X.others (widen c l) h h′) (below u l)) }
  where
  module X = Exchange X
  below : ∀ (w : SYT _ (remove ν c)) {q j} → j < lookup (dec (rows ν) k) q → entry (grow {ν = ν} c w) q j ≡ entry w q j
  below w = entry-below {ν = ν} c w
  inside : ∀ {q j i} → j < lookup (rows ν) q → entry (grow {ν = ν} c t) q j ≡ i → i < n → j < lookup (dec (rows ν) k) q
  inside {q} {j} l h small = go (place c l)
    where
    go : (q ≡ k × j ≡ end (rows ν) k) ⊎ j < lookup (dec (rows ν) k) q → j < lookup (dec (rows ν) k) q
    go (inj₁ p) = ⊥-elim (NP.<-irrefl (trans (sym h) (entry-end {ν = ν} c t p)) small)
    go (inj₂ l′) = l′
  up : X.c < lookup (dec (rows ν) k) X.r
  up = inside X.in-upper X.upper (NP.<-trans (NP.n<1+n _) lt)
  low : X.e < lookup (dec (rows ν) k) X.s
  low = inside X.in-lower X.lower lt

-- The exchanged entries are the two largest.
exchange-top : ∀ {ν : Partition a} (t u : SYT (suc (suc m)) ν) (X : Exchange (rows ν) (entry t) (entry u)) → Exchange.x X ≡ m → Swap t u
exchange-top {m = m} {ν} (grow {k = k} c₁ (grow {k = k₂} c₂ t)) (grow {k = k′} c₁′ u) X x≡m = go (trans (sym (proj₁ next)) (proj₁ top′)) c₂ t X top top′
  where
  module X = Exchange X
  top : X.s ≡ k × X.e ≡ end (rows ν) k
  top = top-box {ν = ν} c₁ (grow c₂ t) X.in-lower (trans X.lower (cong suc x≡m))
  top′ : X.r ≡ k′ × X.c ≡ end (rows ν) k′
  top′ = top-box {ν = ν} c₁′ u X.in-upper (trans X.upper′ (cong suc x≡m))
  smaller : X.c < lookup (dec (rows ν) k) X.r
  smaller = [ (λ h → ⊥-elim (NP.<-irrefl (cong toℕ (trans (proj₁ h) (sym (proj₁ top)))) X.above)) , (λ l → l) ]′ (place c₁ X.in-upper)
  next : X.r ≡ k₂ × X.c ≡ end (dec (rows ν) k) k₂
  next = top-box {ν = remove ν c₁} c₂ t smaller (trans (sym (entry-below {ν = ν} c₁ (grow c₂ t) smaller)) (trans X.upper x≡m))
  lt : k′ Fin.< k
  lt = subst₂ Fin._<_ (proj₁ top′) (proj₁ top) X.above
  go : ∀ {k₂} → k₂ ≡ k′ → (c₂ : Corner (dec (rows ν) k) k₂) (t : SYT m (remove (remove ν c₁) c₂))
    (Y : Exchange (rows ν) (entry (grow {ν = ν} c₁ (grow c₂ t))) (entry (grow {ν = ν} c₁′ u))) →
    Exchange.s Y ≡ k × Exchange.e Y ≡ end (rows ν) k → Exchange.r Y ≡ k′ × Exchange.c Y ≡ end (rows ν) k′ →
    Swap (grow {ν = ν} c₁ (grow c₂ t)) (grow c₁′ u)
  go refl c₂ t Y (ps , pe) (pr , pc) = subst (Swap (grow {ν = ν} c₁ (grow c₂ t)))
      (unique _ _ (exchange-unique (Top.lower-first {ν = ν} c₁ c₂ c₁′ c₂′ t lt) Y (sym pr) (sym pc) (sym ps) (sym pe)))
      (swap-top c₁ c₂ c₁′ c₂′ t)
    where
    c₂′ : Corner (dec (rows ν) k′) k
    c₂′ = corner-dec c₁′ c₁ (λ e → NP.<-irrefl (cong toℕ e) lt)

exchange⇒swap : ∀ {ν : Partition a} (t u : SYT n ν) → Exchange (rows ν) (entry t) (entry u) → Swap t u
exchange⇒swap {ν = ν} t@(nil _) u X = ⊥-elim (NP.n≮0 (IsFilling.bound (filling t) (Exchange.in-lower X)))
exchange⇒swap {n = suc n} {ν} (grow {k = k} c t) (grow {k = k′} c′ u) X = split (NP.m≤n⇒m<n∨m≡n (NP.≤-pred bounded))
  where
  module X = Exchange X
  bounded : suc X.x < suc n
  bounded = subst (_< suc n) X.lower (IsFilling.bound (filling (grow {ν = ν} c t)) X.in-lower)

  largest-two : ∀ {n} (t : SYT n (remove ν c)) (u : SYT n (remove ν c′)) (Y : Exchange (rows ν) (entry (grow {ν = ν} c t)) (entry (grow {ν = ν} c′ u))) →
    suc (Exchange.x Y) ≡ n → Swap (grow {ν = ν} c t) (grow c′ u)
  largest-two {suc m} t u Y e = exchange-top _ _ Y (NP.suc-injective e)

  earlier : suc X.x < n → Swap (grow {ν = ν} c t) (grow c′ u)
  earlier lt = go (proj₁ same-top) c′ u X lt
    where
    -- The largest entry n is not exchanged.
    not-moved : ∀ {q j i} → entry (grow {ν = ν} c t) q j ≡ i → i < n → ¬ (k ≡ q × end (rows ν) k ≡ j)
    not-moved h l (refl , refl) = NP.<-irrefl (trans (sym h) (entry-end {ν = ν} c t (refl , refl))) l
    same-top : k ≡ k′ × end (rows ν) k ≡ end (rows ν) k′
    same-top = top-box {ν = ν} c′ u (end-in c) (trans (sym (X.others (end-in c) (not-moved X.upper (NP.<-trans (NP.n<1+n _) lt)) (not-moved X.lower lt)))
      (entry-end {ν = ν} c t (refl , refl)))
    go : ∀ {k′} → k ≡ k′ → (c′ : Corner (rows ν) k′) (u : SYT n (remove ν c′)) (Y : Exchange (rows ν) (entry (grow {ν = ν} c t)) (entry (grow {ν = ν} c′ u))) →
      suc (Exchange.x Y) < n → Swap (grow {ν = ν} c t) (grow c′ u)
    go refl c′ u Y l = same (Corner-irrelevant c c′) u Y l
      where
      same : ∀ {c′} → c ≡ c′ → (u : SYT n (remove ν c′)) (Y : Exchange (rows ν) (entry (grow {ν = ν} c t)) (entry (grow {ν = ν} c′ u))) →
        suc (Exchange.x Y) < n → Swap (grow {ν = ν} c t) (grow c′ u)
      same refl u Y l = swap-under c (exchange⇒swap t u (exchange-restrict {ν = ν} c {t} {u} Y l))

  split : suc X.x < n ⊎ suc X.x ≡ n → Swap (grow {ν = ν} c t) (grow c′ u)
  split (inj₁ lt) = earlier lt
  split (inj₂ e) = largest-two t u X e
