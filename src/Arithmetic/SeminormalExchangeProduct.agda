{-# OPTIONS --safe --without-K #-}
-- The recursive seminormal product changes by the weight of the gap under an exchange, for every partition.
--
-- Let ν be a partition and t, u growth paths of ν (`Arithmetic.YoungDiagram.SYT`).  Suppose u arises from t by an exchange
-- (`Arithmetic.GrowthPathExchange.Exchange`): the entry x of the box (r, c) and the entry x + 1 of the box (s, e), r < s and e < c,
-- are interchanged, so that the entry of the upper right box is raised.  Put the gap g = (c − e) + (s − r).
--
-- Theorem (`exchange-product`).  product-rec t = (1 − 1/g²) · product-rec u,
-- where `Arithmetic.SeminormalRecursiveProduct.product-rec` is the product of the factors Δ/(Δ − 1) defined by recursion on the path.
-- The statement holds in ℚ for all partitions and all exchanges.  It does not use the tableau product `ratios`
-- of `Arithmetic.SeminormalTelescope`, and no rectangle is needed.
--
-- Proof.  Induction on the path, following `Arithmetic.GrowthPathExchange.exchange⇒swap`.
--   * If the exchanged entries are smaller than n − 1, both paths end with the same corner.  Their last factors agree, and the
--     induction hypothesis applies to the shorter paths (`exchange-restrict`).
--   * Otherwise the exchanged entries are the last two.  The first path removes the corner k below the corner k′, so k′ < k and
--     the end e of row k lies to the left of the end e′ of row k′.  The two-step product is
--         t:  A₁ · B₁,   A₁ = step in row k′ after row k lost its box,   B₁ = step in row k,
--         u:  A₂ · B₂,   A₂ = step in row k after row k′ lost its box,   B₂ = step in row k′.
--     A₁ = B₂, because the rows above k′ are the same.  In B₁ and A₂ only the row k′ differs: its length is e′ + 1 in B₁ and e′ in A₂,
--     so the factor of row k′ is ratio (g + 1) against ratio g, with g = (e′ − e) + (k − k′) ≥ 2.  `ratio-suc` gives
--     ratio (g + 1) = (1 − 1/g²) · ratio g.
-- Numerical test: `examples/python/seminormal_exchange_direct.py`.
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605, revised version https://arxiv.org/abs/math/0503040,
-- Prop. 6.1.  The ratio 1 − 1/D² of the squared norms follows from it and from orthogonality; the product is not stated there.
-- Setting: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.SeminormalExchangeProduct where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _<_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Fin.Properties using (_<?_; <-cmp)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; _*_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.YoungDiagram hiding (size)
open import Arithmetic.SYTConnect using (Partition-≡; Corner-irrelevant; dec-comm; corner-dec)
open import Arithmetic.GrowthPathFilling
open import Arithmetic.GrowthPathExchange
open import Arithmetic.SeminormalProduct using (weight; value; value-yes; value-no; qprod-change; qprod-cong)
open import Arithmetic.SeminormalTelescope using (ratio; ratio-suc)
open import Arithmetic.SeminormalRecursiveProduct using (step; product-rec)

private variable
  a m n : ℕ

-- The gap (c − e) + (s − r) of an exchange.
gap : ∀ {ν : Vec ℕ a} {E E′ : Filling a} → Exchange ν E E′ → ℕ
gap X = (Exchange.c X ∸ Exchange.e X) ℕ.+ (toℕ (Exchange.s X) ∸ toℕ (Exchange.r X))

------------------------------------------------------------------------
-- Steps in two rows

-- A step depends only on the rows above its row.
step-rows : ∀ {R R′ : Vec ℕ a} {j : Fin a} f → (∀ r → r Fin.< j → lookup R r ≡ lookup R′ r) → step R j f ≡ step R′ j f
step-rows {R = R} {R′} {j} f h = qprod-cong (λ r → go r (r <? j))
  where
  go : ∀ r (d : Dec (r Fin.< j)) → value d (ratio ((lookup R r ∸ f) ℕ.+ (toℕ j ∸ toℕ r))) ≡ value d (ratio ((lookup R′ r ∸ f) ℕ.+ (toℕ j ∸ toℕ r)))
  go r (yes l) = cong (λ x → ratio ((x ∸ f) ℕ.+ (toℕ j ∸ toℕ r))) (h r l)
  go r (no _) = refl

-- Two row vectors that differ only in the row i < j: the steps differ by the ratio of the factors of that row.
step-one-row : ∀ {R R′ : Vec ℕ a} {i j : Fin a} f (w : ℚ) → i Fin.< j → (∀ r → r Fin.< j → ¬ r ≡ i → lookup R r ≡ lookup R′ r) →
  ratio ((lookup R i ∸ f) ℕ.+ (toℕ j ∸ toℕ i)) ≡ w * ratio ((lookup R′ i ∸ f) ℕ.+ (toℕ j ∸ toℕ i)) → step R j f ≡ w * step R′ j f
step-one-row {R = R} {R′} {i} {j} f w lt h at = qprod-change _ _ i w
  (trans (value-yes (i <? j) _ lt) (trans at (cong (w *_) (sym (value-yes (i <? j) _ lt)))))
  (λ r ne → go r (r <? j) ne)
  where
  go : ∀ r (d : Dec (r Fin.< j)) → ¬ r ≡ i → value d (ratio ((lookup R r ∸ f) ℕ.+ (toℕ j ∸ toℕ r))) ≡ value d (ratio ((lookup R′ r ∸ f) ℕ.+ (toℕ j ∸ toℕ r)))
  go r (yes l) ne = cong (λ x → ratio ((x ∸ f) ℕ.+ (toℕ j ∸ toℕ r))) (h r l ne)
  go r (no _) ne = refl

------------------------------------------------------------------------
-- The last two boxes

product-rec-subst : ∀ {μ ν : Partition a} (e : μ ≡ ν) (t : SYT m μ) → product-rec (subst (SYT m) e t) ≡ product-rec t
product-rec-subst refl t = refl

-- The gap of two rows k′ < k with ends e < e′ is at least 2.
gap≥2 : ∀ {e e′ : ℕ} {k k′ : Fin a} → e < e′ → k′ Fin.< k → 2 ℕ.≤ (e′ ∸ e) ℕ.+ (toℕ k ∸ toℕ k′)
gap≥2 l lt = NP.+-mono-≤ (NP.m<n⇒0<n∸m l) (NP.m<n⇒0<n∸m lt)

-- Exchanging the last two entries, the first path ending in the lower row k.
top-product : ∀ {ν : Partition a} {k k′} (c₁ : Corner (rows ν) k) (c₂ : Corner (dec (rows ν) k) k′) (c₁′ : Corner (rows ν) k′)
  (c₂′ : Corner (dec (rows ν) k′) k) (t : SYT m (remove (remove ν c₁) c₂)) → k′ Fin.< k →
  product-rec (grow {ν = ν} c₁ (grow c₂ t))
  ≡ weight ((end (rows ν) k′ ∸ end (rows ν) k) ℕ.+ (toℕ k ∸ toℕ k′))
    * product-rec (grow {ν = ν} c₁′ (grow c₂′ (subst (SYT _) (Partition-≡ (dec-comm (rows ν) k k′)) t)))
top-product {ν = ν} {k} {k′} c₁ c₂ c₁′ c₂′ t lt =
  trans (cong₂ _*_ (cong (product-rec t *_) A₁≡B₂) B₁≡wA₂)
    (trans (shuffle (product-rec t) B₂ (weight g) A₂) (cong (λ p → weight g * ((p * A₂) * B₂)) (sym (product-rec-subst same t))))
  where
  ν₀ = rows ν
  e e′ g : ℕ
  e = end ν₀ k
  e′ = end ν₀ k′
  g = (e′ ∸ e) ℕ.+ (toℕ k ∸ toℕ k′)
  same = Partition-≡ (dec-comm ν₀ k k′)
  ne : ¬ k ≡ k′
  ne h = NP.<-irrefl (cong toℕ (sym h)) lt
  ne′ : ¬ k′ ≡ k
  ne′ h = NP.<-irrefl (cong toℕ h) lt
  e<e′ : e < e′
  e<e′ = ends-leftward (decr ν) c₁′ c₁ lt
  A₁ B₁ A₂ B₂ : ℚ
  A₁ = step (dec (dec ν₀ k) k′) k′ (end (dec ν₀ k) k′)
  B₁ = step (dec ν₀ k) k e
  A₂ = step (dec (dec ν₀ k′) k) k (end (dec ν₀ k′) k)
  B₂ = step (dec ν₀ k′) k′ e′

  shuffle : ∀ p b w a → (p * b) * (w * a) ≡ w * ((p * a) * b)
  shuffle = solve-∀

  A₁≡B₂ : A₁ ≡ B₂
  A₁≡B₂ = trans (cong (step (dec (dec ν₀ k) k′) k′) (end-dec ν₀ ne)) (step-rows {R = dec (dec ν₀ k) k′} {R′ = dec ν₀ k′} {j = k′} e′ rows-above)
    where
    rows-above : ∀ r → r Fin.< k′ → lookup (dec (dec ν₀ k) k′) r ≡ lookup (dec ν₀ k′) r
    rows-above r l = trans (dec-other (dec ν₀ k) (λ h → NP.<-irrefl (cong toℕ h) l))
      (trans (dec-other ν₀ (λ h → NP.<-irrefl (cong toℕ h) (NP.<-trans l lt))) (sym (dec-other ν₀ (λ h → NP.<-irrefl (cong toℕ h) l))))

  B₁≡wA₂ : B₁ ≡ weight g * A₂
  B₁≡wA₂ = trans (step-one-row {R = dec ν₀ k} {R′ = dec (dec ν₀ k′) k} {i = k′} e (weight g) lt same-rows at-row)
    (cong (λ f → weight g * step (dec (dec ν₀ k′) k) k f) (sym (end-dec ν₀ ne′)))
    where
    same-rows : ∀ r → r Fin.< k → ¬ r ≡ k′ → lookup (dec ν₀ k) r ≡ lookup (dec (dec ν₀ k′) k) r
    same-rows r l n = trans (dec-other ν₀ rk) (sym (trans (dec-other (dec ν₀ k′) rk) (dec-other ν₀ n)))
      where rk = λ h → NP.<-irrefl (cong toℕ h) l
    at-row : ratio ((lookup (dec ν₀ k) k′ ∸ e) ℕ.+ (toℕ k ∸ toℕ k′)) ≡ weight g * ratio ((lookup (dec (dec ν₀ k′) k) k′ ∸ e) ℕ.+ (toℕ k ∸ toℕ k′))
    at-row = trans (cong (λ x → ratio ((x ∸ e) ℕ.+ (toℕ k ∸ toℕ k′))) (trans (dec-other ν₀ ne′) (dec-same c₁′)))
      (trans (cong (λ x → ratio (x ℕ.+ (toℕ k ∸ toℕ k′))) (NP.+-∸-assoc 1 (NP.<⇒≤ e<e′)))
        (trans (ratio-suc g (gap≥2 e<e′ lt))
          (cong (λ x → weight g * ratio ((x ∸ e) ℕ.+ (toℕ k ∸ toℕ k′))) (sym (dec-other (dec ν₀ k′) ne′)))))

------------------------------------------------------------------------
-- Exchanges

-- The exchanged entries are the last two: mirrors `Arithmetic.GrowthPathExchange.exchange-top`.
exchange-product-top : ∀ {ν : Partition a} (t u : SYT (suc (suc m)) ν) (X : Exchange (rows ν) (entry t) (entry u)) → Exchange.x X ≡ m →
  product-rec t ≡ weight (gap X) * product-rec u
exchange-product-top {m = m} {ν} (grow {k = k} c₁ (grow {k = k₂} c₂ t)) (grow {k = k′} c₁′ u) X x≡m =
  go (trans (sym (proj₁ next)) (proj₁ top′)) c₂ t X top top′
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
    product-rec (grow {ν = ν} c₁ (grow c₂ t)) ≡ weight (gap Y) * product-rec (grow {ν = ν} c₁′ u)
  go refl c₂ t Y (ps , pe) (pr , pc) = subst (λ w → product-rec (grow {ν = ν} c₁ (grow c₂ t)) ≡ weight (gap Y) * product-rec w)
      (unique {ν = ν} Q-path (grow {ν = ν} c₁′ u) (exchange-unique (Top.lower-first {ν = ν} c₁ c₂ c₁′ c₂′ t lt) Y (sym pr) (sym pc) (sym ps) (sym pe)))
      (trans (top-product c₁ c₂ c₁′ c₂′ t lt) (cong (λ h → weight h * product-rec Q-path) gap-eq))
    where
    c₂′ : Corner (dec (rows ν) k′) k
    c₂′ = corner-dec c₁′ c₁ (λ e → NP.<-irrefl (cong toℕ e) lt)
    Q-path : SYT (suc (suc m)) ν
    Q-path = (grow {ν = ν} c₁′ (grow c₂′ (subst (SYT _) (Partition-≡ (dec-comm (rows ν) k k′)) t)))
    gap-eq : (end (rows ν) k′ ∸ end (rows ν) k) ℕ.+ (toℕ k ∸ toℕ k′) ≡ gap Y
    gap-eq = sym (cong₂ ℕ._+_ (cong₂ _∸_ pc pe) (cong₂ _∸_ (cong toℕ ps) (cong toℕ pr)))

-- Theorem.  An exchange of the entries x (upper right) and x + 1 multiplies the recursive product by the weight of the gap.
exchange-product : ∀ {ν : Partition a} (t u : SYT n ν) (X : Exchange (rows ν) (entry t) (entry u)) →
  product-rec t ≡ weight (gap X) * product-rec u
exchange-product {ν = ν} t@(nil _) u X = ⊥-elim (NP.n≮0 (IsFilling.bound (filling t) (Exchange.in-lower X)))
exchange-product {n = suc n} {ν} (grow {k = k} c t) (grow {k = k′} c′ u) X = split (NP.m≤n⇒m<n∨m≡n (NP.≤-pred bounded))
  where
  module X = Exchange X
  bounded : suc X.x < suc n
  bounded = subst (_< suc n) X.lower (IsFilling.bound (filling (grow {ν = ν} c t)) X.in-lower)

  largest-two : ∀ {n} (t : SYT n (remove ν c)) (u : SYT n (remove ν c′)) (Y : Exchange (rows ν) (entry (grow {ν = ν} c t)) (entry (grow {ν = ν} c′ u))) →
    suc (Exchange.x Y) ≡ n → product-rec (grow {ν = ν} c t) ≡ weight (gap Y) * product-rec (grow {ν = ν} c′ u)
  largest-two {suc m} t u Y e = exchange-product-top (grow {ν = ν} c t) (grow {ν = ν} c′ u) Y (NP.suc-injective e)

  earlier : suc X.x < n → product-rec (grow {ν = ν} c t) ≡ weight (gap X) * product-rec (grow {ν = ν} c′ u)
  earlier lt = go (proj₁ same-top) c′ u X lt
    where
    not-moved : ∀ {q j i} → entry (grow {ν = ν} c t) q j ≡ i → i < n → ¬ (k ≡ q × end (rows ν) k ≡ j)
    not-moved h l (refl , refl) = NP.<-irrefl (trans (sym h) (entry-end {ν = ν} c t (refl , refl))) l
    same-top : k ≡ k′ × end (rows ν) k ≡ end (rows ν) k′
    same-top = top-box {ν = ν} c′ u (end-in c) (trans (sym (X.others (end-in c) (not-moved X.upper (NP.<-trans (NP.n<1+n _) lt)) (not-moved X.lower lt)))
      (entry-end {ν = ν} c t (refl , refl)))
    go : ∀ {k′} → k ≡ k′ → (c′ : Corner (rows ν) k′) (u : SYT n (remove ν c′)) (Y : Exchange (rows ν) (entry (grow {ν = ν} c t)) (entry (grow {ν = ν} c′ u))) →
      suc (Exchange.x Y) < n → product-rec (grow {ν = ν} c t) ≡ weight (gap Y) * product-rec (grow {ν = ν} c′ u)
    go refl c′ u Y l = same (Corner-irrelevant c c′) u Y l
      where
      same : ∀ {c′} → c ≡ c′ → (u : SYT n (remove ν c′)) (Y : Exchange (rows ν) (entry (grow {ν = ν} c t)) (entry (grow {ν = ν} c′ u))) →
        suc (Exchange.x Y) < n → product-rec (grow {ν = ν} c t) ≡ weight (gap Y) * product-rec (grow {ν = ν} c′ u)
      same refl u Y l = trans (cong (_* S) ih) (assoc (weight (gap Y)) (product-rec u) S)
        where
        ih : product-rec t ≡ weight (gap Y) * product-rec u
        ih = exchange-product t u (exchange-restrict {ν = ν} c {t} {u} Y l)
        S = step (dec (rows ν) k) k (end (rows ν) k)
        assoc : ∀ w p s → (w * p) * s ≡ w * (p * s)
        assoc = solve-∀

  split : suc X.x < n ⊎ suc X.x ≡ n → product-rec (grow {ν = ν} c t) ≡ weight (gap X) * product-rec (grow {ν = ν} c′ u)
  split (inj₁ lt) = earlier lt
  split (inj₂ e) = largest-two t u X e
