{-# OPTIONS --safe --without-K #-}
-- Evaluation of Crofton prices (formal logarithm sums with fractional coefficients)
-- in an ordered domain.
--
-- A price is a `LogSum Frac`: a list of terms (n , c) denoting c·log n, with c a fraction
-- num/den over K (Arithmetic.CroftonPrice).  K has no inverses, so the evaluation needs a
-- division map q : Frac → T into the target ordered domain T.  Given
--   * a division map q (`DivMap`): respects ≈, additive for ⊞, sends P x (0 ≤ num·den) to 0 ≤ q x,
--     and sends the zero fraction to 0, and
--   * a rank weight Λ : ℕ → T  (for prime weights λ, Λ(n) = Σ_p v_p(n)·λ(p)),
-- put
--     ev [] = 0,    ev ((n , c) ∷ L) = q(c)·Λ(n) + ev L.
--
-- Results (all in a neutral ordered domain T):
--   ev-++       ev (a ++ b) = ev a + ev b          (monoid homomorphism (LogSum, ++, []) → (T, +, 0))
--   ev-≋        L ≋ L′ ⇒ ev L = ev L′              (≋: equal total coefficient at every rank)
--   ev-mono     L ≤ᴸ L′ ⇒ ev L ≤ ev L′, if Λ is monotone on ranks ≥ 1.
--   equal-rank-dominance
--               L ≋ (r , h) ∷ [], wL ≤ q h, 0 ≤ wL, 1 ≤ Λ r  ⇒  wL ≤ ev L.
--
-- The order ≤ᴸ is the log-cone order of Arithmetic.PrimeVec, transported to LogSums:
-- L ≤ᴸ L′ iff L′ ≋ L ++ Σ_j (c_j·log n_j − c_j·log m_j) with P c_j and 1 ≤ m_j ≤ n_j.
-- Monotonicity of Λ (m ≤ n ⇒ Λ m ≤ Λ n) is exactly the compatibility of the weight with the
-- cone: it does not follow from λ(p) ≥ 0 alone (Λ 4 = 2λ(2) can exceed Λ 5 = λ(5)).
module Arithmetic.PrimeVecWeightEv where

import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonPrice using (LogSum)
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.FracOrderedGroup as FO
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Negation using (contradiction)

module _ (K : OrderedDomain) (E : Embedding K) (T : OrderedDomain) where
  private module KD = OrderedDomain K
  open OrderedDomain T renaming (Carrier to R)
  open Lemmas T
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)

  Frac : Set
  Frac = CP.Frac K E

  infix 4 _≈ᶠ_
  _≈ᶠ_ : Frac → Frac → Set
  _≈ᶠ_ = CP._≈_ K E

  infixl 6 _⊞_
  _⊞_ : Frac → Frac → Frac
  _⊞_ = CP._⊞_ K E

  fr : KD.Carrier → Frac
  fr = CP.fr K E

  -- nonnegative fractions: 0 ≤ num·den
  P : Frac → Set
  P = FO.P K E

  -- a division map from fractions into T
  record DivMap : Set where
    field
      q : Frac → R
      q-cong : ∀ {x y} → x ≈ᶠ y → q x ≡ q y
      q-⊞ : ∀ x y → q (x ⊞ y) ≡ q x + q y
      q-0 : q (fr KD.0#) ≡ 0#
      q-P : ∀ {x} → P x → 0# ≤ q x

  ----------------------------------------------------------------
  -- bounded sums in T
  spread : ℕ → (ℕ → R) → R
  spread zero f = 0#
  spread (suc M) f = spread M f + f M

  spread-cong : ∀ M {f g} → (∀ n → f n ≡ g n) → spread M f ≡ spread M g
  spread-cong zero h = refl
  spread-cong (suc M) {f} {g} h = cong₂ _+_ (spread-cong M h) (h M)

  spread-+ : ∀ M f g → spread M (λ n → f n + g n) ≡ spread M f + spread M g
  spread-+ zero f g = sym (+-identityˡ 0#)
  spread-+ (suc M) f g = trans (cong (_+ (f M + g M)) (spread-+ M f g))
    (solve 4 (λ a b c d → ((a :+ b) :+ (c :+ d)) := ((a :+ c) :+ (b :+ d))) refl (spread M f) (spread M g) (f M) (g M))

  spread-0 : ∀ M {f} → (∀ n → n ℕ.< M → f n ≡ 0#) → spread M f ≡ 0#
  spread-0 zero h = refl
  spread-0 (suc M) {f} h = trans (cong₂ _+_ (spread-0 M (λ n n<M → h n (NP.m<n⇒m<1+n n<M))) (h M (NP.n<1+n M))) (+-identityˡ 0#)

  -- a sum with a single nonzero term
  delta : ∀ r M (f : ℕ → R) → r ℕ.< M → (∀ n → n ≢ r → f n ≡ 0#) → spread M f ≡ f r
  delta r zero f ()
  delta r (suc M) f r<sM off with NP.m<1+n⇒m<n∨m≡n r<sM
  ... | inj₁ r<M = trans (cong₂ _+_ (delta r M f r<M off) (off M (λ M≡r → NP.<-irrefl (sym M≡r) r<M))) (+-identityʳ (f r))
  ... | inj₂ refl = trans (cong (_+ f r) (spread-0 M (λ n n<M → off n (λ n≡r → NP.<-irrefl n≡r n<M)))) (+-identityˡ (f r))

  module _ (D : DivMap) (Λ : ℕ → R) where
    open DivMap D

    ev : LogSum Frac → R
    ev [] = 0#
    ev ((n , c) ∷ L) = q c * Λ n + ev L

    -- ev is a monoid homomorphism (LogSum, ++, []) → (T, +, 0)
    ev-++ : ∀ a b → ev (a ++ b) ≡ ev a + ev b
    ev-++ [] b = sym (+-identityˡ (ev b))
    ev-++ ((n , c) ∷ a) b = trans (cong (λ t → q c * Λ n + t) (ev-++ a b)) (sym (+-assoc (q c * Λ n) (ev a) (ev b)))

    ev-[] : ev [] ≡ 0#
    ev-[] = refl

    ev-singleton : ∀ n c → ev ((n , c) ∷ []) ≡ q c * Λ n
    ev-singleton n c = +-identityʳ (q c * Λ n)

    ----------------------------------------------------------------
    -- ev depends only on the coefficients
    -- weight of the term of rank r at rank n
    qpick : ∀ {r n} → Dec (r ≡ n) → Frac → R
    qpick d w = q (TS.pick K E d w)

    qpick-no : ∀ {r n} (d : Dec (r ≡ n)) w → r ≢ n → qpick d w ≡ 0#
    qpick-no (yes e) w ne = contradiction e ne
    qpick-no (no _) w ne = q-0

    qpick-yes : ∀ {r n} (d : Dec (r ≡ n)) w → r ≡ n → qpick d w ≡ q w
    qpick-yes (yes _) w e = refl
    qpick-yes (no ne) w e = contradiction e ne

    ev-spread : ∀ L M → All (λ t → proj₁ t ℕ.< M) L →
      ev L ≡ spread M (λ n → q (TS.coeff K E n L) * Λ n)
    ev-spread [] M [] = sym (spread-0 M (λ n _ → trans (cong (_* Λ n) q-0) (*-zeroˡ (Λ n))))
    ev-spread ((r , w) ∷ L) M (r<M ∷ rs) = trans
      (cong₂ _+_ (sym (trans (delta r M (λ n → qpick (r NP.≟ n) w * Λ n) r<M off)
                             (cong (_* Λ r) (qpick-yes (r NP.≟ r) w refl))))
                 (ev-spread L M rs))
      (trans (sym (spread-+ M _ _)) (spread-cong M term))
      where
      off : ∀ n → n ≢ r → qpick (r NP.≟ n) w * Λ n ≡ 0#
      off n n≢r = trans (cong (_* Λ n) (qpick-no (r NP.≟ n) w (λ r≡n → n≢r (sym r≡n)))) (*-zeroˡ (Λ n))
      term : ∀ n → qpick (r NP.≟ n) w * Λ n + q (TS.coeff K E n L) * Λ n ≡ q (TS.coeff K E n ((r , w) ∷ L)) * Λ n
      term n = trans (sym (solve 3 (λ a b l → ((a :+ b) :* l) := ((a :* l) :+ (b :* l))) refl
                   (qpick (r NP.≟ n) w) (q (TS.coeff K E n L)) (Λ n)))
                 (cong (_* Λ n) (sym (q-⊞ (TS.pick K E (r NP.≟ n) w) (TS.coeff K E n L))))

    bdr : LogSum Frac → ℕ
    bdr [] = 0
    bdr ((r , w) ∷ L) = r ℕ.+ bdr L

    rank< : ∀ L N → bdr L ℕ.≤ N → All (λ t → proj₁ t ℕ.< suc N) L
    rank< [] N le = []
    rank< ((r , w) ∷ L) N le = ℕ.s≤s (NP.≤-trans (NP.m≤m+n r (bdr L)) le) ∷ rank< L N (NP.≤-trans (NP.m≤n+m (bdr L) r) le)

    -- ev respects ≋
    ev-≋ : ∀ {L L′} → TS._≋_ K E L L′ → ev L ≡ ev L′
    ev-≋ {L} {L′} h = trans (ev-spread L M (rank< L (bdr L ℕ.+ bdr L′) (NP.m≤m+n (bdr L) (bdr L′))))
      (trans (spread-cong M (λ n → cong (_* Λ n) (q-cong (h n))))
             (sym (ev-spread L′ M (rank< L′ (bdr L ℕ.+ bdr L′) (NP.m≤n+m (bdr L′) (bdr L))))))
      where M = suc (bdr L ℕ.+ bdr L′)

    ----------------------------------------------------------------
    -- the log-cone order
    negF : Frac → Frac
    negF = FO.negF K E

    q-neg : ∀ c → q (negF c) ≡ - q c
    q-neg c = trans (solve 2 (λ x y → y := ((x :+ y) :+ (:- x))) refl (q c) (q (negF c)))
      (trans (cong (λ t → t + - q c) e) (+-identityˡ (- q c)))
      where
      e : q c + q (negF c) ≡ 0#
      e = trans (sym (q-⊞ c (negF c))) (trans (q-cong (FO.⊞-inverseʳ K E c)) q-0)

    Term : Set
    Term = Frac × ℕ × ℕ

    Valid : Term → Set
    Valid (c , n , m) = P c × 1 ℕ.≤ m × m ℕ.≤ n

    -- c·log n − c·log m
    gens : List Term → LogSum Frac
    gens [] = []
    gens ((c , n , m) ∷ s) = (n , c) ∷ (m , negF c) ∷ gens s

    infix 4 _≤ᴸ_
    _≤ᴸ_ : LogSum Frac → LogSum Frac → Set
    L ≤ᴸ L′ = ∃ λ s → All Valid s × TS._≋_ K E L′ (L ++ gens s)

    -- reflexivity and transitivity are immediate from ev-++-style arguments only for ev;
    -- here we state monotonicity of ev
    module _ (Λ-mono : ∀ {m n} → 1 ℕ.≤ m → m ℕ.≤ n → Λ m ≤ Λ n) where

      ev-gens-nonneg : ∀ s → All Valid s → 0# ≤ ev (gens s)
      ev-gens-nonneg [] [] = ≤-refl
      ev-gens-nonneg ((c , n , m) ∷ s) ((pc , 1≤m , m≤n) ∷ vs) = ≤-trans (add⁺ here (ev-gens-nonneg s vs)) (≤-reflexive (sym eq))
        where
        here : 0# ≤ q c * (Λ n + - Λ m)
        here = mul⁺ (q-P pc) (sub-nonneg (Λ-mono 1≤m m≤n))
        eq : ev (gens ((c , n , m) ∷ s)) ≡ q c * (Λ n + - Λ m) + ev (gens s)
        eq = trans (cong (λ t → q c * Λ n + (t * Λ m + ev (gens s))) (q-neg c))
          (solve 4 (λ a b x e → (a :* b) :+ (((:- a) :* x) :+ e) := (a :* (b :+ (:- x))) :+ e) refl (q c) (Λ n) (Λ m) (ev (gens s)))

      -- ev is monotone for the log-cone order
      ev-mono : ∀ {L L′} → L ≤ᴸ L′ → ev L ≤ ev L′
      ev-mono {L} {L′} (s , vs , h) = ≤-trans {ev L} {ev L + ev (gens s)} {ev L′} step (≤-reflexive (trans (sym (ev-++ L (gens s))) (sym (ev-≋ {L′} {L ++ gens s} h))))
        where
        step : ev L ≤ ev L + ev (gens s)
        step = ≤-trans {ev L} {ev L + 0#} {ev L + ev (gens s)} (≤-reflexive (sym (+-identityʳ (ev L)))) (+-mono-≤ (≤-refl {ev L}) (ev-gens-nonneg s vs))

    ----------------------------------------------------------------
    -- equal ranks: the price is the single term (r , h)
    equal-rank-dominance : ∀ {L r h wL} → TS._≋_ K E L ((r , h) ∷ []) →
      wL ≤ q h → 0# ≤ wL → 1# ≤ Λ r → wL ≤ ev L
    equal-rank-dominance {L} {r} {h} {wL} h≋ w≤q 0≤w 1≤Λ = ≤-trans w≤q (≤-trans q≤qΛ (≤-reflexive (sym (trans (ev-≋ {L} {(r , h) ∷ []} h≋) (ev-singleton r h)))))
      where
      0≤q : 0# ≤ q h
      0≤q = ≤-trans 0≤w w≤q
      q≤qΛ : q h ≤ q h * Λ r
      q≤qΛ = nonneg-sub (≤-trans (mul⁺ 0≤q (sub-nonneg 1≤Λ)) (≤-reflexive
        (solve 2 (λ a b → (a :* (b :+ (:- con (+ 1)))) := ((a :* b) :+ (:- a))) refl (q h) (Λ r))))
