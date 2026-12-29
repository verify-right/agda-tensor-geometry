{-# OPTIONS --safe --without-K #-}
-- P-saturation of a saturated cost relation (finite pinning by rational cuts).
--
-- Fix a.  A P-witness for (x , r) is a number n of catalyst copies of a and a lower bound s
-- of a with H (x ∙ aⁿ) (r + n s).  This module synchronises witnesses to a larger catalyst
-- count, paying for the added copies of a at an available price u close to the lower bound.
-- Only the ¬¬ monad is used.
-- Source: plan/reports/R12-GLN-CAMPAIGN.md §3 (finite pinning by rational cuts).
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation
open import Level using () renaming (_⊔_ to _⊔ˡ_)

module Algebra.CostPSaturation {c ℓ p} (M : CommutativeMonoid c ℓ) (R : CostRelation M p) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; _+_; _*_; -_; 1/_; 0ℚ; 1ℚ; ½; NonNegative; Positive; nonNegative; positive; _≤_; _<_)
open import Data.Rational.Properties using (nonNeg+nonNeg⇒nonNeg; ≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; *-monoˡ-≤-nonNeg; +-assoc; +-identityˡ; +-identityʳ; *-monoʳ-≤-nonNeg; pos*pos⇒pos; pos⇒nonNeg; pos⇒nonZero; *-assoc; *-identityˡ; *-inverseʳ; <-irrefl; +-mono-<-≤; +-mono-≤-<; ≰⇒>; _≤?_; nonNegative⁻¹; positive⁻¹; *-cancelʳ-≤-pos; +-inverseʳ; pos+nonNeg⇒pos; <-≤-trans; ≤-<-trans; <⇒≤)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Fin.Base as Fin using (Fin)
import Data.Nat.Properties as NP
open import Data.Rational.Properties using (⊔-lub; ≤-total; p≤q⇒p⊔q≡q; p≥q⇒p⊔q≡p)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Data.Empty using (⊥; ⊥-elim)
import Relation.Binary.PropositionalEquality as PE
open import Data.Rational.Base using (_⊔_)
open import Arithmetic.RationalArchimedean using (ℚ-arch)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; cong) renaming (sym to ≡-sym; trans to ≡-trans; refl to ≡-refl)

open CommutativeMonoid M
open Saturation M R
open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup using (medial)
open CostRelation R using (C)

private
  nq : ℕ → ℚ
  nq = natQ M

  nq-nn : ∀ n → NonNegative (nq n)
  nq-nn zero = _
  nq-nn (suc n) = nonNeg+nonNeg⇒nonNeg 1ℚ {{_}} (nq n) {{nq-nn n}}

  nq-add : ∀ m k → nq (m ℕ.+ k) ≡ nq m + nq k
  nq-add zero k = ≡-sym (+-identityˡ (nq k))
  nq-add (suc m) k = ≡-trans (cong (1ℚ +_) (nq-add m k)) (≡-sym (+-assoc 1ℚ (nq m) (nq k)))

  zero-mul : ∀ u → 0ℚ ≡ 0ℚ * u
  zero-mul = solve-∀

  suc-mul : ∀ q u → (1ℚ + q) * u ≡ u + q * u
  suc-mul = solve-∀

-- Powers aⁿ (the zeroth power is the unit).
npow : ℕ → Carrier → Carrier
npow zero x = ε
npow (suc k) x = x ∙ npow k x

npow-add : ∀ m k x → npow (m ℕ.+ k) x ≈ npow m x ∙ npow k x
npow-add zero k x = sym (identityˡ _)
npow-add (suc m) k x = trans (∙-cong refl (npow-add m k x)) (sym (assoc x _ _))

H-npow : ∀ {x u} k → H x u → H (npow k x) (nq k * u)
H-npow {x} {u} zero hx = H-up {ε} {0ℚ} {0ℚ * u} H-unit (≤-reflexive (zero-mul u))
H-npow {x} {u} (suc k) hx =
  H-up {x ∙ npow k x} {u + nq k * u} {nq (suc k) * u} (H-add {x} {npow k x} {u} {nq k * u} hx (H-npow k hx))
       (≤-reflexive (≡-sym (suc-mul (nq k) u)))

-- A P-witness for a at (x , r).
record Wit (a x : Carrier) (r : ℚ) : Set (c ⊔ˡ p) where
  constructor wit
  field
    n : ℕ
    s : ℚ
    lb : LowerBound a s
    h : H (x ∙ npow n a) (r + nq n * s)

open Wit

private
  sync-ineq : ∀ r n k s s' u wd → s ≤ s' → u ≤ s' + wd →
    (r + nq n * s) + nq k * u ≤ (r + nq k * wd) + nq (n ℕ.+ k) * s'
  sync-ineq r n k s s' u wd s≤ u≤ =
    ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {r}) (*-monoˡ-≤-nonNeg (nq n) {{nq-nn n}} s≤))
                      (*-monoˡ-≤-nonNeg (nq k) {{nq-nn k}} u≤))
            (≤-reflexive (≡-trans (eq r (nq n) (nq k) s' wd) (cong (λ z → (r + nq k * wd) + z * s') (≡-sym (nq-add n k)))))
    where
      eq : ∀ r qn qk s' wd → (r + qn * s') + qk * (s' + wd) ≡ (r + qk * wd) + (qn + qk) * s'
      eq = solve-∀

-- Synchronisation: add k copies of a, each priced at an available u ≤ s' + wd, where s' ≥ s
-- is another lower bound.  The new witness has count n + k and lower bound s'; the price
-- of the extra copies enters the offset as k wd.
sync : ∀ {a x r} (W : Wit a x r) k {s' u wd} → LowerBound a s' → s W ≤ s' →
       H a u → u ≤ s' + wd → Wit a x (r + nq k * wd)
sync {a} {x} {r} W k {s'} {u} {wd} lb' s≤ hu u≤ =
  wit (n W ℕ.+ k) s' lb'
    (H-up {x ∙ npow (n W ℕ.+ k) a} {(r + nq (n W) * s W) + nq k * u} {(r + nq k * wd) + nq (n W ℕ.+ k) * s'}
      (H-cong {(x ∙ npow (n W) a) ∙ npow k a} {x ∙ npow (n W ℕ.+ k) a} {(r + nq (n W) * s W) + nq k * u}
         (trans (assoc x _ _) (∙-cong refl (sym (npow-add (n W) k a))))
         (H-add {x ∙ npow (n W) a} {npow k a} {r + nq (n W) * s W} {nq k * u} (h W) (H-npow {a} {u} k hu)))
      (sync-ineq r (n W) k (s W) s' u wd s≤ u≤))

-- Smallness of the bracket.
-- shrinkⁿ n w ≤ 3w / (3 + n), so the Archimedean property of ℚ makes N · shrinkⁿ n w ≤ δ.
private
  three : ℚ
  three = 1ℚ + (1ℚ + 1ℚ)

  nq≡ : ∀ n → nq n ≡ ℕ→ℚ n
  nq≡ zero = ≡-refl
  nq≡ (suc n) = cong (1ℚ +_) (nq≡ n)

  nn* : ∀ {c w} → 0ℚ ≤ c → 0ℚ ≤ w → 0ℚ ≤ c * w
  nn* {c} {w} 0≤c 0≤w = ≤-trans (≤-reflexive (≡-sym (z c))) (*-monoˡ-≤-nonNeg c {{nonNegative 0≤c}} 0≤w)
    where z : ∀ c → c * 0ℚ ≡ 0ℚ
          z = solve-∀

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ 0≤a 0≤b = ≤-trans (≤-reflexive (≡-sym (+-identityˡ 0ℚ))) (+-mono-≤ 0≤a 0≤b)

  le-add : ∀ {a q} → 0ℚ ≤ q → a ≤ a + q
  le-add {a} {q} 0≤q = ≤-trans (≤-reflexive (≡-sym (+-identityʳ a))) (+-mono-≤ (≤-refl {a}) 0≤q)

  0≤half : 0ℚ ≤ ½
  0≤half = nonNegative⁻¹ ½

  shrink-nn : ∀ {w} → 0ℚ ≤ w → 0ℚ ≤ shrink w
  shrink-nn 0≤w = nn+ (nn* 0≤half 0≤w) (nn* 0≤half (nn* 0≤half 0≤w))

  shrink-≤ : ∀ {w} → 0ℚ ≤ w → shrink w ≤ w
  shrink-≤ {w} 0≤w = ≤-trans (le-add {shrink w} (nn* 0≤half (nn* 0≤half 0≤w))) (≤-reflexive (eq w))
    where eq : ∀ w → shrink w + ½ * (½ * w) ≡ w
          eq = solve-∀

  shrinkⁿ-bounds : ∀ n w → 0ℚ ≤ w → (0ℚ ≤ shrinkⁿ n w) × (shrinkⁿ n w ≤ w)
  shrinkⁿ-bounds zero w 0≤w = 0≤w , ≤-refl
  shrinkⁿ-bounds (suc n) w 0≤w with shrinkⁿ-bounds n (shrink w) (shrink-nn 0≤w)
  ... | 0≤e , e≤ = 0≤e , ≤-trans e≤ (shrink-≤ 0≤w)

  shrinkⁿ-decay : ∀ n w → 0ℚ ≤ w → shrinkⁿ n w * (three + nq n) ≤ three * w
  shrinkⁿ-decay zero w 0≤w = ≤-reflexive (solve-∀′ w)
    where solve-∀′ : ∀ w → w * (three + 0ℚ) ≡ three * w
          solve-∀′ = solve-∀
  shrinkⁿ-decay (suc n) w 0≤w =
    ≤-trans (≤-reflexive (split (shrinkⁿ n (shrink w)) (nq n)))
      (≤-trans (+-mono-≤ ih (proj₂ (shrinkⁿ-bounds n (shrink w) (shrink-nn 0≤w))))
               (≤-reflexive (comb w)))
    where
      ih = shrinkⁿ-decay n (shrink w) (shrink-nn 0≤w)
      split : ∀ e q → e * (three + (1ℚ + q)) ≡ e * (three + q) + e
      split = solve-∀
      comb : ∀ w → three * shrink w + shrink w ≡ three * w
      comb = solve-∀

-- A bracket whose width times N is at most δ, for any N and δ > 0.
-- Needs a lower bound s0 of a and an available cost u0 of a.
small-bracket : ∀ {a s0 u0} N δ → 0ℚ < δ → LowerBound a s0 → C a u0 →
  ¬¬ Σ ℚ (λ s → Σ ℚ (λ u → Σ ℚ (λ wd →
       (s0 ≤ s) × LowerBound a s × C a u × (u ≤ s + wd) × (0ℚ ≤ wd) × (nq N * wd ≤ δ))))
small-bracket {a} {s0} {u0} N δ 0<δ lb cu =
  ¬¬-map fin (bisect {a} {s0} {u0} {w0} {{posw0}} bn lb cu u0≤)
  where
    s0≤u0 : s0 ≤ u0
    s0≤u0 = lb u0 (C⇒H {a} cu)
    d : ℚ
    d = u0 + - s0
    0≤d : 0ℚ ≤ d
    0≤d = ≤-trans (≤-reflexive (≡-sym (+-inverseʳ s0))) (+-mono-≤ s0≤u0 (≤-refl { - s0}))
    w0 : ℚ
    w0 = 1ℚ + d
    0≤1 : 0ℚ ≤ 1ℚ
    0≤1 = nonNegative⁻¹ 1ℚ
    0≤w0 : 0ℚ ≤ w0
    0≤w0 = nn+ 0≤1 0≤d
    posw0 : Positive w0
    posw0 = pos+nonNeg⇒pos 1ℚ d {{nonNegative 0≤d}}
    u0≤ : u0 ≤ s0 + w0
    u0≤ = ≤-trans (le-add {u0} 0≤1) (≤-reflexive (eq s0 u0))
      where eq : ∀ s u → u + 1ℚ ≡ s + (1ℚ + (u + - s))
            eq = solve-∀
    K : ℚ
    K = three * (nq N * w0)
    arch = ℚ-arch δ K 0<δ
    bn : ℕ
    bn = suc (proj₁ arch)
    K≤ : K ≤ nq bn * δ
    K≤ = ≤-trans (proj₂ arch) (≤-reflexive (cong (_* δ) (≡-sym (nq≡ bn))))
    T : ℚ
    T = three + nq bn
    posT : Positive T
    posT = pos+nonNeg⇒pos three (nq bn) {{nq-nn bn}}
    0≤δ : 0ℚ ≤ δ
    0≤δ = <⇒≤ 0<δ
    0≤three : 0ℚ ≤ three
    0≤three = nn+ 0≤1 (nn+ 0≤1 0≤1)
    e : ℚ
    e = shrinkⁿ bn w0
    0≤e : 0ℚ ≤ e
    0≤e = proj₁ (shrinkⁿ-bounds bn w0 0≤w0)
    small : nq N * e ≤ δ
    small = *-cancelʳ-≤-pos T {{posT}}
      (≤-trans (≤-reflexive (r1 (nq N) e T))
        (≤-trans (*-monoˡ-≤-nonNeg (nq N) {{nq-nn N}} (shrinkⁿ-decay bn w0 0≤w0))
          (≤-trans (≤-reflexive (r2 (nq N) w0))
            (≤-trans K≤ (≤-trans (le-add {nq bn * δ} (nn* 0≤δ 0≤three)) (≤-reflexive (r3 (nq bn) δ)))))))
      where
        r1 : ∀ q e T → (q * e) * T ≡ q * (e * T)
        r1 = solve-∀
        r2 : ∀ q w → q * (three * w) ≡ three * (q * w)
        r2 = solve-∀
        r3 : ∀ q δ → q * δ + δ * three ≡ δ * (three + q)
        r3 = solve-∀
    fin : Bracket a s0 e → Σ ℚ (λ s → Σ ℚ (λ u → Σ ℚ (λ wd →
            (s0 ≤ s) × LowerBound a s × C a u × (u ≤ s + wd) × (0ℚ ≤ wd) × (nq N * wd ≤ δ))))
    fin (s , u , s0≤s , lbs , cu' , u≤) = s , u , e , s0≤s , lbs , cu' , u≤ , 0≤e , small

x≤x⊔y : ∀ x y → x ≤ x ⊔ y
x≤x⊔y x y with ≤-total x y
... | inj₁ x≤y = ≤-trans x≤y (≤-reflexive (≡-sym (p≤q⇒p⊔q≡q x≤y)))
... | inj₂ y≤x = ≤-reflexive (≡-sym (p≥q⇒p⊔q≡p y≤x))

x≤y⊔x : ∀ x y → x ≤ y ⊔ x
x≤y⊔x x y with ≤-total y x
... | inj₁ y≤x = ≤-reflexive (≡-sym (p≤q⇒p⊔q≡q y≤x))
... | inj₂ x≤y = ≤-trans x≤y (≤-reflexive (≡-sym (p≥q⇒p⊔q≡p x≤y)))

-- Finite maxima: a common catalyst count and a common lower bound.
maxℕ : ∀ {m} (f : Fin m → ℕ) → Σ ℕ (λ N → ∀ i → f i ℕ.≤ N)
maxℕ {zero} f = 0 , λ ()
maxℕ {suc m} f with maxℕ (λ i → f (Fin.suc i))
... | N' , le = f Fin.zero ℕ.⊔ N' ,
  (λ { Fin.zero → NP.m≤m⊔n _ _ ; (Fin.suc i) → NP.≤-trans (le i) (NP.n≤m⊔n _ _) })

maxLB : ∀ {a m} (f : Fin m → ℚ) → (∀ i → LowerBound a (f i)) → ∀ {s0} → LowerBound a s0 →
        Σ ℚ (λ S → LowerBound a S × s0 ≤ S × (∀ i → f i ≤ S))
maxLB {m = zero} f lbf {s0} lb0 = s0 , lb0 , ≤-refl , λ ()
maxLB {m = suc m} f lbf lb0 with maxLB (λ i → f (Fin.suc i)) (λ i → lbf (Fin.suc i)) lb0
... | S' , lbS' , s0≤ , le =
  f Fin.zero ⊔ S' , (λ u hu → ⊔-lub (lbf Fin.zero u hu) (lbS' u hu)) ,
  ≤-trans s0≤ (x≤y⊔x S' (f Fin.zero)) ,
  (λ { Fin.zero → x≤x⊔y (f Fin.zero) S' ; (Fin.suc i) → ≤-trans (le i) (x≤y⊔x S' (f Fin.zero)) })

-- A finite rule x ≤ (yᵢ , σᵢ): valid for every catalyst w and offset t.
record Rule (m : ℕ) : Set (c ⊔ˡ p) where
  field
    tgt : Carrier
    cost : ℚ
    ys : Fin m → Carrier
    prices : Fin m → ℚ
    valid : ∀ w t → (∀ i → H (ys i ∙ w) (prices i + t)) → H (tgt ∙ w) (cost + t)

private
  wit-count : ∀ {a x r N} (W : Wit a x r) → n W ≡ N → H (x ∙ npow N a) (r + nq N * s W)
  wit-count W ≡-refl = h W

  nq-≤ : ∀ {n k N} → n ℕ.+ k ≡ N → nq k ≤ nq N
  nq-≤ {n} {k} ≡-refl =
    ≤-trans (≤-reflexive (≡-sym (+-identityˡ (nq k))))
      (≤-trans (+-mono-≤ (nonNegative⁻¹ (nq n) {{nq-nn n}}) (≤-refl {nq k})) (≤-reflexive (≡-sym (nq-add n k))))

  prem-ineq : ∀ pr t qk qN wd s' → qk * wd ≤ qN * wd →
    ((pr + t) + qk * wd) + qN * s' ≤ pr + ((t + qN * wd) + qN * s')
  prem-ineq pr t qk qN wd s' le =
    ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {pr + t}) le) (≤-refl {qN * s'})) (≤-reflexive (eq pr t qN wd s'))
    where eq : ∀ pr t qN wd s' → ((pr + t) + qN * wd) + qN * s' ≡ pr + ((t + qN * wd) + qN * s')
          eq = solve-∀

  fin-ineq : ∀ co t qN wd s' δ → qN * wd ≤ δ →
    co + ((t + qN * wd) + qN * s') ≤ ((co + t) + δ) + qN * s'
  fin-ineq co t qN wd s' δ le =
    ≤-trans (≤-reflexive (eq co t qN wd s'))
      (+-mono-≤ (+-mono-≤ (≤-refl {co + t}) le) (≤-refl {qN * s'}))
    where eq : ∀ co t qN wd s' → co + ((t + qN * wd) + qN * s') ≡ ((co + t) + qN * wd) + qN * s'
          eq = solve-∀

-- (b) Common-catalyst synchronisation.  If every premise of a valid rule has a P-witness,
-- then for every δ > 0 the conclusion has a P-witness at slack δ, with one catalyst count N
-- and one lower bound for all premises.  Needs a lower bound s0 and an available cost u0 of a.
rule-sync : ∀ {a m} (ρ : Rule m) {s0 u0} → LowerBound a s0 → C a u0 → ∀ w t →
  (∀ i → Wit a (Rule.ys ρ i ∙ w) (Rule.prices ρ i + t)) → ∀ δ → 0ℚ < δ →
  ¬¬ Wit a (Rule.tgt ρ ∙ w) ((Rule.cost ρ + t) + δ)
rule-sync {a} {m} ρ {s0} {u0} lb0 cu0 w t W δ 0<δ
  with maxℕ (λ i → n (W i)) | maxLB (λ i → s (W i)) (λ i → lb (W i)) lb0
... | N , n≤N | S , lbS , s0≤S , s≤S = ¬¬-map go (small-bracket {a} {S} {u0} N δ 0<δ lbS cu0)
  where
    go : Σ ℚ (λ s → Σ ℚ (λ u → Σ ℚ (λ wd →
           (S ≤ s) × LowerBound a s × C a u × (u ≤ s + wd) × (0ℚ ≤ wd) × (nq N * wd ≤ δ)))) →
         Wit a (Rule.tgt ρ ∙ w) ((Rule.cost ρ + t) + δ)
    go (s' , u , wd , S≤s' , lb' , cu' , u≤ , 0≤wd , sm) =
      wit N s' lb'
        (H-up {(Rule.tgt ρ ∙ w) ∙ npow N a} {Rule.cost ρ + ((t + nq N * wd) + nq N * s')}
              {((Rule.cost ρ + t) + δ) + nq N * s'}
          (H-cong {Rule.tgt ρ ∙ (w ∙ npow N a)} {(Rule.tgt ρ ∙ w) ∙ npow N a} {Rule.cost ρ + ((t + nq N * wd) + nq N * s')}
             (sym (assoc (Rule.tgt ρ) w (npow N a)))
             (Rule.valid ρ (w ∙ npow N a) ((t + nq N * wd) + nq N * s') prem))
          (fin-ineq (Rule.cost ρ) t (nq N) wd s' δ sm))
      where
        prem : ∀ i → H (Rule.ys ρ i ∙ (w ∙ npow N a)) (Rule.prices ρ i + ((t + nq N * wd) + nq N * s'))
        prem i with NP.m≤n⇒∃[o]m+o≡n (n≤N i)
        ... | k , eq =
          H-up {Rule.ys ρ i ∙ (w ∙ npow N a)} {((Rule.prices ρ i + t) + nq k * wd) + nq N * s'}
               {Rule.prices ρ i + ((t + nq N * wd) + nq N * s')}
            (H-cong {(Rule.ys ρ i ∙ w) ∙ npow N a} {Rule.ys ρ i ∙ (w ∙ npow N a)} {((Rule.prices ρ i + t) + nq k * wd) + nq N * s'} (assoc (Rule.ys ρ i) w (npow N a))
               (wit-count (sync (W i) k lb' (≤-trans (s≤S i) S≤s') (C⇒H {a} cu') u≤) eq))
            (prem-ineq (Rule.prices ρ i) t (nq k) (nq N) wd s'
               (*-monoʳ-≤-nonNeg wd {{nonNegative 0≤wd}} (nq-≤ {n (W i)} {k} eq)))

-- P-witnesses are closed under the monoid operations (no ¬¬ needed).
wit-up : ∀ {a x r r'} → Wit a x r → r ≤ r' → Wit a x r'
wit-up {a} {x} {r} {r'} W le =
  wit (n W) (s W) (lb W) (H-up {x ∙ npow (n W) a} {r + nq (n W) * s W} {r' + nq (n W) * s W} (h W)
                              (+-mono-≤ le (≤-refl {nq (n W) * s W})))

wit-cong : ∀ {a x y r} → x ≈ y → Wit a x r → Wit a y r
wit-cong {a} {x} {y} {r} x≈y W =
  wit (n W) (s W) (lb W) (H-cong {x ∙ npow (n W) a} {y ∙ npow (n W) a} {r + nq (n W) * s W} (∙-cong x≈y refl) (h W))

wit-add : ∀ {a x y r q} → Wit a x r → Wit a y q → Wit a (x ∙ y) (r + q)
wit-add {a} {x} {y} {r} {q} W V =
  wit (n W ℕ.+ n V) S lbS
    (H-up {(x ∙ y) ∙ npow (n W ℕ.+ n V) a} {(r + nq (n W) * s W) + (q + nq (n V) * s V)}
          {(r + q) + nq (n W ℕ.+ n V) * S}
      (H-cong {(x ∙ npow (n W) a) ∙ (y ∙ npow (n V) a)} {(x ∙ y) ∙ npow (n W ℕ.+ n V) a}
        {(r + nq (n W) * s W) + (q + nq (n V) * s V)}
        (trans (medial x (npow (n W) a) y (npow (n V) a)) (∙-cong refl (sym (npow-add (n W) (n V) a))))
        (H-add {x ∙ npow (n W) a} {y ∙ npow (n V) a} {r + nq (n W) * s W} {q + nq (n V) * s V} (h W) (h V)))
      ineq)
  where
    S : ℚ
    S = s W ⊔ s V
    lbS : LowerBound a S
    lbS u hu = ⊔-lub (lb W u hu) (lb V u hu)
    ineq : (r + nq (n W) * s W) + (q + nq (n V) * s V) ≤ (r + q) + nq (n W ℕ.+ n V) * S
    ineq = ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {r}) (*-monoˡ-≤-nonNeg (nq (n W)) {{nq-nn (n W)}} (x≤x⊔y (s W) (s V))))
                             (+-mono-≤ (≤-refl {q}) (*-monoˡ-≤-nonNeg (nq (n V)) {{nq-nn (n V)}} (x≤y⊔x (s V) (s W)))))
             (≤-reflexive (≡-trans (eq r q (nq (n W)) (nq (n V)) S) (cong (λ z → (r + q) + z * S) (≡-sym (nq-add (n W) (n V))))))
      where eq : ∀ r q a b S → (r + a * S) + (q + b * S) ≡ (r + q) + (a + b) * S
            eq = solve-∀

-- Roots.
private
  rp : ℕ → Carrier → Carrier
  rp = rep M

  rep-∙ : ∀ k x y → rp k (x ∙ y) ≈ rp k x ∙ rp k y
  rep-∙ zero x y = refl
  rep-∙ (suc k) x y = trans (∙-cong refl (rep-∙ k x y)) (medial x y (rp k x) (rp k y))

  rep-pow : ∀ k m x → rp k (npow m x) ≈ npow (suc k ℕ.* m) x
  rep-pow zero m x = reflexive (cong (λ z → npow z x) (≡-sym (NP.+-identityʳ m)))
  rep-pow (suc k) m x = trans (∙-cong refl (rep-pow k m x)) (sym (npow-add m (suc k ℕ.* m) x))

  nq-mul : ∀ j m → nq (j ℕ.* m) ≡ nq j * nq m
  nq-mul zero m = zero-mul (nq m)
  nq-mul (suc j) m = ≡-trans (nq-add m (j ℕ.* m)) (≡-trans (cong (nq m +_) (nq-mul j m)) (eq (nq j) (nq m)))
    where eq : ∀ a b → b + a * b ≡ (1ℚ + a) * b
          eq = solve-∀

  root-ineq : ∀ (K r δ qn s' A : ℚ) → A ≤ K * (½ * δ) →
    ((K * r + K * (½ * δ)) + A) + (K * qn) * s' ≤ K * ((r + δ) + qn * s')
  root-ineq K r δ qn s' A le =
    ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {K * r + K * (½ * δ)}) le) (≤-refl {(K * qn) * s'})) (≤-reflexive (eq K r δ qn s'))
    where eq : ∀ (K r δ qn s' : ℚ) → ((K * r + K * (½ * δ)) + K * (½ * δ)) + (K * qn) * s' ≡ K * ((r + δ) + qn * s')
          eq = solve-∀

-- Root rule for P-witnesses: a witness for x^(k+1) at (k+1) r + (k+1) δ/2 gives, under ¬¬,
-- a witness for x at r + δ.  The catalyst count n becomes (k+1) n for x^(k+1).
wit-root : ∀ {a x r s0 u0} → LowerBound a s0 → C a u0 → ∀ k δ .{{_ : Positive δ}} →
           Wit a (rp k x) (nq (suc k) * r + nq (suc k) * (½ * δ)) → ¬¬ Wit a x (r + δ)
wit-root {a} {x} {r} {s0} {u0} lb0 cu0 k δ W =
  ¬¬-map go (small-bracket {a} {s W} {u0} (n W) (½ * δ) (positive⁻¹ (½ * δ) {{pos*pos⇒pos ½ δ}}) (lb W) cu0)
  where
    K : ℚ
    K = nq (suc k)
    go : Σ ℚ (λ s' → Σ ℚ (λ u → Σ ℚ (λ wd →
           (s W ≤ s') × LowerBound a s' × C a u × (u ≤ s' + wd) × (0ℚ ≤ wd) × (nq (n W) * wd ≤ ½ * δ)))) →
         Wit a x (r + δ)
    go (s' , u , wd , s≤s' , lb' , cu' , u≤ , 0≤wd , sm) =
      wit (n W) s' lb'
        (H-root {x ∙ npow (n W) a} {(r + δ) + nq (n W) * s'} k
          (H-up {rp k (x ∙ npow (n W) a)} {cost} {K * ((r + δ) + nq (n W) * s')}
            (H-cong {rp k x ∙ npow (suc k ℕ.* n W) a} {rp k (x ∙ npow (n W) a)} {cost}
              (trans (∙-cong refl (sym (rep-pow k (n W) a))) (sym (rep-∙ k x (npow (n W) a))))
              (h W2))
            (≤-trans (≤-reflexive (cong (λ z → ((K * r + K * (½ * δ)) + nq (k ℕ.* n W) * wd) + z * s') (nq-mul (suc k) (n W))))
                     (root-ineq K r δ (nq (n W)) s' (nq (k ℕ.* n W) * wd) A≤))))
      where
        W2 : Wit a (rp k x) ((K * r + K * (½ * δ)) + nq (k ℕ.* n W) * wd)
        W2 = sync W (k ℕ.* n W) lb' s≤s' (C⇒H {a} cu') u≤
        cost : ℚ
        cost = (((K * r + K * (½ * δ)) + nq (k ℕ.* n W) * wd) + nq (n W ℕ.+ k ℕ.* n W) * s')
        A≤ : nq (k ℕ.* n W) * wd ≤ K * (½ * δ)
        A≤ = ≤-trans (*-monoʳ-≤-nonNeg wd {{nonNegative 0≤wd}} (nq-≤ {n W} {k ℕ.* n W} {suc k ℕ.* n W} ≡-refl))
               (≤-trans (≤-reflexive (cong (_* wd) (nq-mul (suc k) (n W))))
                 (≤-trans (≤-reflexive (assoc* K (nq (n W)) wd))
                          (*-monoˡ-≤-nonNeg K {{nq-nn (suc k)}} sm)))
          where assoc* : ∀ (K q w : ℚ) → (K * q) * w ≡ K * (q * w)
                assoc* = solve-∀

-- Root and lower bounds: if s is a lower bound of a and H (aᵐ⁺¹) ρ0, then (m+1) s ≤ ρ0.
-- (The (m+1)st root of ρ0 is available for a, so it is at least s.)
private
  rep-npow : ∀ m x → rp m x ≈ x ∙ npow m x
  rep-npow zero x = sym (identityʳ x)
  rep-npow (suc m) x = ∙-cong refl (rep-npow m x)

root-lb : ∀ {a m s ρ0} → LowerBound a s → H (npow (suc m) a) ρ0 → nq (suc m) * s ≤ ρ0
root-lb {a} {m} {s} {ρ0} lbs hρ0 =
  ≤-trans (*-monoˡ-≤-nonNeg K {{pos⇒nonNeg K {{posK}}}} (lbs ρ Hρ)) (≤-reflexive eq)
  where
    K : ℚ
    K = nq (suc m)
    posK : Positive K
    posK = pos+nonNeg⇒pos 1ℚ (nq m) {{nq-nn m}}
    ρ : ℚ
    ρ = (1/_ K {{pos⇒nonZero K {{posK}}}}) * ρ0
    eq : K * ρ ≡ ρ0
    eq = ≡-trans (≡-sym (*-assoc K (1/_ K {{pos⇒nonZero K {{posK}}}}) ρ0))
           (≡-trans (cong (_* ρ0) (*-inverseʳ K {{pos⇒nonZero K {{posK}}}})) (*-identityˡ ρ0))
    Hρ : H a ρ
    Hρ = H-root {a} {ρ} m
           (H-up {rp m a} {ρ0} {K * ρ}
              (H-cong {npow (suc m) a} {rp m a} {ρ0} (sym (rep-npow m a)) hρ0)
              (≤-reflexive (≡-sym eq)))

-- The P-saturation Hp x r = ∀ δ > 0. ¬¬ Wit x (r + δ) is a cost relation containing H.
module PSat {a : Carrier} {s0 u0 : ℚ} (lb0 : LowerBound a s0) (cu0 : C a u0) where

  Hp : Carrier → ℚ → Set (c ⊔ˡ p)
  Hp x r = ∀ δ .{{_ : Positive δ}} → ¬¬ Wit a x (r + δ)

  private
    half : ∀ δ .{{_ : Positive δ}} → Positive (½ * δ)
    half δ = pos*pos⇒pos ½ δ

    posK : ∀ k → Positive (nq (suc k))
    posK k = pos+nonNeg⇒pos 1ℚ (nq k) {{nq-nn k}}

    join : ∀ r q δ → (r + ½ * δ) + (q + ½ * δ) ≡ (r + q) + δ
    join = solve-∀

    zero-term : ∀ q s → q + 0ℚ * s ≡ q
    zero-term = solve-∀

    uni : ∀ δ s → δ ≡ (0ℚ + δ) + 0ℚ * s
    uni = solve-∀

  H⊆Hp : ∀ {x r} → H x r → Hp x r
  H⊆Hp {x} {r} hx δ =
    ¬¬-map (λ (cx : C x (r + δ)) →
              wit 0 s0 lb0 (H-cong {x} {x ∙ ε} {(r + δ) + 0ℚ * s0} (sym (identityʳ x))
                              (H-up {x} {r + δ} {(r + δ) + 0ℚ * s0} (C⇒H {x} cx)
                                    (≤-reflexive (≡-sym (zero-term (r + δ) s0))))))
           (hx δ)

  Hp-cong : ∀ {x y r} → x ≈ y → Hp x r → Hp y r
  Hp-cong x≈y hx δ = ¬¬-map (wit-cong x≈y) (hx δ)

  Hp-up : ∀ {x r r'} → Hp x r → r ≤ r' → Hp x r'
  Hp-up {x} {r} {r'} hx le δ = ¬¬-map (λ W → wit-up W (+-mono-≤ le (≤-refl {δ}))) (hx δ)

  Hp-unit : Hp ε 0ℚ
  Hp-unit δ =
    ¬¬-return (wit 0 s0 lb0 (H-cong {ε} {ε ∙ ε} {(0ℚ + δ) + 0ℚ * s0} (sym (identityˡ ε))
      (H-up {ε} {0ℚ} {(0ℚ + δ) + 0ℚ * s0} H-unit
            (≤-trans (<⇒≤ (positive⁻¹ δ)) (≤-reflexive (uni δ s0))))))

  Hp-add : ∀ {x y r q} → Hp x r → Hp y q → Hp (x ∙ y) (r + q)
  Hp-add {x} {y} {r} {q} hx hy δ =
    ¬¬-map (λ { (W , V) → wit-up (wit-add W V) (≤-reflexive (join r q δ)) })
           (¬¬-pair (hx (½ * δ) {{half δ}}) (hy (½ * δ) {{half δ}}))

  Hp-root : ∀ {x r} k → Hp (rp k x) (nq (suc k) * r) → Hp x r
  Hp-root {x} {r} k hk δ =
    ¬¬-bind (hk (nq (suc k) * (½ * δ)) {{pos*pos⇒pos (nq (suc k)) {{posK k}} (½ * δ) {{half δ}}}})
            (wit-root {a} {x} {r} {s0} {u0} lb0 cu0 k δ)

  saturationP : CostRelation M (c ⊔ˡ p)
  saturationP = record
    { C = Hp
    ; cong = λ {x} {y} {r} → Hp-cong {x} {y} {r}
    ; up = λ {x} {r} {s} → Hp-up {x} {r} {s}
    ; unit = Hp-unit
    ; add = λ {x} {y} {r} {s} → Hp-add {x} {y} {r} {s}
    ; root = λ {x} {r} → Hp-root {x} {r}
    }

  -- (c) Persistence of lower bounds of the new generator a.
  private
    cancel-ineq : ∀ K S s r → (1ℚ + K) * S ≤ r + K * s → s ≤ S → NonNegative K → S ≤ r
    cancel-ineq K S s r le s≤S nnK =
      ≤-trans (≤-reflexive (eq1 K S))
        (≤-trans (+-mono-≤ le (≤-refl { - (K * S) }))
          (≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {r}) (*-monoˡ-≤-nonNeg K {{nnK}} s≤S)) (≤-refl { - (K * S) }))
                   (≤-reflexive (eq2 K S r))))
      where eq1 : ∀ K S → S ≡ (1ℚ + K) * S + - (K * S)
            eq1 = solve-∀
            eq2 : ∀ K S r → (r + K * S) + - (K * S) ≡ r
            eq2 = solve-∀

    gap : ∀ u t → u < t → 0ℚ < ½ * (t + - u)
    gap u t u<t = positive⁻¹ (½ * (t + - u)) {{pos*pos⇒pos ½ (t + - u) {{positive 0<d}}}}
      where 0<d : 0ℚ < t + - u
            0<d = ≤-<-trans (≤-reflexive (≡-sym (+-inverseʳ u))) (+-mono-<-≤ u<t (≤-refl { - u }))

    dd : ∀ u t → t + - u ≡ ½ * (t + - u) + ½ * (t + - u)
    dd = solve-∀

    close-gap : ∀ u t h → 0ℚ < h → t + - u ≡ h + h → t ≤ u + h → ⊥
    close-gap u t h 0<h d≡ t≤ =
      <-irrefl ≡-refl
        (<-≤-trans (≤-<-trans (≤-reflexive (≡-sym (+-identityʳ h))) (+-mono-≤-< (≤-refl {h}) 0<h))
                   (≤-trans (≤-reflexive (≡-sym d≡))
                     (≤-trans (+-mono-≤ t≤ (≤-refl { - u })) (≤-reflexive (eqq u h)))))
      where eqq : ∀ u h → (u + h) + - u ≡ h
            eqq = solve-∀

  lb-persist : ∀ {t} → LowerBound a t → ∀ u → Hp a u → t ≤ u
  lb-persist {t} lbt u hu with t ≤? u
  ... | yes t≤u = t≤u
  ... | no ¬t≤u = ⊥-elim (hu δ absurd)
    where
      u<t : u < t
      u<t = ≰⇒> ¬t≤u
      δ : ℚ
      δ = ½ * (t + - u)
      0<δ : 0ℚ < δ
      0<δ = gap u t u<t
      instance posδ : Positive δ
      posδ = positive 0<δ
      absurd : Wit a a (u + δ) → ⊥
      absurd W = close-gap u t δ 0<δ (dd u t) t≤
        where
          S : ℚ
          S = s W ⊔ t
          lbS : LowerBound a S
          lbS v hv = ⊔-lub (lb W v hv) (lbt v hv)
          rl : (1ℚ + nq (n W)) * S ≤ (u + δ) + nq (n W) * s W
          rl = root-lb {a} {n W} {S} lbS (h W)
          S≤ : S ≤ u + δ
          S≤ = cancel-ineq (nq (n W)) S (s W) (u + δ) rl (x≤x⊔y (s W) t) (nq-nn (n W))
          t≤ : t ≤ u + δ
          t≤ = ≤-trans (x≤y⊔x t (s W)) S≤

  LowerBound' : Carrier → ℚ → Set (c ⊔ˡ p)
  LowerBound' z s = ∀ u → Hp z u → s ≤ u

  Pinned' : Carrier → Set (c ⊔ˡ p)
  Pinned' z = ∀ s → LowerBound' z s → ∀ {x r t} → r ≤ t + s → Hp (x ∙ z) r → Hp x t

  private
    swap : ∀ x y z → (x ∙ y) ∙ z ≈ (x ∙ z) ∙ y
    swap x y z = trans (assoc x y z) (trans (∙-cong refl (comm y z)) (sym (assoc x z y)))

  -- An old pinned catalyst stays pinned: cancel it inside each witness.
  pinned-persist : ∀ {y} → Pinned y → Pinned' y
  pinned-persist {y} py σ lbs {x} {r} {t} le hxy δ =
    ¬¬-map go (hxy δ)
    where
      lbH : LowerBound y σ
      lbH u hu = lbs u (H⊆Hp {y} {u} hu)
      re : ∀ t σ δ m → (t + σ + δ) + m ≡ ((t + δ) + m) + σ
      re = solve-∀
      go : Wit a (x ∙ y) (r + δ) → Wit a x (t + δ)
      go W = wit (n W) (s W) (lb W)
        (py σ lbH {x ∙ npow (n W) a} {(r + δ) + nq (n W) * s W} {(t + δ) + nq (n W) * s W}
            (≤-trans (+-mono-≤ (+-mono-≤ le (≤-refl {δ})) (≤-refl { nq (n W) * s W }))
                     (≤-reflexive (re t σ δ (nq (n W) * s W))))
            (H-cong {(x ∙ y) ∙ npow (n W) a} {(x ∙ npow (n W) a) ∙ y} {(r + δ) + nq (n W) * s W} (swap x y (npow (n W) a)) (h W)))

  -- The new catalyst a is pinned for P-saturation: one more copy of a, priced at max(s, σ).
  pinned-new : Pinned' a
  pinned-new σ lbs {x} {r} {t} le hxa δ = ¬¬-map go (hxa δ)
    where
      lbσ : LowerBound a σ
      lbσ u hu = lbs u (H⊆Hp {a} {u} hu)
      go : Wit a (x ∙ a) (r + δ) → Wit a x (t + δ)
      go W = wit (ℕ.suc (n W)) S lbS
        (H-cong {(x ∙ a) ∙ npow (n W) a} {x ∙ npow (ℕ.suc (n W)) a} {(t + δ) + nq (ℕ.suc (n W)) * S}
                (assoc x a (npow (n W) a))
                (H-up {(x ∙ a) ∙ npow (n W) a} {(r + δ) + nq (n W) * s W} {(t + δ) + nq (ℕ.suc (n W)) * S}
                      (h W) bound))
        where
          S : ℚ
          S = s W ⊔ σ
          lbS : LowerBound a S
          lbS v hv = ⊔-lub (lb W v hv) (lbσ v hv)
          K : ℚ
          K = nq (n W)
          bound : (r + δ) + K * s W ≤ (t + δ) + (1ℚ + K) * S
          e1 : ∀ t σ δ m → ((t + σ) + δ) + m ≡ ((t + δ) + m) + σ
          e1 = solve-∀
          e2 : ∀ t δ K S → ((t + δ) + K * S) + S ≡ (t + δ) + (1ℚ + K) * S
          e2 = solve-∀
          bound = ≤-trans (+-mono-≤ (+-mono-≤ le (≤-refl {δ})) (*-monoˡ-≤-nonNeg K {{nq-nn (n W)}} (x≤x⊔y (s W) σ)))
                    (≤-trans (≤-reflexive (e1 t σ δ (K * S)))
                      (≤-trans (+-mono-≤ (≤-refl { (t + δ) + K * S }) (x≤y⊔x σ (s W)))
                               (≤-reflexive (e2 t δ K S))))
