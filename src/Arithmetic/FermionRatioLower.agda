{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionRatioLower where

-- Cleared ratio theorem for the fermionic state count
-- (fermionic-state-count-C2-reviewed.md §6), lower half (ii).
--
-- With D*(H) = Arithmetic.FermionModeMonotone.Dstar H, C = p f - e > 0 and X = ⌊p²H/q²⌋
-- (expressed as p²H < q²(X+1)):
--
--   ratio-lower   D*(H)^C ≤ D*(X)^(q f)   for  H ≥ (q s)⁴ · hh j,
--
-- where s is any natural with q s e = p f + g (g ≥ 0), e.g. s = ⌈p f/(q e)⌉, and
-- j = j₀ ((q s + 1) C) ((p s)(q f)).  The roles of the two sides of
-- `FermionRatio.ratio-block` are exchanged: a = p s, b = q s + 1, A = q f, B = C,
-- Δ = g + e.  The threshold differs from the report's: m = ⌊√(X/(a²h))⌋ is used
-- with the strict inequality p²H < q²(X+1), which gives H < (q s (m+1))²h directly.

open import Arithmetic.RatioCore
open import Arithmetic.FermionRatio using (hh; ratio-block)
open import Arithmetic.FermionModeMonotone using (Dstar)
open import Data.Nat.DivMod using (_/_; _%_; m%n<n; m≡m%n+[m/n]*n)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; _+_; _*_; _^_; _≤_; _<_; NonZero)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Data.Product.Base using (_×_; _,_; ∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

private
  nz : ∀ {n} → 0 < n → NonZero n
  nz (s≤s _) = _

  pos : ∀ {a b} → 0 < a → 0 < b → 0 < a * b
  pos {a} {b} 0<a 0<b = ≤-trans 0<a (m≤m*n a b {{nz 0<b}})

  eqH : ∀ p s m h → (p * s * m) * ((p * s * m) * h) ≡ m * m * (p * s * (p * s) * h)
  eqH = solve-∀

  eqX : ∀ p q s m h → q * q * (suc m * suc m * (p * s * (p * s) * h))
                      ≡ p * p * ((q * s * suc m) * ((q * s * suc m) * h))
  eqX = solve-∀

  eqW : ∀ ps m → ps ≤ m → ps * suc m ≤ (ps + 1) * m
  eqW ps m le = ≤-trans (≤-reflexive (e1 ps m)) (≤-trans (+-monoʳ-≤ (ps * m) le) (≤-reflexive (sym (e2 ps m))))
    where e1 : ∀ ps m → ps * suc m ≡ ps * m + ps
          e1 = solve-∀
          e2 : ∀ ps m → (ps + 1) * m ≡ ps * m + m
          e2 = solve-∀

  sq-mono : ∀ {x y} z → x ≤ y → x * (x * z) ≤ y * (y * z)
  sq-mono z le = *-mono-≤ le (*-monoˡ-≤ z le)

-- Upper estimate of H from the floor relation, with s·q = qs.
H-bound : ∀ p q s m h X H → 0 < p → 0 < q →
  p * p * H < q * q * suc X → X < suc m * suc m * (p * s * (p * s) * h) →
  H < (q * s * suc m) * ((q * s * suc m) * h)
H-bound p q s m h X H 0<p 0<q Hp hi =
  *-cancelˡ-< (p * p) _ _ (<-≤-trans Hp (≤-trans (*-monoʳ-≤ (q * q) hi) (≤-reflexive (eqX p q s m h))))

-- Block choice, generic in h = hh j.
ratio-lower-j : ∀ j p q s C A g e X H → 256 ≤ j → 0 < p → 0 < q → 0 < s → 0 < g + e →
  (p * s) * A ≡ (q * s + 1) * C + (g + e) →
  (60000 * j + 2) * ((q * s + 1) * C) + (8 * j + 1) * ((p * s) * A) ≤ 16 * (j * j) * (g + e) →
  p * p * H < q * q * suc X →
  (q * s) * (q * s) * ((q * s) * (q * s) * hh j) ≤ H →
  Dstar H ^ C ≤ Dstar X ^ A
ratio-lower-j j p q s C A g e X H hj 0<p 0<q 0<s 0<Δ eq ex Hp thr =
  go (natsqrt (p * s * (p * s) * hh j) X 0<T)
  where
  0<ps : 0 < p * s
  0<ps = pos 0<p 0<s
  0<hh : 0 < hh j
  0<hh = pos (≤ᵇ⇒≤ 1 256 tt) (pos (pos (≤-trans (≤ᵇ⇒≤ 1 256 tt) hj) (≤-trans (≤ᵇ⇒≤ 1 256 tt) hj))
                                   (pos (≤-trans (≤ᵇ⇒≤ 1 256 tt) hj) (≤-trans (≤ᵇ⇒≤ 1 256 tt) hj)))
  0<T : 0 < p * s * (p * s) * hh j
  0<T = pos (pos 0<ps 0<ps) 0<hh
  0<qs : 0 < q * s
  0<qs = pos 0<q 0<s

  go : ∃[ m ] (m * m * (p * s * (p * s) * hh j) ≤ X × X < suc m * suc m * (p * s * (p * s) * hh j)) →
       Dstar H ^ C ≤ Dstar X ^ A
  go (m , lo , hi) with q * s ≤? m
  ... | no ¬le = ⊥-elim (<-irrefl refl (<-≤-trans (H-bound p q s m (hh j) X H 0<p 0<q Hp hi)
      (≤-trans (sq-mono (hh j) (*-monoʳ-≤ (q * s) (≰⇒> ¬le))) thr)))
  ... | yes le = ratio-block j m (p * s) (q * s + 1) A C (g + e) H X hj (m≤n+m 1 (q * s)) (≤-trans 0<qs le) eq ex HH XX
    where
    XX : (p * s * m) * ((p * s * m) * hh j) ≤ X
    XX = ≤-trans (≤-reflexive (eqH p s m (hh j))) lo
    HH : H ≤ ((q * s + 1) * m) * (((q * s + 1) * m) * hh j)
    HH = ≤-trans (<⇒≤ (H-bound p q s m (hh j) X H 0<p 0<q Hp hi))
           (*-mono-≤ (eqW (q * s) m le) (*-monoˡ-≤ (hh j) (eqW (q * s) m le)))

------------------------------------------------------------------------
-- Cleared ratio theorem, in terms of p, q, e, f.  C + e = p f, q s e = p f + g.

jL : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
jL p q f C s = j₀ ((q * s + 1) * C) ((p * s) * (q * f))

H₀ᴸ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
H₀ᴸ p q f C s = (q * s) * (q * s) * ((q * s) * (q * s) * hh (jL p q f C s))

private
  eqΔ : ∀ p q s e f C g → C + e ≡ p * f → q * s * e ≡ p * f + g →
    (p * s) * (q * f) ≡ (q * s + 1) * C + (g + e)
  eqΔ p q s e f C g h1 h2 = trans (e1 p q s f) (trans (cong (λ z → q * s * z) (sym h1)) (trans (e2 q s C e) (trans (cong (λ z → q * s * C + z) h2) (trans (cong (λ z → q * s * C + (z + g)) (sym h1)) (e3 q s C e g)))))
    where
    e1 : ∀ p q s f → (p * s) * (q * f) ≡ q * s * (p * f)
    e1 = solve-∀
    e2 : ∀ q s C e → q * s * (C + e) ≡ q * s * C + q * s * e
    e2 = solve-∀
    e3 : ∀ q s C e g → q * s * C + ((C + e) + g) ≡ (q * s + 1) * C + (g + e)
    e3 = solve-∀

-- Theorem (cleared ratio, lower half).  For positive p, q, s, e with C + e = p f
-- and q s e = p f + g, every H ≥ H₀ᴸ and every X with p²H < q²(X+1)
-- (e.g. X = ⌊p²H/q²⌋):
ratio-lower : ∀ p q e f C s g X H → 0 < p → 0 < q → 0 < s → 0 < e → C + e ≡ p * f → q * s * e ≡ p * f + g →
  p * p * H < q * q * suc X → H₀ᴸ p q f C s ≤ H →
  Dstar H ^ C ≤ Dstar X ^ (q * f)
ratio-lower p q e f C s g X H 0<p 0<q 0<s 0<e h1 h2 Hp thr =
  ratio-lower-j (jL p q f C s) p q s C (q * f) g e X H (j₀≥256 ((q * s + 1) * C) ((p * s) * (q * f))) 0<p 0<q 0<s
    (≤-trans 0<e (m≤n+m e g))
    (eqΔ p q s e f C g h1 h2)
    (choose-j ((q * s + 1) * C) ((p * s) * (q * f)) (g + e) (≤-trans 0<e (m≤n+m e g)))
    Hp thr

-- n ≤ n % d + (n / d)·d, strictly below (1 + n / d)·d.
floor-lt : ∀ n d → {{_ : NonZero d}} → n < d * suc (n / d)
floor-lt n d = subst (_< d * suc (n / d)) (sym (m≡m%n+[m/n]*n n d))
  (≤-trans (+-monoˡ-< ((n / d) * d) (m%n<n n d)) (≤-reflexive (e d (n / d))))
  where e : ∀ d k → d + k * d ≡ d * suc k
        e = solve-∀

-- With X = ⌊p²H/q²⌋.
ratio-lower-floor : ∀ p q e f C s g H → {{_ : NonZero (q * q)}} → 0 < p → 0 < q → 0 < s → 0 < e →
  C + e ≡ p * f → q * s * e ≡ p * f + g → H₀ᴸ p q f C s ≤ H →
  Dstar H ^ C ≤ Dstar ((p * p * H) / (q * q)) ^ (q * f)
ratio-lower-floor p q e f C s g H 0<p 0<q 0<s 0<e h1 h2 thr =
  ratio-lower p q e f C s g _ H 0<p 0<q 0<s 0<e h1 h2
    (floor-lt (p * p * H) (q * q)) thr
