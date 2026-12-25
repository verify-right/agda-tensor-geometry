{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionRatio where

-- Cleared ratio theorem for the fermionic state count
-- (fermionic-state-count-C2-reviewed.md §6), upper half.
--
-- Write D*(H) = Arithmetic.FermionModeMonotone.Dstar H (states of energy ≤ H),
-- h(j) = 256 j⁴ = k⁴ with k = 4j, j ≥ 256.  Three inputs:
--
--   (L)  D*(h)^M ≤ (k²+1)^M · D*(M²h)              Corollary 4   (FermionDstar.cor4*)
--   (U)  D*(M²h) ≤ (2^(15000k+2) · D*(h))^M        Lemma B       (FermionLemmaB.lemma-B-report)
--   (S)  2^(k²) ≤ D*(h)                             Lemma 5       (FermionLowerCount.subsets-lower*)
--
-- For positive p, q, e, f and s with f + g = s·e (g ≥ 1) put
--   a = q s,  b = p s + 1,  A = p f + e,  B = q f,  Δ = q g,   so  a A = b B + Δ.
--
-- `ratio-upper-j`  for any j ≥ 256 with (60000 j + 2)·bB + (8 j + 1)·aA ≤ 16 j²·Δ,
--                  H ≥ a²h·(ps)², and X·q² ≤ p²·H:   D*(X)^B ≤ D*(H)^A.
-- `ratio-upper`    the same with the explicit j = RatioCore.j₀ (bB) (aA).
--
-- Proved arithmetic only; the constants 15000 and 60000 are those of the report.

open import Arithmetic.RatioCore
open import Arithmetic.FermionModeMonotone using (Dstar; Dstar-mono)
open import Arithmetic.FermionDstar using (cor4*)
open import Arithmetic.FermionLemmaB using (lemma-B-report)
open import Arithmetic.FermionLowerCount using (subsets-lower*)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; _+_; _*_; _^_; _≤_; _<_; NonZero)
open import Data.Nat.Properties
open import Data.Nat.DivMod using (_/_; m/n*n≤m)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Data.Product.Base using (_×_; _,_; ∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

-- h(j) = 256 j⁴, the constant of Lemma B.
hh : ℕ → ℕ
hh j = 256 * (j * j * (j * j))

private
  nz : ∀ {n} → 0 < n → NonZero n
  nz (s≤s _) = _

  hg : ∀ j → 256 * (j * j * (j * j)) ≡ 16 * (j * j) * (16 * (j * j))
  hg = solve-∀

  YY cc : ℕ → ℕ
  YY j = 2 ^ (15000 * (4 * j) + 2)
  cc j = suc (16 * (j * j))

-- (L)
L-gen : ∀ j M → Dstar (hh j) ^ M ≤ cc j ^ M * Dstar (M * (M * hh j))
L-gen j M = cor4* M (16 * (j * j)) (hh j)
  (≤-trans (s≤s (≤-reflexive (hg j))) (≤-trans (s≤s (m≤m+n (r * r) (r + r))) (≤-reflexive (sym (e r)))))
  where
  r = 16 * (j * j)
  e : ∀ r → suc r * suc r ≡ suc (r * r + (r + r))
  e = solve-∀

-- (U), M ≥ 1
U-gen : ∀ j M → 256 ≤ j → 0 < M → Dstar (M * (M * hh j)) ≤ (YY j * Dstar (hh j)) ^ M
U-gen j (suc M') hj _ = lemma-B-report j M' hj

-- (S)
S-gen : ∀ j → 2 ^ (16 * (j * j)) ≤ Dstar (hh j)
S-gen j = subst (λ h → 2 ^ (16 * (j * j)) ≤ Dstar h) (sym (hg j)) (subsets-lower* (16 * (j * j)))

-- n² + 1 ≤ 2^(2n)
sq-bound : ∀ n → suc (n * n) ≤ 2 ^ (n + n)
sq-bound n = ≤-trans (*-mono-< (n<2^n n) (n<2^n n)) (≤-reflexive (sym (^-distribˡ-+-* 2 n n)))

-- c ≤ 2^(8j+1)
c-bound : ∀ j → cc j ≤ 2 ^ (8 * j + 1)
c-bound j = ≤-trans (≤-reflexive (cong suc (e j))) (≤-trans (sq-bound (4 * j))
              (^-monoʳ-≤ 2 (≤-trans (≤-reflexive (e2 j)) (m≤m+n (8 * j) 1))))
  where
  e : ∀ j → 16 * (j * j) ≡ 4 * j * (4 * j)
  e = solve-∀
  e2 : ∀ j → 4 * j + 4 * j ≡ 8 * j
  e2 = solve-∀

-- Y^(bB) · c^(aA) ≤ D*(h)^Δ from the exponent inequality.
absorb : ∀ j bB aA Δ → (60000 * j + 2) * bB + (8 * j + 1) * aA ≤ 16 * (j * j) * Δ →
  YY j ^ bB * cc j ^ aA ≤ Dstar (hh j) ^ Δ
absorb j bB aA Δ ex = begin
  YY j ^ bB * cc j ^ aA
    ≤⟨ *-monoʳ-≤ (YY j ^ bB) (^-monoˡ-≤ aA (c-bound j)) ⟩
  YY j ^ bB * (2 ^ (8 * j + 1)) ^ aA
    ≡⟨ cong₂ _*_ (^-*-assoc 2 (15000 * (4 * j) + 2) bB) (^-*-assoc 2 (8 * j + 1) aA) ⟩
  2 ^ ((15000 * (4 * j) + 2) * bB) * 2 ^ ((8 * j + 1) * aA)
    ≡⟨ sym (^-distribˡ-+-* 2 ((15000 * (4 * j) + 2) * bB) ((8 * j + 1) * aA)) ⟩
  2 ^ ((15000 * (4 * j) + 2) * bB + (8 * j + 1) * aA)
    ≡⟨ cong (λ x → 2 ^ (x * bB + (8 * j + 1) * aA)) (cong (_+ 2) (e j)) ⟩
  2 ^ ((60000 * j + 2) * bB + (8 * j + 1) * aA)
    ≤⟨ ^-monoʳ-≤ 2 ex ⟩
  2 ^ (16 * (j * j) * Δ)
    ≡⟨ sym (^-*-assoc 2 (16 * (j * j)) Δ) ⟩
  (2 ^ (16 * (j * j))) ^ Δ
    ≤⟨ ^-monoˡ-≤ Δ (S-gen j) ⟩
  Dstar (hh j) ^ Δ ∎
  where
  open ≤-Reasoning
  e : ∀ j → 15000 * (4 * j) ≡ 60000 * j
  e = solve-∀

-- One block: m ≥ 1 copies, with X ≤ (bm)²h and (am)²h ≤ H.
ratio-block : ∀ j m a b A B Δ X H → 256 ≤ j → 0 < b → 0 < m →
  a * A ≡ b * B + Δ →
  (60000 * j + 2) * (b * B) + (8 * j + 1) * (a * A) ≤ 16 * (j * j) * Δ →
  X ≤ (b * m) * ((b * m) * hh j) → (a * m) * ((a * m) * hh j) ≤ H →
  Dstar X ^ B ≤ Dstar H ^ A
ratio-block j m a b A B Δ X H hj 0<b 0<m eq ex XX HH =
  ratio-core (Dstar (hh j)) (YY j) (cc j) (Dstar X) (Dstar H) (a * m) (b * m) A B (Δ * m) (s≤s z≤n)
    eq′ hU hL hK
  where
  0<bm : 0 < b * m
  0<bm = ≤-trans 0<b (m≤m*n b m {{nz 0<m}})
  eq′ : (a * m) * A ≡ (b * m) * B + Δ * m
  eq′ = trans (s1 a m A) (trans (cong (m *_) eq) (s2 m b B Δ))
    where s1 : ∀ a m A → (a * m) * A ≡ m * (a * A)
          s1 = solve-∀
          s2 : ∀ m b B Δ → m * (b * B + Δ) ≡ (b * m) * B + Δ * m
          s2 = solve-∀
  hU : Dstar X ≤ (YY j * Dstar (hh j)) ^ (b * m)
  hU = ≤-trans (Dstar-mono XX) (U-gen j (b * m) hj 0<bm)
  hL : Dstar (hh j) ^ (a * m) ≤ cc j ^ (a * m) * Dstar H
  hL = ≤-trans (L-gen j (a * m)) (*-monoʳ-≤ (cc j ^ (a * m)) (Dstar-mono HH))
  hK : YY j ^ ((b * m) * B) * cc j ^ ((a * m) * A) ≤ Dstar (hh j) ^ (Δ * m)
  hK = ≤-trans (≤-reflexive lhs) (≤-trans (^-monoˡ-≤ m (absorb j (b * B) (a * A) Δ ex)) (≤-reflexive (^-*-assoc (Dstar (hh j)) Δ m)))
    where
    x1 : ∀ b m B → b * B * m ≡ (b * m) * B
    x1 = solve-∀
    lhs : YY j ^ ((b * m) * B) * cc j ^ ((a * m) * A) ≡ (YY j ^ (b * B) * cc j ^ (a * A)) ^ m
    lhs = sym (trans (^-distribʳ-* m (YY j ^ (b * B)) (cc j ^ (a * A)))
            (cong₂ _*_ (trans (^-*-assoc (YY j) (b * B) m) (cong (YY j ^_) (x1 b m B)))
                       (trans (^-*-assoc (cc j) (a * A) m) (cong (cc j ^_) (x1 a m A)))))

private
  pos : ∀ {a b} → 0 < a → 0 < b → 0 < a * b
  pos {a} {b} 0<a 0<b = ≤-trans 0<a (m≤m*n a b {{nz 0<b}})

  -- Arithmetic of the block choice, generic in h.
  eqH : ∀ q s m h → (q * s * m) * ((q * s * m) * h) ≡ m * m * (q * s * (q * s) * h)
  eqH = solve-∀

  eqX : ∀ p q s m h → p * p * (suc m * suc m * (q * s * (q * s) * h))
                      ≡ (p * s * suc m) * ((p * s * suc m) * h) * (q * q)
  eqX = solve-∀

  eqW : ∀ ps m → ps ≤ m → ps * suc m ≤ (ps + 1) * m
  eqW ps m le = ≤-trans (≤-reflexive (e1 ps m)) (≤-trans (+-monoʳ-≤ (ps * m) le) (≤-reflexive (sym (e2 ps m))))
    where e1 : ∀ ps m → ps * suc m ≡ ps * m + ps
          e1 = solve-∀
          e2 : ∀ ps m → (ps + 1) * m ≡ ps * m + m
          e2 = solve-∀

-- Threshold form: H ≥ a²h·(ps)², any X with q²X ≤ p²H.
ratio-upper-j : ∀ j p q s A B Δ X H → 256 ≤ j → 0 < p → 0 < q → 0 < s →
  (q * s) * A ≡ (p * s + 1) * B + Δ →
  (60000 * j + 2) * ((p * s + 1) * B) + (8 * j + 1) * ((q * s) * A) ≤ 16 * (j * j) * Δ →
  X * (q * q) ≤ p * p * H →
  (q * s) * (q * s) * hh j * ((p * s) * (p * s)) ≤ H →
  Dstar X ^ B ≤ Dstar H ^ A
ratio-upper-j j p q s A B Δ X H hj 0<p 0<q 0<s eq ex Xq thr =
  go (natsqrt (q * s * (q * s) * hh j) H 0<T)
  where
  0<qs : 0 < q * s
  0<qs = pos 0<q 0<s
  0<j : 0 < j
  0<j = ≤-trans (≤ᵇ⇒≤ 1 256 tt) hj
  0<hh : 0 < hh j
  0<hh = pos (≤ᵇ⇒≤ 1 256 tt) (pos (pos 0<j 0<j) (pos 0<j 0<j))
  0<T : 0 < q * s * (q * s) * hh j
  0<T = pos (pos 0<qs 0<qs) 0<hh
  0<ps : 0 < p * s
  0<ps = pos 0<p 0<s
  instance _ = nz (pos 0<q 0<q)

  go : ∃[ m ] (m * m * (q * s * (q * s) * hh j) ≤ H × H < suc m * suc m * (q * s * (q * s) * hh j)) →
       Dstar X ^ B ≤ Dstar H ^ A
  go (m , lo , hi) with p * s ≤? m
  ... | no ¬le = contradiction
    where
    sm≤ : suc m ≤ p * s
    sm≤ = ≰⇒> ¬le
    contradiction : Dstar X ^ B ≤ Dstar H ^ A
    contradiction = ⊥-elim (<-irrefl refl (<-≤-trans hi (≤-trans (*-monoˡ-≤ _ (*-mono-≤ sm≤ sm≤))
      (≤-trans (≤-reflexive (*-comm (p * s * (p * s)) _)) thr))))
  ... | yes le = ratio-block j m (q * s) (p * s + 1) A B Δ X H hj (m≤n+m 1 (p * s)) (≤-trans 0<ps le) eq ex XX HH
    where
    HH : (q * s * m) * ((q * s * m) * hh j) ≤ H
    HH = ≤-trans (≤-reflexive (eqH q s m (hh j))) lo
    XX : X ≤ ((p * s + 1) * m) * (((p * s + 1) * m) * hh j)
    XX = *-cancelʳ-≤ X _ (q * q) (≤-trans Xq (≤-trans (*-monoʳ-≤ (p * p) (<⇒≤ hi))
          (≤-trans (≤-reflexive (eqX p q s m (hh j)))
            (*-monoˡ-≤ (q * q) (*-mono-≤ (eqW (p * s) m le) (*-monoˡ-≤ (hh j) (eqW (p * s) m le)))))))

------------------------------------------------------------------------
-- Cleared ratio theorem, in terms of p, q, e, f.
--
-- Tolerance e/(qf) in the log-ratio: D*(X)^(qf) ≤ D*(H)^(pf+e) for X ≤ p²H/q².
-- Choose s with f + g = s·e, g ≥ 1 (for instance s = ⌈2f/e⌉).

-- The block size j and the threshold H₀, computable from p, q, e, f, s.
jR : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
jR p q e f s = j₀ ((p * s + 1) * (q * f)) ((q * s) * (p * f + e))

H₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
H₀ p q e f s = (q * s) * (q * s) * hh (jR p q e f s) * ((p * s) * (p * s))

private
  eqΔ : ∀ p q s e f g → f + g ≡ s * e →
    (q * s) * (p * f + e) ≡ (p * s + 1) * (q * f) + q * g
  eqΔ p q s e f g h = trans (e1 p q s e f) (trans (cong (λ z → p * s * (q * f) + q * z) (sym h)) (e2 p q s f g))
    where
    e1 : ∀ p q s e f → (q * s) * (p * f + e) ≡ p * s * (q * f) + q * (s * e)
    e1 = solve-∀
    e2 : ∀ p q s f g → p * s * (q * f) + q * (f + g) ≡ (p * s + 1) * (q * f) + q * g
    e2 = solve-∀

-- Theorem (cleared ratio, upper half).  For positive p, q, s, g with f + g = s·e,
-- every H ≥ H₀ p q e f s and every X with X·q² ≤ p²·H:
ratio-upper : ∀ p q e f s g X H → 0 < p → 0 < q → 0 < s → 0 < g → f + g ≡ s * e →
  X * (q * q) ≤ p * p * H → H₀ p q e f s ≤ H →
  Dstar X ^ (q * f) ≤ Dstar H ^ (p * f + e)
ratio-upper p q e f s g X H 0<p 0<q 0<s 0<g h Xq thr =
  ratio-upper-j (jR p q e f s) p q s (p * f + e) (q * f) (q * g) X H (j₀≥256 ((p * s + 1) * (q * f)) ((q * s) * (p * f + e))) 0<p 0<q 0<s
    (eqΔ p q s e f g h)
    (choose-j ((p * s + 1) * (q * f)) ((q * s) * (p * f + e)) (q * g) (pos 0<q 0<g))
    Xq thr

-- With X = ⌊p²H/q²⌋.
ratio-upper-floor : ∀ p q e f s g H → {{_ : NonZero (q * q)}} → 0 < p → 0 < q → 0 < s → 0 < g → f + g ≡ s * e →
  H₀ p q e f s ≤ H →
  Dstar ((p * p * H) / (q * q)) ^ (q * f) ≤ Dstar H ^ (p * f + e)
ratio-upper-floor p q e f s g H {{nqq}} 0<p 0<q 0<s 0<g h thr =
  ratio-upper p q e f s g ((p * p * H) / (q * q)) H 0<p 0<q 0<s 0<g h (m/n*n≤m (p * p * H) (q * q)) thr
