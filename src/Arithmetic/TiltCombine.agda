{-# OPTIONS --safe --without-K #-}
-- Combining the finite Chernoff bound with the window bound (Lemma B of the C2 plan,
-- fermionic-state-count-C2-reviewed.md §5), over abstract natural numbers.
--
-- Let cnt be the number of tuples, p ≤ r the tilt, R = r^(n²), Z the tilted partition
-- function and Dh = D(h).  The two inputs are
--   Chernoff  cnt · p^W · R^m ≤ r^W · Z^m
--   window    3 · Z · r^L ≤ 4 · (p^L · R) · Dh.
-- With W = L·m + E they give  cnt · 3^m · p^E ≤ 4^m · Dh^m · r^E, and if
-- E ≤ b·(m·q) and r^b ≤ 2·p^b then cnt ≤ (2^(q+2) · Dh)^m.
module Arithmetic.TiltCombine where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s; >-nonZero)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)

private
  pos^ : ∀ {x} → 0 < x → ∀ n → 0 < x ^ n
  pos^ {x} 0<x n = m^n>0 x {{>-nonZero 0<x}} n

  rw≤ : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x ≤ y → x′ ≤ y′
  rw≤ refl refl h = h

  -- Step 1: cancel a·c·Rm.
  cancel1 : ∀ cnt a c pE rE Rm Zm Dm M3 M4 → 0 < a → 0 < c → 0 < Rm →
    cnt * (a * pE) * Rm ≤ (c * rE) * Zm → M3 * Zm * c ≤ M4 * (a * Rm) * Dm →
    cnt * M3 * pE ≤ M4 * Dm * rE
  cancel1 cnt a c pE rE Rm Zm Dm M3 M4 0<a 0<c 0<R h1 h2 =
    *-cancelˡ-≤ (a * c * Rm) {{>-nonZero (*-mono-< (*-mono-< 0<a 0<c) 0<R)}}
      (≤-trans (≤-reflexive (e1 cnt a c pE Rm M3))
        (≤-trans (*-monoˡ-≤ (M3 * c) h1)
          (≤-trans (≤-reflexive (e2 c rE Zm M3))
            (≤-trans (*-monoʳ-≤ (c * rE) h2) (≤-reflexive (e3 a c Rm M4 Dm rE))))))
    where
    e1 : ∀ cnt a c pE Rm M3 → a * c * Rm * (cnt * M3 * pE) ≡ cnt * (a * pE) * Rm * (M3 * c)
    e1 = solve-∀
    e2 : ∀ c rE Zm M3 → (c * rE) * Zm * (M3 * c) ≡ c * rE * (M3 * Zm * c)
    e2 = solve-∀
    e3 : ∀ a c Rm M4 Dm rE → c * rE * (M4 * (a * Rm) * Dm) ≡ a * c * Rm * (M4 * Dm * rE)
    e3 = solve-∀

  -- Step 2: from  cnt·M3·pE ≤ M4·Dm·rE, pF ≤ rF, rX ≤ T·pX  with pX = pE·pF, rX = rE·rF.
  cancel2 : ∀ cnt M3 M4 Dm pE rE pF rF T → 0 < pE → 0 < pF → pF ≤ rF → rE * rF ≤ T * (pE * pF) →
    cnt * M3 * pE ≤ M4 * Dm * rE → cnt * M3 ≤ M4 * Dm * T
  cancel2 cnt M3 M4 Dm pE rE pF rF T 0<pE 0<pF pF≤rF rX h =
    *-cancelʳ-≤ _ _ (pE * pF) {{>-nonZero (*-mono-< 0<pE 0<pF)}}
      (≤-trans (≤-reflexive (e1 cnt M3 pE pF))
        (≤-trans (*-monoˡ-≤ pF h)
          (≤-trans (≤-reflexive (e2 M4 Dm rE pF))
            (≤-trans (*-monoʳ-≤ (M4 * Dm) (*-monoʳ-≤ rE pF≤rF))
              (≤-trans (*-monoʳ-≤ (M4 * Dm) rX) (≤-reflexive (e3 M4 Dm T pE pF)))))))
    where
    e1 : ∀ cnt M3 pE pF → cnt * M3 * (pE * pF) ≡ cnt * M3 * pE * pF
    e1 = solve-∀
    e2 : ∀ M4 Dm rE pF → M4 * Dm * rE * pF ≡ M4 * Dm * (rE * pF)
    e2 = solve-∀
    e3 : ∀ M4 Dm T pE pF → M4 * Dm * (T * (pE * pF)) ≡ M4 * Dm * T * (pE * pF)
    e3 = solve-∀

-- cnt ≤ (2^(q+2) · Dh)^m.
combine : ∀ cnt p r Z R Dh W L m E F b q → 0 < p → p ≤ r → 0 < R →
  cnt * p ^ W * R ^ m ≤ r ^ W * Z ^ m →
  3 * Z * r ^ L ≤ 4 * (p ^ L * R) * Dh →
  W ≡ L * m + E → b * (q * m) ≡ E + F → r ^ b ≤ 2 * p ^ b →
  cnt ≤ (2 ^ (q + 2) * Dh) ^ m
combine cnt p r Z R Dh W L m E F b q 0<p p≤r 0<R h1 h2 refl bqm rb =
  ≤-trans (m≤m*n cnt (3 ^ m) {{>-nonZero (pos^ (s≤s z≤n) m)}})
    (≤-trans (cancel2 cnt (3 ^ m) (4 ^ m) (Dh ^ m) (p ^ E) (r ^ E) (p ^ F) (r ^ F) ((2 ^ q) ^ m)
                  (pos^ 0<p E) (pos^ 0<p F) (^-monoˡ-≤ F p≤r) rX claimA)
        (≤-reflexive (fin m Dh q)))
  where
  0<r : 0 < r
  0<r = <-≤-trans 0<p p≤r
  pE = p ^ E
  a = (p ^ L) ^ m
  c = (r ^ L) ^ m
  0<a : 0 < a
  0<a = pos^ (pos^ 0<p L) m
  0<c : 0 < c
  0<c = pos^ (pos^ 0<r L) m
  0<Rm : 0 < R ^ m
  0<Rm = pos^ 0<R m
  eP : p ^ (L * m + E) ≡ a * pE
  eP = trans (^-distribˡ-+-* p (L * m) E) (cong (_* pE) (sym (^-*-assoc p L m)))
  eR : r ^ (L * m + E) ≡ c * r ^ E
  eR = trans (^-distribˡ-+-* r (L * m) E) (cong (_* r ^ E) (sym (^-*-assoc r L m)))
  H1 : cnt * (a * pE) * R ^ m ≤ (c * r ^ E) * Z ^ m
  H1 = rw≤ (cong (λ z → cnt * z * R ^ m) eP) (cong (_* Z ^ m) eR) h1
  H2 : 3 ^ m * Z ^ m * c ≤ 4 ^ m * (a * R ^ m) * Dh ^ m
  H2 = rw≤ (trans (^-distribʳ-* m (3 * Z) (r ^ L)) (cong (_* c) (^-distribʳ-* m 3 Z)))
               (trans (^-distribʳ-* m (4 * (p ^ L * R)) Dh)
                 (cong (_* Dh ^ m) (trans (^-distribʳ-* m 4 (p ^ L * R)) (cong (4 ^ m *_) (^-distribʳ-* m (p ^ L) R)))))
               (^-monoˡ-≤ m h2)
  claimA : cnt * 3 ^ m * pE ≤ 4 ^ m * Dh ^ m * r ^ E
  claimA = cancel1 cnt a c pE (r ^ E) (R ^ m) (Z ^ m) (Dh ^ m) (3 ^ m) (4 ^ m) 0<a 0<c 0<Rm H1 H2
  rX : r ^ E * r ^ F ≤ (2 ^ q) ^ m * (p ^ E * p ^ F)
  rX = ≤-trans (≤-reflexive (sym (^-distribˡ-+-* r E F)))
        (≤-trans (≤-reflexive (cong (r ^_) (sym bqm)))
          (≤-trans (≤-reflexive (sym (^-*-assoc r b (q * m))))
            (≤-trans (^-monoˡ-≤ (q * m) rb)
              (≤-reflexive (trans (^-distribʳ-* (q * m) 2 (p ^ b))
                (cong₂ _*_ (sym (^-*-assoc 2 q m)) (trans (^-*-assoc p b (q * m)) (trans (cong (p ^_) bqm) (^-distribˡ-+-* p E F)))) )))))
  fin : ∀ m Dh q → 4 ^ m * Dh ^ m * (2 ^ q) ^ m ≡ (2 ^ (q + 2) * Dh) ^ m
  fin m Dh q =
    trans (shuffle (4 ^ m) (Dh ^ m) ((2 ^ q) ^ m))
      (sym (trans (^-distribʳ-* m (2 ^ (q + 2)) Dh)
             (cong (_* Dh ^ m) (trans (cong (_^ m) (^-distribˡ-+-* 2 q 2))
               (^-distribʳ-* m (2 ^ q) 4)))))
    where shuffle : ∀ x y z → x * y * z ≡ z * x * y
          shuffle = solve-∀
