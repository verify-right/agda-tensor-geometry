{-# OPTIONS --safe --without-K #-}
-- Cross-denominator comparison of entropy certificates, in integer form.
--
-- Statement (`cross-bound`).  Let m have total M ≥ 1 and m′ total N, and suppose for every z
--   N · m z ≤ M · m′ z + M   (m′ z ≥ ⌊N m z / M⌋)   and   m z = 0 ⇒ m′ z = 0.
-- If M^M ≤ B · pp m, where pp m = ∏ m z ^ m z, then
--   (N^N)^M ≤ B^N · (M^M)^d · (pp m′)^M.
-- Reading pp m = M^M / exp(M H(m/M)), this is  N H(m′/N) ≤ N H(m/M) + N log B / M + d log M.
-- `cross-rnd` instantiates m′ with the cumulative rounding `Arithmetic.EntropyGrid.Round.rnd`.
-- Proof idea.  Integer Gibbs (`Arithmetic.EntropyGibbs.gibbs`) with counts m′ and weights m gives
--   N^N · ∏ m z^(m′ z) ≤ M^N · pp m′.  The rounding bound gives pp m^N ≤ (∏ m z^(m′ z))^M · (M^M)^d factorwise.
-- Combine with the hypothesis raised to the N-th power and cancel (M^N)^M.
module Arithmetic.EntropyCross where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; NonZero; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.MixedRadixGraph using (sum)
open import Arithmetic.EntropyGibbs using (Π; Π-mul; gibbs)
open import Arithmetic.EntropyDual using (Π-mono; Π-powE; comm-pow; one-pow)
open import Arithmetic.EntropyMoves using (pp)
open import Arithmetic.EntropyTransport using (le-sum)

-- pointwise form of the rounding bound
pw-zero : ∀ M N y .{{_ : NonZero M}} → y ≡ 0 → (0 ^ 0) ^ N ≤ (0 ^ y) ^ M * M ^ M
pw-zero M N .0 refl = NP.≤-trans (NP.≤-reflexive (one-pow N))
  (NP.≤-trans (NP.m^n>0 M M) (NP.≤-reflexive (sym (trans (cong (_* M ^ M) (one-pow M)) (NP.*-identityˡ _)))))

pw : ∀ M N x y .{{_ : NonZero M}} → N * x ≤ M * y + M → x ≤ M → (x ≡ 0 → y ≡ 0)
   → (x ^ x) ^ N ≤ (x ^ y) ^ M * M ^ M
pw M N zero y h hx z = pw-zero M N y (z refl)
pw M N (suc x) y h hx z = NP.≤-trans (NP.≤-reflexive (NP.^-*-assoc X X N))
  (NP.≤-trans (NP.^-monoʳ-≤ X (NP.≤-trans (NP.≤-reflexive (NP.*-comm X N)) (NP.≤-trans h (NP.≤-reflexive (cong (_+ M) (NP.*-comm M y))))))
  (NP.≤-trans (NP.≤-reflexive (NP.^-distribˡ-+-* X (y * M) M))
    (NP.≤-trans (NP.≤-reflexive (cong (_* X ^ M) (sym (NP.^-*-assoc X y M)))) (NP.*-monoʳ-≤ ((X ^ y) ^ M) (NP.^-monoˡ-≤ M hx)))))
  where X = suc x

private
  sh1 : ∀ x b p e → x * (b * (p * e)) ≡ b * e * (x * p)
  sh1 = solve-∀
  sh2 : ∀ b e c y → b * e * (c * y) ≡ b * e * y * c
  sh2 = solve-∀

open import Arithmetic.EntropyDual using (gibbs-eq)

cross-bound : ∀ {d} (m m′ : Fin d → ℕ) (M N B : ℕ) .{{_ : NonZero M}}
  → sum m ≡ M → sum m′ ≡ N
  → (∀ z → N * m z ≤ M * m′ z + M) → (∀ z → m z ≡ 0 → m′ z ≡ 0)
  → M ^ M ≤ B * pp m
  → (N ^ N) ^ M ≤ B ^ N * Π (λ (_ : Fin d) → M ^ M) * pp m′ ^ M
cross-bound {d} m m′ M N B hM hN num supp h =
  NP.*-cancelʳ-≤ _ _ C {{Cnz}} final
  where
  P = Π (λ z → m z ^ m′ z)
  E = Π (λ (_ : Fin d) → M ^ M)
  X = (N ^ N) ^ M
  C = (M ^ N) ^ M
  Y = pp m′ ^ M
  Cnz : NonZero C
  Cnz = NP.m^n≢0 (M ^ N) M {{NP.m^n≢0 M N}}
  g : N ^ N * P ≤ M ^ N * pp m′
  g = gibbs-eq m′ m M N hN (NP.≤-reflexive hM)
  gM : X * P ^ M ≤ C * Y
  gM = NP.≤-trans (NP.≤-reflexive (sym (NP.^-distribʳ-* M (N ^ N) P)))
    (NP.≤-trans (NP.^-monoˡ-≤ M g) (NP.≤-reflexive (NP.^-distribʳ-* M (M ^ N) (pp m′))))
  ppN : pp m ^ N ≤ P ^ M * E
  ppN = NP.≤-trans (NP.≤-reflexive (Π-powE (λ z → m z ^ m z) N))
    (NP.≤-trans (Π-mono {f = λ z → (m z ^ m z) ^ N} {g = λ z → (m z ^ m′ z) ^ M * M ^ M}
        (λ z → pw M N (m z) (m′ z) (num z) (subst (m z ≤_) hM (le-sum m z)) (supp z)))
      (NP.≤-reflexive (trans (Π-mul (λ z → (m z ^ m′ z) ^ M) (λ _ → M ^ M))
        (cong (_* E) (sym (Π-powE (λ z → m z ^ m′ z) M))))))
  hB : (M ^ M) ^ N ≤ B ^ N * (P ^ M * E)
  hB = NP.≤-trans (NP.^-monoˡ-≤ N h)
    (NP.≤-trans (NP.≤-reflexive (NP.^-distribʳ-* N B (pp m))) (NP.*-monoʳ-≤ (B ^ N) ppN))
  final : X * C ≤ B ^ N * E * Y * C
  final = NP.≤-trans (NP.≤-reflexive (cong (X *_) (comm-pow M N M)))
    (NP.≤-trans (NP.*-monoʳ-≤ X hB)
    (NP.≤-trans (NP.≤-reflexive (sh1 X (B ^ N) (P ^ M) E))
    (NP.≤-trans (NP.*-monoʳ-≤ (B ^ N * E) gM) (NP.≤-reflexive (sh2 (B ^ N) E C Y)))))

open import Arithmetic.EntropyGrid using (module Round)

-- the rounded vector of a count vector of total M satisfies the hypotheses of `cross-bound`
cross-rnd : ∀ {d} (m : Fin d → ℕ) (M N B : ℕ) .{{nz : NonZero M}}
  → sum m ≡ M → M ^ M ≤ B * pp m
  → (N ^ N) ^ M ≤ B ^ N * Π (λ (_ : Fin d) → M ^ M) * pp (Round.rnd M N m) ^ M
cross-rnd m M N B hM h = cross-bound m (Round.rnd M N m) M N B hM (Round.rnd-total M N m hM)
  (Round.rnd-num M N m) (Round.rnd-zero M N m) h
