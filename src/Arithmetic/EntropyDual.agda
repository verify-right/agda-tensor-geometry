{-# OPTIONS --safe --without-K #-}
-- Dual (cross-entropy) certificates for weighted marginal entropies, in integer form.
--
-- Statement (`dual-bound`).  Let c be a joint count vector on Fin s with N = Σ c, and π i : Fin s → Fin (a i) the
-- coordinate maps, with marginal count vectors m i = marg (π i) c.  Let k i be integer weights, K = Σ k, and
-- q i positive integer weights with Σ q i ≤ D i.  If for every point j
--     ∏ᵢ D i ^ k i  ≤  b ^ K · ∏ᵢ q i (π i j) ^ k i,
-- then  (N^N)^K ≤ (b^K)^N · ∏ᵢ (∏ₓ m i x ^ m i x) ^ k i,
-- that is  Σᵢ (k i / K) · H(m i / N)  ≤  log b  (entropies in nats).
--
-- Proof idea.  Integer Gibbs (`Arithmetic.EntropyGibbs.gibbs`) bounds each marginal by the weights q i; the
-- regrouping lemma `regroup` rewrites ∏ₓ q i x ^ m i x as ∏ⱼ q i (π i j) ^ c j; the pointwise hypothesis, raised
-- to the powers c j, bounds the product over i; the common positive factor is cancelled.
-- Source: duality between entropy and cross-entropy bounds, Csiszár–Körner, Information Theory, Ch. 1 and 2.
module Arithmetic.EntropyDual where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Arithmetic.MixedRadixGraph using (sum; sum-cong; sum-add; sum-swap; δ; δ-yes; δ-no; δ-sum)
open import Arithmetic.EntropyGibbs

------------------------------------------------------------------------
-- Marginal of a count vector along π, and regrouping of products

marg : ∀ {s a} → (Fin s → Fin a) → (Fin s → ℕ) → Fin a → ℕ
marg {s} π c b = sum (λ j → δ b (π j) (c j))

Π-one : ∀ {a} {f : Fin a → ℕ} → (∀ i → f i ≡ 1) → Π f ≡ 1
Π-one {zero} h = refl
Π-one {suc a} h = trans (cong₂ _*_ (h fz) (Π-one (h ∘ fs))) refl

Π-single : ∀ {a} (f : Fin a → ℕ) (y : Fin a) → (∀ b → b ≢ y → f b ≡ 1) → Π f ≡ f y
Π-single {suc a} f fz h = trans (cong (f fz *_) (Π-one (λ i → h (fs i) (λ ())))) (NP.*-identityʳ _)
Π-single {suc a} f (fs y) h = trans (cong (_* Π (f ∘ fs)) (h fz (λ ())))
  (trans (NP.*-identityˡ _) (Π-single (f ∘ fs) y (λ b ne → h (fs b) (λ e → ne (fs-inj e)))))
  where
  fs-inj : ∀ {n} {x y : Fin n} → fs x ≡ fs y → x ≡ y
  fs-inj refl = refl

Π-δ : ∀ {a} (g : Fin a → ℕ) (y : Fin a) (p : ℕ) → Π (λ b → g b ^ δ b y p) ≡ g y ^ p
Π-δ g y p = trans (Π-single (λ b → g b ^ δ b y p) y (λ b ne → trans (cong (g b ^_) (δ-no {_} {b} {y} {p} ne)) refl))
  (cong (g y ^_) (δ-yes {_} {y} {y} {p} refl))

regroup : ∀ {s a} (π : Fin s → Fin a) (c : Fin s → ℕ) (g : Fin a → ℕ)
  → Π (λ b → g b ^ marg π c b) ≡ Π (λ j → g (π j) ^ c j)
regroup {zero} π c g = Π-one {f = λ b → g b ^ marg π c b} (λ b → refl)
regroup {suc s} π c g =
  trans (Π-cong (λ b → NP.^-distribˡ-+-* (g b) (δ b (π fz) (c fz)) (marg (π ∘ fs) (c ∘ fs) b)))
    (trans (Π-mul (λ b → g b ^ δ b (π fz) (c fz)) (λ b → g b ^ marg (π ∘ fs) (c ∘ fs) b))
      (cong₂ _*_ (Π-δ g (π fz) (c fz)) (regroup (π ∘ fs) (c ∘ fs) g)))

marg-sum : ∀ {s a} (π : Fin s → Fin a) (c : Fin s → ℕ) → sum (marg π c) ≡ sum c
marg-sum {s} π c = trans (sym (sum-swap (λ j b → δ b (π j) (c j))))
  (sum-cong (λ j → δ-sum (π j) (c j)))

------------------------------------------------------------------------
-- Products: monotonicity, exchange, powers

Π-mono : ∀ {a} {f g : Fin a → ℕ} → (∀ i → f i ≤ g i) → Π f ≤ Π g
Π-mono {zero} h = NP.≤-refl
Π-mono {suc a} h = NP.*-mono-≤ (h fz) (Π-mono (h ∘ fs))

Π-swap : ∀ {r s} (f : Fin r → Fin s → ℕ) → Π (λ i → Π (f i)) ≡ Π (λ j → Π (λ i → f i j))
Π-swap {zero} {s} f = sym (Π-one {s} {λ j → 1} (λ j → refl))
Π-swap {suc r} {s} f = trans (cong (Π (f fz) *_) (Π-swap (f ∘ fs))) (sym (Π-mul (f fz) (λ j → Π (λ i → f (fs i) j))))

one-pow : ∀ e → 1 ^ e ≡ 1
one-pow zero = refl
one-pow (suc e) = trans (NP.*-identityˡ (1 ^ e)) (one-pow e)

Π-powE : ∀ {a} (f : Fin a → ℕ) (e : ℕ) → Π f ^ e ≡ Π (λ i → f i ^ e)
Π-powE {zero} f e = one-pow e
Π-powE {suc a} f e = trans (NP.^-distribʳ-* e (f fz) (Π (f ∘ fs))) (cong (f fz ^ e *_) (Π-powE (f ∘ fs) e))

gibbs-eq : ∀ {a} (m q : Fin a → ℕ) (D N : ℕ) → sum m ≡ N → sum q ≤ D
  → N ^ N * Π (λ α → q α ^ m α) ≤ D ^ N * Π (λ α → m α ^ m α)
gibbs-eq m q D N refl hD = gibbs m q D hD

comm-pow : ∀ x p e → (x ^ p) ^ e ≡ (x ^ e) ^ p
comm-pow x p e = trans (NP.^-*-assoc x p e) (trans (cong (x ^_) (NP.*-comm p e)) (sym (NP.^-*-assoc x e p)))

nz-pow : ∀ {a} (f : Fin a → ℕ) (e : ℕ) → (∀ i → NonZero (f i)) → NonZero (Π (λ i → f i ^ e))
nz-pow f e h = Π-nonzero (λ i → f i ^ e) (λ i → NP.m^n≢0 (f i) e {{h i}})

-- Dual certificate.  Let c be a joint count vector (N = Σ c) with marginals marg (π i) c.
-- If positive weights q i with Σ q i ≤ D i satisfy, for every point j,
--     ∏ᵢ D i ^ k i  ≤  b ^ K · ∏ᵢ q i (π i j) ^ k i      (K = Σ k),
-- then  (N^N)^K ≤ (b^K)^N · ∏ᵢ (∏ₓ m ᵢ x ^ m ᵢ x) ^ k i,   m i = marg (π i) c.
-- With N^N / ∏ m^m = exp(N · H(m/N)) this reads  Σᵢ kᵢ H(Pᵢ) ≤ K log b.
dual-bound : ∀ {r s} {a : Fin r → ℕ} (π : ∀ i → Fin s → Fin (a i)) (c : Fin s → ℕ)
  (k : Fin r → ℕ) (q : ∀ i → Fin (a i) → ℕ) (D : Fin r → ℕ) (b : ℕ)
  → (∀ i x → NonZero (q i x))
  → (∀ i → sum (q i) ≤ D i)
  → (∀ j → Π (λ i → D i ^ k i) ≤ b ^ sum k * Π (λ i → q i (π i j) ^ k i))
  → (sum c ^ sum c) ^ sum k ≤ (b ^ sum k) ^ sum c * Π (λ i → Π (λ x → marg (π i) c x ^ marg (π i) c x) ^ k i)
dual-bound {r} {s} {a} π c k q D b qpos hD dual = NP.*-cancelʳ-≤ _ _ H {{Hnz}} final
  where
  N = sum c
  K = sum k
  G : Fin r → ℕ
  G i = Π (λ j → q i (π i j) ^ c j)
  pp : Fin r → ℕ
  pp i = Π (λ x → marg (π i) c x ^ marg (π i) c x)
  H = Π (λ i → G i ^ k i)
  P = Π (λ i → D i ^ k i)
  PP = Π (λ i → pp i ^ k i)
  Q : Fin s → ℕ
  Q j = Π (λ i → q i (π i j) ^ k i)
  Qnz : ∀ j → NonZero (Q j)
  Qnz j = Π-nonzero (λ i → q i (π i j) ^ k i) (λ i → NP.m^n≢0 (q i (π i j)) (k i) {{qpos i (π i j)}})
  H≡ : H ≡ Π (λ j → Q j ^ c j)
  H≡ = trans (Π-cong (λ i → trans (Π-powE (λ j → q i (π i j) ^ c j) (k i))
          (Π-cong (λ j → comm-pow (q i (π i j)) (c j) (k i)))))
       (trans (Π-swap (λ i j → (q i (π i j) ^ k i) ^ c j))
              (Π-cong (λ j → sym (Π-powE (λ i → q i (π i j) ^ k i) (c j)))))
  Hnz : NonZero H
  Hnz = subst NonZero (sym H≡) (Π-nonzero (λ j → Q j ^ c j) (λ j → NP.m^n≢0 (Q j) (c j) {{Qnz j}}))
  swap3 : ∀ x y z → x * y * z ≡ x * z * y
  swap3 = solve-∀
  g : ∀ i → N ^ N * G i ≤ D i ^ N * pp i
  g i = NP.≤-trans (NP.≤-reflexive (cong (N ^ N *_) (sym (regroup (π i) c (q i)))))
          (gibbs-eq (marg (π i) c) (q i) (D i) N (marg-sum (π i) c) (hD i))
  step : Π (λ i → (N ^ N * G i) ^ k i) ≤ Π (λ i → (D i ^ N * pp i) ^ k i)
  step = Π-mono (λ i → NP.^-monoˡ-≤ (k i) (g i))
  lhs : Π (λ i → (N ^ N * G i) ^ k i) ≡ (N ^ N) ^ K * H
  lhs = trans (Π-cong (λ i → NP.^-distribʳ-* (k i) (N ^ N) (G i)))
          (trans (Π-mul (λ i → (N ^ N) ^ k i) (λ i → G i ^ k i)) (cong (_* H) (Π-pow (N ^ N) k)))
  rhs : Π (λ i → (D i ^ N * pp i) ^ k i) ≡ P ^ N * PP
  rhs = trans (Π-cong (λ i → NP.^-distribʳ-* (k i) (D i ^ N) (pp i)))
          (trans (Π-mul (λ i → (D i ^ N) ^ k i) (λ i → pp i ^ k i))
            (cong (_* PP) (trans (Π-cong (λ i → comm-pow (D i) N (k i))) (sym (Π-powE (λ i → D i ^ k i) N)))))
  dualN : P ^ N ≤ (b ^ K) ^ N * H
  dualN = NP.≤-trans (NP.≤-reflexive (sym (Π-pow P c)))
    (NP.≤-trans (Π-mono (λ j → NP.^-monoˡ-≤ (c j) (dual j)))
      (NP.≤-reflexive (trans (Π-cong (λ j → NP.^-distribʳ-* (c j) (b ^ K) (Q j)))
        (trans (Π-mul (λ j → (b ^ K) ^ c j) (λ j → Q j ^ c j))
          (cong₂ _*_ (Π-pow (b ^ K) c) (sym H≡))))))
  final : (N ^ N) ^ K * H ≤ ((b ^ K) ^ N * PP) * H
  final = NP.≤-trans (NP.≤-reflexive (sym lhs))
    (NP.≤-trans step (NP.≤-trans (NP.≤-reflexive rhs)
      (NP.≤-trans (NP.*-monoˡ-≤ PP dualN)
        (NP.≤-reflexive (swap3 ((b ^ K) ^ N) H PP)))))
