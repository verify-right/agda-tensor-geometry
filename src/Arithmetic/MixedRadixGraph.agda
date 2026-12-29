{-# OPTIONS --safe --without-K #-}
-- Mixed-radix encodings of the edge labels at the vertices of a loopless multigraph.
--
-- Edges e < k have dimensions m e ≥ 1 and labels a e < m e. Edge e has a source and a target vertex (different).
-- The weights are W e = ∏_{f<e} m f. Vertex x encodes its incident digits
--     enc a x = Σ_e W e · dig a x e,
-- where dig a x e is a e at the source of e, m e − 1 − a e at the target of e, and 0 elsewhere.
--   * `encode-injective`: enc a x = enc a′ x forces a e = a′ e for every edge e incident to x (mixed-radix uniqueness,
--     `horner-unique`, since every digit is below m e; dimension-one edges give the digit 0);
--   * `enc-isolated`: an isolated vertex encodes 0;
--   * `tightness`: Σ_x enc a x = Σ_e W e (m e − 1) for every labeling a, i.e. after subtracting this constant at one
--     vertex the encodings sum to zero on every support tuple.
-- Heterogeneous dimensions need the weights W e; the weights m_e^e do not give a unique representation.
-- Source: constructive_tensor_spectral_theory §2.3 (graph tensors); the uniqueness step is the division algorithm.
module Arithmetic.MixedRadixGraph where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_; z≤n; s≤s; NonZero; _%_; >-nonZero)
import Data.Nat.Properties as N
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Nat.DivMod using ([m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (_≟_; toℕ-injective; toℕ<n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Finite sums, weights, Horner evaluation

sum : ∀ {k} → (Fin k → ℕ) → ℕ
sum {zero} f = 0
sum {suc k} f = f fzero + sum (f ∘ fsuc)

sum-cong : ∀ {k} {f g : Fin k → ℕ} → (∀ e → f e ≡ g e) → sum f ≡ sum g
sum-cong {zero} h = refl
sum-cong {suc k} h = cong₂ _+_ (h fzero) (sum-cong (h ∘ fsuc))

medial : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
medial = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl
  where open +-*-Solver

sum-add : ∀ {k} (f g : Fin k → ℕ) → sum (λ e → f e + g e) ≡ sum f + sum g
sum-add {zero} f g = refl
sum-add {suc k} f g = trans (cong (f fzero + g fzero +_) (sum-add (f ∘ fsuc) (g ∘ fsuc)))
  (medial (f fzero) (g fzero) _ _)

sum-scale : ∀ {k} c (f : Fin k → ℕ) → sum (λ e → c * f e) ≡ c * sum f
sum-scale {zero} c f = sym (N.*-zeroʳ c)
sum-scale {suc k} c f = trans (cong (c * f fzero +_) (sum-scale c (f ∘ fsuc))) (sym (N.*-distribˡ-+ c _ _))

sum-zero : ∀ {k} {f : Fin k → ℕ} → (∀ e → f e ≡ 0) → sum f ≡ 0
sum-zero {zero} h = refl
sum-zero {suc k} h = trans (cong₂ _+_ (h fzero) (sum-zero (h ∘ fsuc))) refl

-- Double sums commute.
sum-swap : ∀ {v k} (g : Fin v → Fin k → ℕ) → sum (λ x → sum (g x)) ≡ sum (λ e → sum (λ x → g x e))
sum-swap {zero} {k} g = sym (sum-zero {f = λ e → sum (λ x → g x e)} (λ e → refl))
sum-swap {suc v} {k} g = trans (cong (sum (g fzero) +_) (sum-swap (g ∘ fsuc)))
  (sym (sum-add (g fzero) (λ e → sum (λ x → g (fsuc x) e))))

-- W m e = ∏_{f<e} m f.
W : ∀ {k} → (Fin k → ℕ) → Fin k → ℕ
W m fzero = 1
W m (fsuc e) = m fzero * W (m ∘ fsuc) e

-- Horner evaluation d₀ + m₀ (d₁ + m₁ (d₂ + …)).
horner : ∀ {k} → (Fin k → ℕ) → (Fin k → ℕ) → ℕ
horner {zero} m d = 0
horner {suc k} m d = d fzero + m fzero * horner (m ∘ fsuc) (d ∘ fsuc)

horner-explicit : ∀ {k} (m d : Fin k → ℕ) → horner m d ≡ sum (λ e → W m e * d e)
horner-explicit {zero} m d = refl
horner-explicit {suc k} m d = cong₂ _+_ (sym (N.+-identityʳ _))
  (trans (cong (m fzero *_) (horner-explicit (m ∘ fsuc) (d ∘ fsuc)))
    (trans (sym (sum-scale (m fzero) (λ e → W (m ∘ fsuc) e * d (fsuc e))))
      (sum-cong (λ e → sym (N.*-assoc (m fzero) (W (m ∘ fsuc) e) (d (fsuc e)))))))
  
-- Digits below the radix: a + n r = b + n s determines a = b and r = s.
digit-unique : ∀ {n a b r s} → a < n → b < n → a + n * r ≡ b + n * s → a ≡ b × r ≡ s
digit-unique {n} {a} {b} {r} {s} a<n b<n eq = a≡b , r≡s
  where
  instance _ : NonZero n
  _ = >-nonZero (N.≤-trans (s≤s z≤n) a<n)
  eq′ : a + r * n ≡ b + s * n
  eq′ = trans (cong (a +_) (N.*-comm r n)) (trans eq (cong (b +_) (N.*-comm n s)))
  a≡b : a ≡ b
  a≡b = trans (sym (m<n⇒m%n≡m a<n)) (trans (sym ([m+kn]%n≡m%n a r n))
    (trans (cong (_% n) eq′) (trans ([m+kn]%n≡m%n b s n) (m<n⇒m%n≡m b<n))))
  r≡s : r ≡ s
  r≡s = N.*-cancelˡ-≡ r s n (N.+-cancelˡ-≡ a _ _ (trans eq (cong (_+ n * s) (sym a≡b))))

-- Mixed-radix uniqueness.
horner-unique : ∀ {k} (m d d′ : Fin k → ℕ) → (∀ e → d e < m e) → (∀ e → d′ e < m e)
  → horner m d ≡ horner m d′ → ∀ e → d e ≡ d′ e
horner-unique {suc k} m d d′ b b′ eq fzero = proj₁ (digit-unique (b fzero) (b′ fzero) eq)
horner-unique {suc k} m d d′ b b′ eq (fsuc e) =
  horner-unique (m ∘ fsuc) (d ∘ fsuc) (d′ ∘ fsuc) (b ∘ fsuc) (b′ ∘ fsuc) (proj₂ (digit-unique (b fzero) (b′ fzero) eq)) e

------------------------------------------------------------------------
-- Graph encodings

-- δ x y p is p at x = y and 0 elsewhere.
δ : ∀ {v} → Fin v → Fin v → ℕ → ℕ
δ x y p = if ⌊ x ≟ y ⌋ then p else 0

δ-yes : ∀ {v} {x y : Fin v} {p} → x ≡ y → δ x y p ≡ p
δ-yes {_} {x} {y} eq with x ≟ y
... | yes _ = refl
... | no ¬eq = ⊥-elim (¬eq eq)

δ-no : ∀ {v} {x y : Fin v} {p} → x ≢ y → δ x y p ≡ 0
δ-no {_} {x} {y} ne with x ≟ y
... | yes eq = ⊥-elim (ne eq)
... | no _ = refl

δ-suc : ∀ {v} (x y : Fin v) p → δ (fsuc x) (fsuc y) p ≡ δ x y p
δ-suc x y p with x ≟ y
... | yes _ = refl
... | no _ = refl

δ-sum : ∀ {v} (y : Fin v) p → sum (λ x → δ x y p) ≡ p
δ-sum {suc v} fzero p = trans (cong₂ _+_ (δ-yes {suc v} {fzero} {fzero} {p} refl) (sum-zero {f = λ x → δ (fsuc x) fzero p} (λ x → δ-no {suc v} {fsuc x} {fzero} {p} (λ ()))))
  (N.+-identityʳ p)
δ-sum {suc v} (fsuc y) p = trans (cong₂ _+_ (δ-no {suc v} {fzero} {fsuc y} {p} (λ ())) (trans (sum-cong {f = λ x → δ (fsuc x) (fsuc y) p} {g = λ x → δ x y p} (λ x → δ-suc x y p)) (δ-sum y p))) refl

module Graph {k v : ℕ} (m : Fin k → ℕ) (m≥1 : ∀ e → 1 ≤ m e) (src tgt : Fin k → Fin v)
  (loopless : ∀ e → src e ≢ tgt e) where


  Label : Set
  Label = ∀ e → Fin (m e)

  -- Digit of the label a at vertex x on edge e.
  dig : Label → Fin v → Fin k → ℕ
  dig a x e = δ x (src e) (toℕ (a e)) + δ x (tgt e) (m e ∸ 1 ∸ toℕ (a e))

  enc : Label → Fin v → ℕ
  enc a x = sum (λ e → W m e * dig a x e)

  dig-src : ∀ (a : Label) {x e} → x ≡ src e → dig a x e ≡ toℕ (a e)
  dig-src a {x} {e} eq = trans (cong₂ _+_ (δ-yes {p = toℕ (a e)} eq) (δ-no {x = x} {y = tgt e} {p = m e ∸ 1 ∸ toℕ (a e)} (λ h → loopless e (trans (sym eq) h))))
    (N.+-identityʳ _)

  dig-tgt : ∀ (a : Label) {x e} → x ≡ tgt e → dig a x e ≡ m e ∸ 1 ∸ toℕ (a e)
  dig-tgt a {x} {e} eq = cong₂ _+_ (δ-no {x = x} {y = src e} {p = toℕ (a e)} (λ h → loopless e (trans (sym h) eq))) (δ-yes {p = m e ∸ 1 ∸ toℕ (a e)} eq)

  dig-none : ∀ (a : Label) {x e} → x ≢ src e → x ≢ tgt e → dig a x e ≡ 0
  dig-none a {e = e} ns nt = cong₂ _+_ (δ-no {p = toℕ (a e)} ns) (δ-no {p = m e ∸ 1 ∸ toℕ (a e)} nt)

  label-le : ∀ (a : Label) e → toℕ (a e) ≤ m e ∸ 1
  label-le a e = N.∸-monoˡ-≤ 1 (toℕ<n (a e))

  -- The source digit and the target digit of an edge add up to m e − 1.
  complement : ∀ (a : Label) e → toℕ (a e) + (m e ∸ 1 ∸ toℕ (a e)) ≡ m e ∸ 1
  complement a e = N.m+[n∸m]≡n (label-le a e)

  pred< : ∀ {n} → 1 ≤ n → n ∸ 1 < n
  pred< (s≤s _) = N.n<1+n _

  dig-bound : ∀ (a : Label) x e → dig a x e < m e
  dig-bound a x e = go (x ≟ src e) (x ≟ tgt e)
    where
    go : Dec (x ≡ src e) → Dec (x ≡ tgt e) → dig a x e < m e
    go (yes s) _ = subst (_< m e) (sym (dig-src a s)) (toℕ<n (a e))
    go (no _) (yes t) = subst (_< m e) (sym (dig-tgt a t))
      (N.≤-<-trans (N.m∸n≤m (m e ∸ 1) (toℕ (a e))) (pred< (m≥1 e)))
    go (no ns) (no nt) = subst (_< m e) (sym (dig-none a ns nt)) (m≥1 e)

  -- Mixed-radix uniqueness at a vertex: the encoding determines the labels of its incident edges.
  encode-injective : ∀ (a a′ : Label) x → enc a x ≡ enc a′ x → ∀ e → (x ≡ src e ⊎ x ≡ tgt e) → a e ≡ a′ e
  encode-injective a a′ x eq e inc = case inc
    where
    digits : dig a x e ≡ dig a′ x e
    digits = horner-unique m (dig a x) (dig a′ x) (dig-bound a x) (dig-bound a′ x)
      (trans (horner-explicit m _) (trans eq (sym (horner-explicit m _)))) e
    case : (x ≡ src e ⊎ x ≡ tgt e) → a e ≡ a′ e
    case (inj₁ s) = toℕ-injective (trans (sym (dig-src a s)) (trans digits (dig-src a′ s)))
    case (inj₂ t) = toℕ-injective (N.+-cancelʳ-≡ (m e ∸ 1 ∸ toℕ (a e)) (toℕ (a e)) (toℕ (a′ e))
      (trans (complement a e) (trans (sym (complement a′ e)) (cong (toℕ (a′ e) +_) tails))))
      where
      tails : m e ∸ 1 ∸ toℕ (a′ e) ≡ m e ∸ 1 ∸ toℕ (a e)
      tails = trans (sym (dig-tgt a′ t)) (trans (sym digits) (dig-tgt a t))

  enc-isolated : ∀ (a : Label) x → (∀ e → x ≢ src e) → (∀ e → x ≢ tgt e) → enc a x ≡ 0
  enc-isolated a x ns nt = sum-zero (λ e → trans (cong (W m e *_) (dig-none a (ns e) (nt e))) (N.*-zeroʳ (W m e)))

  -- Over all vertices a labeled edge contributes m e − 1 once.
  column-sum : ∀ (a : Label) e → sum (λ x → dig a x e) ≡ m e ∸ 1
  column-sum a e = trans (sum-add (λ x → δ x (src e) (toℕ (a e))) (λ x → δ x (tgt e) (m e ∸ 1 ∸ toℕ (a e))))
    (trans (cong₂ _+_ (δ-sum (src e) _) (δ-sum (tgt e) _)) (complement a e))

  -- Tightness: the encodings of all vertices sum to the constant Σ_e W e (m e − 1), whatever the labeling.
  tightness : ∀ (a : Label) → sum (enc a) ≡ sum (λ e → W m e * (m e ∸ 1))
  tightness a = trans (sum-swap (λ x e → W m e * dig a x e))
    (sum-cong (λ e → trans (sum-scale (W m e) (λ x → dig a x e)) (cong (W m e *_) (column-sum a e))))
