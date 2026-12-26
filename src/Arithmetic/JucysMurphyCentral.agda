{-# OPTIONS --safe --without-K #-}
-- X_m is central in ℤ[S_m], and the Jucys–Murphy elements commute: X_m X_k = X_k X_m.
--
-- Setting (conventions of `Arithmetic.JucysMurphyGroupAlgebra`): X_m = Σ_{j<m} (j m) lives in ℤ[Perm] and
-- involves the points 0,…,m. S_m denotes the permutations of {0,…,m-1}; these fix the point m.
--   * `Stab m σ τ`: σ, τ are mutually inverse maps of ℕ that preserve {0,…,m-1} and fix m, so σ is an element of S_m.
--   * `central`:     σ·X_m·σ⁻¹ ≃ X_m for every such σ, i.e. X_m commutes with all of ℤ[S_m].
--                    Proof: σ (j m) σ⁻¹ = (σ j  m) (`conj-tr'`, the conjugation of a transposition by any
--                    bijection), so conjugation reindexes the sum over j<m by the bijection σ of {0,…,m-1}
--                    (`Arithmetic.RangeSumReindex.reindex`).
--   * `commute-transposition`: (a b)·X_m ≃ X_m·(a b) for a, b < m; this is `central` for the involution (a b).
--   * `jm-commute`:  X_m ⊛ X_k ≃ X_k ⊛ X_m for all k, m (Okounkov–Vershik, Selecta Math. 2 (1996) 581–605,
--                    Prop. 2.1; Jucys, Rep. Math. Phys. 5 (1974)): for k < m, X_k is a sum of transpositions
--                    (j k), j<k<m, each in S_m, and the claim follows from bilinearity.
-- Compared with `commutes-low` (only the adjacent transpositions s_j), the argument here covers every permutation
-- of {0,…,m-1}. The group-algebra equality ≃ is that of `Arithmetic.PermGroupAlgebra`.
module Arithmetic.JucysMurphyCentral where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_)
open import Data.Nat.Properties using (≤-refl; <⇒≢; <-trans; n<1+n; <⇒≤; <-cmp; _≟_)
open import Data.Integer.Base using (ℤ; +_; _+_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open import Relation.Binary.PropositionalEquality
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Algebra.Structures using (IsRing)

open import Arithmetic.PermGroupAlgebra
open import Arithmetic.JucysMurphyRecursion using (tr; jm; jm₀)
open import Arithmetic.JucysMurphyGroupAlgebra using (gen; mapOne; jmE; sumP; eval-mapOne; unit)
open import Arithmetic.RangeSumReindex

------------------------------------------------------------------------
-- Conjugation of a transposition by a bijection

conj-tr' : ∀ (σ τ : Perm) → (∀ x → σ (τ x) ≡ x) → (∀ x → τ (σ x) ≡ x) → ∀ a b → a ≢ b →
  ∀ x → σ (tr a b (τ x)) ≡ tr (σ a) (σ b) x
conj-tr' σ τ στ τσ a b a≢b x = go (τ x ≟ a) (τ x ≟ b)
  where
  x=σ : ∀ {c} → τ x ≡ c → x ≡ σ c
  x=σ e = trans (sym (στ x)) (cong σ e)
  go : Dec (τ x ≡ a) → Dec (τ x ≡ b) → σ (tr a b (τ x)) ≡ tr (σ a) (σ b) x
  go (yes e) _ = trans (cong (λ z → σ (tr a b z)) e) (trans (cong σ (tr-at a b))
    (sym (trans (cong (tr (σ a) (σ b)) (x=σ e)) (tr-at (σ a) (σ b)))))
  go (no _) (yes e) = trans (cong (λ z → σ (tr a b z)) e) (trans (cong σ (tr-end a b))
    (sym (trans (cong (tr (σ a) (σ b)) (x=σ e)) (tr-end (σ a) (σ b)))))
  go (no x≢a) (no x≢b) = trans (cong σ (tr-away a b (τ x) x≢a x≢b))
    (trans (στ x) (sym (tr-away (σ a) (σ b) x (λ e → x≢a (trans (cong τ e) (τσ a))) (λ e → x≢b (trans (cong τ e) (τσ b))))))

-- evaluation of σ·x·τ: its terms are σ g τ
conj-eval' : ∀ φ σ τ x → eval φ (gen σ ⊛ (x ⊛ gen τ)) ≡ eval (λ g → φ (σ ∙ (g ∙ τ))) x
conj-eval' φ σ τ x =
  trans (trans (eval-bil _∙_ φ (gen σ) (x ⊛ gen τ)) (unit _))
    (trans (eval-bil _∙_ (λ b → φ (σ ∙ b)) x (gen τ))
      (eval-ext (λ g → unit (φ (σ ∙ (g ∙ τ)))) x))

sumP-jm₀ : ∀ φ m k → sumP φ (jm₀ k m) ≡ S k (λ i → φ (tr i m))
sumP-jm₀ φ m zero = refl
sumP-jm₀ φ m (suc k) = cong (λ z → φ (tr k m) + z) (sumP-jm₀ φ m k)

eval-jmE : ∀ φ m → eval φ (jmE m) ≡ S m (λ i → φ (tr i m))
eval-jmE φ m = trans (eval-mapOne φ (jm m)) (sumP-jm₀ φ m m)

------------------------------------------------------------------------
-- Centrality

-- σ ∈ S_m: mutually inverse maps of ℕ preserving {0,…,m-1} and fixing m
record Stab (m : ℕ) (σ τ : Perm) : Set where
  field
    στ : ∀ x → σ (τ x) ≡ x
    τσ : ∀ x → τ (σ x) ≡ x
    σ< : ∀ x → x < m → σ x < m
    τ< : ∀ x → x < m → τ x < m
    σ-fix : σ m ≡ m

central : ∀ m σ τ → Stab m σ τ → (gen σ ⊛ (jmE m ⊛ gen τ)) ≃ jmE m
central m σ τ st φ i =
  trans (conj-eval' φ σ τ (jmE m))
    (trans (eval-jmE (λ g → φ (σ ∙ (g ∙ τ))) m)
      (trans (S-cong m step)
        (trans (reindex m bij (λ k → φ (tr k m))) (sym (eval-jmE φ m)))))
  where
  open Stab st
  bij : Bij m σ τ
  bij = record { σ< = σ< ; τ< = τ< ; στ = λ x _ → στ x ; τσ = λ x _ → τσ x }
  step : ∀ k → k < m → φ (σ ∙ (tr k m ∙ τ)) ≡ φ (tr (σ k) m)
  step k k<m = i (λ x → trans (conj-tr' σ τ στ τσ k m (<⇒≢ k<m) x) (cong (λ z → tr (σ k) z x) σ-fix))

------------------------------------------------------------------------
-- Commutation with an involution

private
  module R = IsRing isRing

  ≃-setoid : Setoid _ _
  ≃-setoid = record { Carrier = Elt Perm ; _≈_ = _≃_ ; isEquivalence = R.isEquivalence }

  refl≃ : ∀ x → x ≃ x
  refl≃ x = R.refl {x}
  sym≃ : ∀ x y → x ≃ y → y ≃ x
  sym≃ x y = R.sym {x} {y}
  ⊛-cong : ∀ x x' y y' → x ≃ x' → y ≃ y' → (x ⊛ y) ≃ (x' ⊛ y')
  ⊛-cong x x' y y' = R.*-cong {x} {x'} {y} {y'}
  ⊛-assoc : ∀ x y z → ((x ⊛ y) ⊛ z) ≃ (x ⊛ (y ⊛ z))
  ⊛-assoc = R.*-assoc

gen-invol : ∀ s → (∀ x → s (s x) ≡ x) → (gen s ⊛ gen s) ≃ one
gen-invol s inv φ i =
  trans (trans (eval-bil _∙_ φ (gen s) (gen s)) (unit _))
    (trans (unit (φ (s ∙ s))) (trans (i inv) (sym (unit (φ (λ x → x))))))

-- g X g⁻¹ = X for an involution g implies g X = X g
commute-of-conj : ∀ s → (∀ x → s (s x) ≡ x) → ∀ X → (gen s ⊛ (X ⊛ gen s)) ≃ X → (gen s ⊛ X) ≃ (X ⊛ gen s)
commute-of-conj s inv X c = begin
  g ⊛ X                  ≈⟨ sym≃ ((g ⊛ X) ⊛ one) (g ⊛ X) (⊛-identityʳ (g ⊛ X)) ⟩
  (g ⊛ X) ⊛ one          ≈⟨ ⊛-cong (g ⊛ X) (g ⊛ X) one (g ⊛ g) (refl≃ (g ⊛ X)) (sym≃ (g ⊛ g) one (gen-invol s inv)) ⟩
  (g ⊛ X) ⊛ (g ⊛ g)      ≈⟨ sym≃ (((g ⊛ X) ⊛ g) ⊛ g) ((g ⊛ X) ⊛ (g ⊛ g)) (⊛-assoc (g ⊛ X) g g) ⟩
  ((g ⊛ X) ⊛ g) ⊛ g      ≈⟨ ⊛-cong ((g ⊛ X) ⊛ g) (g ⊛ (X ⊛ g)) g g (⊛-assoc g X g) (refl≃ g) ⟩
  (g ⊛ (X ⊛ g)) ⊛ g      ≈⟨ ⊛-cong (g ⊛ (X ⊛ g)) X g g c (refl≃ g) ⟩
  X ⊛ g                  ∎
  where
  open SetoidReasoning ≃-setoid
  g = gen s

tr-bound : ∀ {a b m} → a < m → b < m → ∀ x → x < m → tr a b x < m
tr-bound {a} {b} a<m b<m x x<m with tr-spec a b x
... | inj₁ (_ , t) = subst (_< _) (sym t) b<m
... | inj₂ (inj₁ (_ , t)) = subst (_< _) (sym t) a<m
... | inj₂ (inj₂ (_ , t)) = subst (_< _) (sym t) x<m

-- (a b) ∈ S_m for a ≠ b, a, b < m
tr-stab : ∀ {a b m} → a < m → b < m → Stab m (tr a b) (tr a b)
tr-stab {a} {b} {m} a<m b<m = record
  { στ = tr-inv a b ; τσ = tr-inv a b ; σ< = tr-bound a<m b<m ; τ< = tr-bound a<m b<m
  ; σ-fix = tr-away a b m (λ e → <⇒≢ a<m (sym e)) (λ e → <⇒≢ b<m (sym e)) }

commute-transposition : ∀ a b m → a < m → b < m → (gen (tr a b) ⊛ jmE m) ≃ (jmE m ⊛ gen (tr a b))
commute-transposition a b m a<m b<m =
  commute-of-conj (tr a b) (tr-inv a b) (jmE m) (central m (tr a b) (tr a b) (tr-stab a<m b<m))

------------------------------------------------------------------------
-- X_k commutes with X_m

-- the partial sum Σ_{j<r} (j k) of X_k, for r ≤ k < m, commutes with X_m
jm₀-commute : ∀ m k r → k < m → r ≤ k → (mapOne (jm₀ r k) ⊛ jmE m) ≃ (jmE m ⊛ mapOne (jm₀ r k))
jm₀-commute m k zero k<m r≤k φ i = sym (cong (eval φ) (bil-[]ʳ _∙_ (jmE m)))
jm₀-commute m k (suc j) k<m j<k = begin
  (G ++ T) ⊛ Y   ≈⟨ proj₂ R.distrib Y G T ⟩
  (G ⊛ Y) ++ (T ⊛ Y)   ≈⟨ ++-cong {G ⊛ Y} {Y ⊛ G} {T ⊛ Y} {Y ⊛ T} (commute-transposition j k m (<-trans j<k k<m) k<m) (jm₀-commute m k j k<m (<⇒≤ j<k)) ⟩
  (Y ⊛ G) ++ (Y ⊛ T)   ≈⟨ sym≃ (Y ⊛ (G ++ T)) ((Y ⊛ G) ++ (Y ⊛ T)) (proj₁ R.distrib Y G T) ⟩
  Y ⊛ (G ++ T)   ∎
  where
  open SetoidReasoning ≃-setoid
  G = gen (tr j k)
  T = mapOne (jm₀ j k)
  Y = jmE m

-- Okounkov–Vershik, Prop. 2.1: the Jucys–Murphy elements commute
jm-commute : ∀ k m → (jmE m ⊛ jmE k) ≃ (jmE k ⊛ jmE m)
jm-commute k m with <-cmp k m
... | tri< k<m _ _ = sym≃ (jmE k ⊛ jmE m) (jmE m ⊛ jmE k) (jm₀-commute m k k k<m ≤-refl)
... | tri≈ _ refl _ = refl≃ (jmE k ⊛ jmE k)
... | tri> _ _ m<k = jm₀-commute k m m m<k ≤-refl
