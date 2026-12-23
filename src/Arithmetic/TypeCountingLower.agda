{-# OPTIONS --safe --without-K #-}
-- Method-of-types lower bound (imports no ATG module), Stirling-free.
--
--   m^m ≤ (m+1)^N · multinomial(m₁,…,m_N) · ∏ mᵢ^{mᵢ},    m = Σ mᵢ,  0⁰ = 1,
--
-- the counting form of  |T(P)| ≥ (m+1)^{-N} exp(m·H(P))  for the type class of the empirical
-- distribution P = (mᵢ/m). It holds for every list, including m = 0 and zero counts.
-- Proof, by induction on the list. Binary step (`binomial-mode`): the terms
--     t_j = C(a+s, j) · a^j · s^{a+s−j}
-- of the binomial theorem for (a+s)^{a+s} increase up to j = a and decrease after it, because
--     (j+1)·s·t_{j+1} = (a+s−j)·a·t_j                                  (`ratio`).
-- Hence t_j ≤ t_a for all j, and the a+s+1 terms give (a+s)^{a+s} ≤ (a+s+1)·t_a (`binomial-sum-bound`).
-- Induction then uses s^s ≤ (s+1)^{N−1} · multinomial · ∏ and s+1 ≤ m+1.
-- The upper bound is `Arithmetic.TypeCounting.type-count-bound`.
-- Reference: Cover–Thomas, Elements of Information Theory, 2nd ed., Thm 11.1.3 (lower bound on |T(P)|)
--   and Lemma 11.1.3 (the type class of P is the most probable type class under Pⁿ);
--   Csiszár–Körner, Information Theory, Lemma 2.3. This is a constructive counterpart without logarithms.
module Arithmetic.TypeCountingLower where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Combinatorics using (_C_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality
open import Algebra.Bundles using (CommutativeSemiring)
import Algebra.Properties.CommutativeSemiring.Binomial *-+-commutativeSemiring as B
import Algebra.Definitions.RawSemiring (CommutativeSemiring.rawSemiring *-+-commutativeSemiring) as Raw
open import Data.Vec.Functional using (Vector; tail)
open import Arithmetic.Multinomial
open import Arithmetic.TypeCounting using (product-powers)

-- The bound m^m ≤ (m+1)^N · multinomial · ∏ mᵢ^mᵢ is `lower-bound`.
-- Binomial term t_j for (a+s)^(a+s).
bt : ℕ → ℕ → ℕ → ℕ
bt a s j = ((a + s) C j) * (a ^ j * s ^ ((a + s) ∸ j))

------------------------------------------------------------------------
-- Consecutive ratio

-- (j+1)·C(m,j+1) = (m−j)·C(m,j), with m = j+1+r.
absorb : ∀ j r → suc j * ((suc j + r) C suc j) ≡ suc r * ((suc j + r) C j)
absorb j r = *-cancelʳ-≡ (suc j * c1) (suc r * c0) (j ! * r !) {{j !* r !≢0}} (trans lhs (sym rhs))
  where
  m = suc j + r
  c1 = m C suc j
  c0 = m C j
  e1 : c1 * ((suc j) ! * ((m ∸ suc j) !)) ≡ m !
  e1 = choose-factorial m (suc j) (m≤m+n (suc j) r)
  e0 : c0 * (j ! * ((m ∸ j) !)) ≡ m !
  e0 = choose-factorial m j (≤-trans (n≤1+n j) (m≤m+n (suc j) r))
  d1 : m ∸ suc j ≡ r
  d1 = m+n∸m≡n (suc j) r
  d0 : m ∸ j ≡ suc r
  d0 = trans (cong (_∸ j) (sym (+-suc j r))) (m+n∸m≡n j (suc r))
  lhs : suc j * c1 * (j ! * r !) ≡ m !
  lhs = trans (arr1 (suc j) c1 (j !) (r !)) (subst (λ t → c1 * ((suc j) ! * t !) ≡ m !) d1 e1)
    where arr1 : ∀ a b c d → a * b * (c * d) ≡ b * ((a * c) * d)
          arr1 = solve-∀
  rhs : suc r * c0 * (j ! * r !) ≡ m !
  rhs = trans (arr2 (suc r) c0 (j !) (r !)) (subst (λ t → c0 * (j ! * t !) ≡ m !) d0 e0)
    where arr2 : ∀ a b c d → a * b * (c * d) ≡ b * (c * (a * d))
          arr2 = solve-∀

-- (j+1)·s·t_{j+1} = (m−j)·a·t_j, in terms of m = j+1+r.
ratio : ∀ j r a s → (suc j + r ≡ a + s) →
  (suc j * s) * bt a s (suc j) ≡ (suc r * a) * bt a s j
ratio j r a s e = begin
  (suc j * s) * (((a + s) C suc j) * (a ^ suc j * s ^ ((a + s) ∸ suc j)))
    ≡⟨ cong (λ t → (suc j * s) * (((a + s) C suc j) * (a ^ suc j * s ^ t))) d1 ⟩
  (suc j * s) * (((a + s) C suc j) * ((a * a ^ j) * s ^ r))
    ≡⟨ step1 (suc j) s ((a + s) C suc j) (a ^ j) (s ^ r) a ⟩
  (suc j * ((a + s) C suc j)) * (s * a * (a ^ j * s ^ r))
    ≡⟨ cong (_* (s * a * (a ^ j * s ^ r))) key ⟩
  (suc r * ((a + s) C j)) * (s * a * (a ^ j * s ^ r))
    ≡⟨ step2 (suc r) ((a + s) C j) s a (a ^ j) (s ^ r) ⟩
  (suc r * a) * (((a + s) C j) * (a ^ j * s ^ suc r))
    ≡⟨ cong (λ t → (suc r * a) * (((a + s) C j) * (a ^ j * s ^ t))) (sym d0) ⟩
  (suc r * a) * (((a + s) C j) * (a ^ j * s ^ ((a + s) ∸ j))) ∎
  where
  open ≡-Reasoning
  d1 : (a + s) ∸ suc j ≡ r
  d1 = trans (cong (_∸ suc j) (sym e)) (m+n∸m≡n (suc j) r)
  d0 : (a + s) ∸ j ≡ suc r
  d0 = trans (cong (_∸ j) (sym e)) (trans (cong (_∸ j) (sym (+-suc j r))) (m+n∸m≡n j (suc r)))
  key : suc j * ((a + s) C suc j) ≡ suc r * ((a + s) C j)
  key = subst (λ m → suc j * (m C suc j) ≡ suc r * (m C j)) e (absorb j r)
  step1 : ∀ x y c A S a′ → (x * y) * (c * ((a′ * A) * S)) ≡ (x * c) * (y * a′ * (A * S))
  step1 = solve-∀
  step2 : ∀ x c y a′ A S → (x * c) * (y * a′ * (A * S)) ≡ (x * a′) * (c * (A * (y * S)))
  step2 = solve-∀

------------------------------------------------------------------------
-- Unimodality of the binomial terms

private
  -- m = j+1+r  ⇒  m − j = r+1.
  diff0 : ∀ j r a s → suc j + r ≡ a + s → (a + s) ∸ j ≡ suc r
  diff0 j r a s e = trans (cong (_∸ j) (sym e)) (trans (cong (_∸ j) (sym (+-suc j r))) (m+n∸m≡n j (suc r)))

  exists-r : ∀ j a s → suc j ≤ a + s → ∃ λ r → suc j + r ≡ a + s
  exists-r j a s le = m≤n⇒∃[o]m+o≡n le

  zero-pow : ∀ r → 0 ^ suc r ≡ 0
  zero-pow r = refl

  s≤r : ∀ {j r a s} → suc j ≤ a → suc j + r ≡ a + s → s ≤ r
  s≤r {j} {r} {a} {s} sj≤a e with m≤n⇒∃[o]m+o≡n sj≤a
  ... | o , eq = subst (s ≤_) (sym r≡) (m≤n+m s o)
    where
    r≡ : r ≡ o + s
    r≡ = +-cancelˡ-≡ (suc j) r (o + s)
           (trans e (trans (cong (_+ s) (sym eq)) (+-assoc (suc j) o s)))

  sr≤s : ∀ {j r a s} → a ≤ j → suc j + r ≡ a + s → suc r ≤ s
  sr≤s {j} {r} {a} {s} a≤j e with m≤n⇒∃[o]m+o≡n a≤j
  ... | o , eq = subst (suc r ≤_) (sym s≡) (s≤s (m≤n+m r o))
    where
    s≡ : s ≡ suc (o + r)
    s≡ = +-cancelˡ-≡ a s (suc (o + r))
           (trans (sym e) (trans (cong (λ t → suc t + r) (sym eq))
             (trans (cong suc (+-assoc a o r)) (sym (+-suc a (o + r))))))

up : ∀ a s j → suc j ≤ a → bt a s j ≤ bt a s (suc j)
up a s j sj≤a with exists-r j a s (≤-trans sj≤a (m≤m+n a s))
... | r , e with s
... | zero = subst (_≤ bt a zero (suc j)) (sym z) z≤n
  where
  z : bt a zero j ≡ 0
  z = trans (cong (λ t → ((a + zero) C j) * (a ^ j * 0 ^ t)) (diff0 j r a zero e))
            (trans (cong (λ t → ((a + zero) C j) * t) (*-zeroʳ (a ^ j))) (*-zeroʳ ((a + zero) C j)))
... | suc s′ = *-cancelˡ-≤ (suc j * suc s′) {{m*n≢0 (suc j) (suc s′)}}
      (≤-trans (*-monoˡ-≤ (bt a (suc s′) j) coef) (≤-reflexive (sym (ratio j r a (suc s′) e))))
  where
  coef : suc j * suc s′ ≤ suc r * a
  coef = ≤-trans (*-mono-≤ sj≤a (≤-step (s≤r sj≤a e))) (≤-reflexive (*-comm a (suc r)))

down : ∀ a s j → a ≤ j → suc j ≤ a + s → bt a s (suc j) ≤ bt a s j
down a s j a≤j sj≤m with exists-r j a s sj≤m
... | r , e with s
... | zero = ⊥-elim (1+n≰n (≤-trans sj≤m (≤-trans (≤-reflexive (+-identityʳ a)) a≤j)))
... | suc s′ = *-cancelˡ-≤ (suc j * suc s′) {{m*n≢0 (suc j) (suc s′)}}
      (≤-trans (≤-reflexive (ratio j r a (suc s′) e)) (*-monoˡ-≤ (bt a (suc s′) j) coef))
  where
  coef : suc r * a ≤ suc j * suc s′
  coef = ≤-trans (*-mono-≤ (sr≤s a≤j e) (≤-step a≤j)) (≤-reflexive (*-comm (suc s′) (suc j)))

climb : ∀ a s d j → j + d ≡ a → bt a s j ≤ bt a s a
climb a s zero j e = ≤-reflexive (cong (bt a s) (trans (sym (+-identityʳ j)) e))
climb a s (suc d) j e = ≤-trans (up a s j (≤-reflexive′ e)) (climb a s d (suc j) (trans (sym (+-suc j d)) e))
  where
  ≤-reflexive′ : j + suc d ≡ a → suc j ≤ a
  ≤-reflexive′ e′ = subst (suc j ≤_) e′ (≤-trans (s≤s (m≤m+n j d)) (≤-reflexive (sym (+-suc j d))))

descend : ∀ a s d → a + d ≤ a + s → bt a s (a + d) ≤ bt a s a
descend a s zero _ = ≤-reflexive (cong (bt a s) (+-identityʳ a))
descend a s (suc d) le = ≤-trans (subst (λ t → bt a s t ≤ bt a s (a + d)) (sym (+-suc a d))
    (down a s (a + d) (m≤m+n a d) (subst (_≤ a + s) (+-suc a d) le)))
  (descend a s d (≤-trans (n≤1+n (a + d)) (subst (_≤ a + s) (+-suc a d) le)))

mode : ∀ a s j → j ≤ a + s → bt a s j ≤ bt a s a
mode a s j j≤m with ≤-total j a
... | inj₁ j≤a with m≤n⇒∃[o]m+o≡n j≤a
...   | d , e = climb a s d j e
mode a s j j≤m | inj₂ a≤j with m≤n⇒∃[o]m+o≡n a≤j
...   | d , e = subst (λ t → bt a s t ≤ bt a s a) e (descend a s d (subst (_≤ a + s) (sym e) j≤m))

------------------------------------------------------------------------
-- Summing the terms

private
  ×≡* : ∀ n x → n Raw.× x ≡ n * x
  ×≡* zero x = refl
  ×≡* (suc n) x = cong (x +_) (×≡* n x)

  ^≡ : ∀ x n → x Raw.^ n ≡ x ^ n
  ^≡ x zero = refl
  ^≡ x (suc n) = cong (x *_) (^≡ x n)

  term-value : ∀ x y n (k : Fin (suc n)) → B.binomialTerm x y n k ≡ (n C toℕ k) * (x ^ toℕ k * y ^ (n ∸ toℕ k))
  term-value x y n k = trans (×≡* (n C toℕ k) _) (cong ((n C toℕ k) *_) (cong₂ _*_ (^≡ x (toℕ k)) (^≡ y (n ∸ toℕ k))))

  sum-bound : ∀ {n} (f : Vector ℕ n) M → (∀ i → f i ≤ M) → Raw.sum f ≤ n * M
  sum-bound {zero} f M h = z≤n
  sum-bound {suc n} f M h = +-mono-≤ (h Data.Fin.Base.zero) (sum-bound (tail f) M (λ i → h (Data.Fin.Base.suc i)))

-- (a+s)^(a+s) ≤ (a+s+1)·t_a.
binomial-sum-bound : ∀ a s → (a + s) ^ (a + s) ≤ suc (a + s) * bt a s a
binomial-sum-bound a s = begin
  (a + s) ^ (a + s)           ≡⟨ sym (^≡ (a + s) (a + s)) ⟩
  (a + s) Raw.^ (a + s)       ≡⟨ B.theorem (a + s) a s ⟩
  B.binomialExpansion a s (a + s) ≤⟨ sum-bound (B.binomialTerm a s (a + s)) (bt a s a) (λ i →
      ≤-trans (≤-reflexive (term-value a s (a + s) i)) (mode a s (toℕ i) (≤-pred (toℕ<n i)))) ⟩
  suc (a + s) * bt a s a ∎
  where open ≤-Reasoning

------------------------------------------------------------------------
-- The list bound

lower-bound : ∀ ms → sum ms ^ sum ms ≤ suc (sum ms) ^ length ms * (multinomial ms * product-powers ms)
lower-bound [] = s≤s z≤n
lower-bound (a ∷ ms) = begin
  (a + s) ^ (a + s)
    ≤⟨ binomial-sum-bound a s ⟩
  suc (a + s) * (((a + s) C a) * (a ^ a * s ^ ((a + s) ∸ a)))
    ≡⟨ cong (λ t → suc (a + s) * (((a + s) C a) * (a ^ a * s ^ t))) (m+n∸m≡n a s) ⟩
  suc (a + s) * (((a + s) C a) * (a ^ a * s ^ s))
    ≤⟨ *-monoʳ-≤ (suc (a + s)) (*-monoʳ-≤ ((a + s) C a) (*-monoʳ-≤ (a ^ a) step)) ⟩
  suc (a + s) * (((a + s) C a) * (a ^ a * (suc (a + s) ^ N * (mult * P))))
    ≡⟨ arr (suc (a + s)) ((a + s) C a) (a ^ a) (suc (a + s) ^ N) mult P ⟩
  suc (a + s) ^ suc N * ((((a + s) C a) * mult) * (a ^ a * P)) ∎
  where
  open ≤-Reasoning
  s = sum ms
  N = length ms
  mult = multinomial ms
  P = product-powers ms
  step : s ^ s ≤ suc (a + s) ^ N * (mult * P)
  step = ≤-trans (lower-bound ms) (*-monoˡ-≤ (mult * P) (^-monoˡ-≤ N (s≤s (m≤n+m s a))))
  arr : ∀ u c A U m p → u * (c * (A * (U * (m * p)))) ≡ (u * U) * ((c * m) * (A * p))
  arr = solve-∀
