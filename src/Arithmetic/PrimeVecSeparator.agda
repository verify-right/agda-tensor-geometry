{-# OPTIONS --safe --without-K #-}
-- Antisymmetry of the log-cone order over an ordered abelian group A (Arithmetic.PrimeVec).
--
-- Generalises Arithmetic.LogConeSeparator from ℕ-coefficients to any `OrderedAbGroup`.
-- For a finite certificate whose terms have n ≤ M let k_p = ⌊log₂ p^N⌋, N = M²+1 and
--     L(v) = Σ_{p ∈ [2,M+1]} k_p · v(p)     (ℕ-multiples in A).
-- L is additive, L(c·λ(n) − c·λ(m)) = d·c for some d ≥ 1 when m < n
-- (`Arithmetic.LogConeGenerators.gen-positive`), and L(g) = 0 for n = m.  Hence a
-- nonnegative combination Σ c_j g_j with L = 0 has every c_j g_j = 0, and x ≤ y ≤ x gives x = y.
-- Assumptions on A: exactly those of `OrderedAbGroup`.
open import Arithmetic.OrderedAbGroup

module Arithmetic.PrimeVecSeparator (G : OrderedAbGroup) where

open import Algebra.Bundles using (AbelianGroup)
open import Arithmetic.LogConeBounds using (kf; K)
import Arithmetic.LogConeGenerators as LG
open import Arithmetic.PrimeExponent using (pv)
open import Arithmetic.PrimeProduct using (Sm)
open import Arithmetic.PrimeVec G
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.PropositionalEquality as PE

open OrderedAbGroup G
open Laws G
open import Algebra.Properties.Group (AbelianGroup.group abGroup) using (∙-cancelˡ; ∙-cancelʳ)
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Natural-number sums

Sm-ext : ∀ i {f g : ℕ → ℕ} → (∀ p → f p PE.≡ g p) → Sm i f PE.≡ Sm i g
Sm-ext zero h = PE.refl
Sm-ext (suc i) {f} {g} h = PE.cong₂ ℕ._+_ (Sm-ext i h) (h (2 ℕ.+ i))

Sm-+ : ∀ i (f g : ℕ → ℕ) → Sm i (λ p → f p ℕ.+ g p) PE.≡ Sm i f ℕ.+ Sm i g
Sm-+ zero f g = PE.refl
Sm-+ (suc i) f g = PE.trans (PE.cong (ℕ._+ (f (2 ℕ.+ i) ℕ.+ g (2 ℕ.+ i))) (Sm-+ i f g)) (reg (Sm i f) (Sm i g) (f (2 ℕ.+ i)) (g (2 ℕ.+ i)))
  where
  reg : ∀ a b c d → a ℕ.+ b ℕ.+ (c ℕ.+ d) PE.≡ (a ℕ.+ c) ℕ.+ (b ℕ.+ d)
  reg = solve-∀

-- A + b = B + a and B < A give b < a.
order-lem : ∀ A B a b → B ℕ.< A → A ℕ.+ b PE.≡ B ℕ.+ a → b ℕ.< a
order-lem A B a b B<A eq with NP.≤-<-connex a b
... | inj₂ b<a = b<a
... | inj₁ a≤b = ⊥-elim (NP.<-irrefl (PE.sym eq) (NP.+-mono-<-≤ B<A a≤b))

------------------------------------------------------------------------
-- The functional L_k(v) = Σ_{p ∈ [2,i+1]} k_p · v(p)

LS : ℕ → (ℕ → ℕ) → Vec → Carrier
LS zero k v = ε
LS (suc i) k v = LS i k v ∙ (k (2 ℕ.+ i) · v (2 ℕ.+ i))

LS-cong : ∀ i k {u v} → u ≐ v → LS i k u ≈ LS i k v
LS-cong zero k h = refl
LS-cong (suc i) k h = ∙-cong (LS-cong i k h) (·-cong (k (2 ℕ.+ i)) (h (2 ℕ.+ i)))

LS-𝟎 : ∀ i k → LS i k 𝟎 ≈ ε
LS-𝟎 zero k = refl
LS-𝟎 (suc i) k = trans (∙-cong (LS-𝟎 i k) (·-ε (k (2 ℕ.+ i)))) (identityʳ ε)

LS-⊕ : ∀ i k u v → LS i k (u ⊕ v) ≈ LS i k u ∙ LS i k v
LS-⊕ zero k u v = sym (identityˡ ε)
LS-⊕ (suc i) k u v = begin
  LS i k (u ⊕ v) ∙ (k p · (u p ∙ v p))               ≈⟨ ∙-cong (LS-⊕ i k u v) (·-∙ (k p) (u p) (v p)) ⟩
  (LS i k u ∙ LS i k v) ∙ (k p · u p ∙ k p · v p)    ≈⟨ rearr _ _ _ _ ⟩
  (LS i k u ∙ k p · u p) ∙ (LS i k v ∙ k p · v p)    ∎
  where p = 2 ℕ.+ i

-- L(c·λ(n) − c·λ(m)) + (Σ k_p v_p(m))·c = (Σ k_p v_p(n))·c
LS-gen : ∀ i k c n m → LS i k (gen c n m) ∙ (Sm i (λ p → k p ℕ.* pv p m) · c) ≈ Sm i (λ p → k p ℕ.* pv p n) · c
LS-gen zero k c n m = identityˡ ε
LS-gen (suc i) k c n m = begin
  (L ∙ q · g) ∙ ((u ℕ.+ q ℕ.* b) · c)       ≈⟨ ∙-cong refl (·-+ u (q ℕ.* b) c) ⟩
  (L ∙ q · g) ∙ (u · c ∙ (q ℕ.* b) · c)     ≈⟨ rearr _ _ _ _ ⟩
  (L ∙ u · c) ∙ (q · g ∙ (q ℕ.* b) · c)     ≈⟨ ∙-cong (LS-gen i k c n m) step ⟩
  v · c ∙ (q ℕ.* a) · c                     ≈⟨ sym (·-+ v (q ℕ.* a) c) ⟩
  (v ℕ.+ q ℕ.* a) · c                       ∎
  where
  p = 2 ℕ.+ i
  q = k p
  a = pv p n
  b = pv p m
  L = LS i k (gen c n m)
  u = Sm i (λ r → k r ℕ.* pv r m)
  v = Sm i (λ r → k r ℕ.* pv r n)
  g = (a · c) ∙ (b · c) ⁻¹
  gm : g ∙ b · c ≈ a · c
  gm = trans (assoc (a · c) ((b · c) ⁻¹) (b · c)) (trans (∙-cong refl (inverseˡ (b · c))) (identityʳ (a · c)))
  step : q · g ∙ (q ℕ.* b) · c ≈ (q ℕ.* a) · c
  step = begin
    q · g ∙ (q ℕ.* b) · c   ≈⟨ ∙-cong refl (sym (·-* q b c)) ⟩
    q · g ∙ q · (b · c)     ≈⟨ sym (·-∙ q g (b · c)) ⟩
    q · (g ∙ b · c)         ≈⟨ ·-cong q gm ⟩
    q · (a · c)             ≈⟨ ·-* q a c ⟩
    (q ℕ.* a) · c           ∎

------------------------------------------------------------------------
-- A generator is "good" for L_M: L g is nonnegative and L g = 0 forces g = 0.

modulus : ℕ → ℕ
modulus M = suc (M ℕ.* M)

kM : ℕ → ℕ → ℕ
kM M = kf (modulus M)

LM : ℕ → Vec → Carrier
LM M = LS M (kM M)

GoodT : ℕ → Term → Set
GoodT M (c , n , m) = P (LM M (gen c n m)) × (LM M (gen c n m) ≈ ε → gen c n m ≐ 𝟎)

gen-ε : ∀ {c} n m → c ≈ ε → gen c n m ≐ 𝟎
gen-ε {c} n m h p = trans (∙-cong (trans (·-cong (pv p n) h) (·-ε (pv p n))) (⁻¹-cong (trans (·-cong (pv p m) h) (·-ε (pv p m))))) (trans (∙-cong refl ε⁻¹≈ε) (identityʳ ε))
  where open import Algebra.Properties.Group (AbelianGroup.group abGroup) using (ε⁻¹≈ε)

gen-diag : ∀ c n → gen c n n ≐ 𝟎
gen-diag c n p = inverseʳ (pv p n · c)

-- B < A and A + b = B + a with the Sm-sums for p ↦ k_p·v_p(·)
strict : ∀ M n m → 1 ℕ.≤ m → m ℕ.< n → n ℕ.≤ M →
  Sm M (λ p → kM M p ℕ.* pv p m) ℕ.< Sm M (λ p → kM M p ℕ.* pv p n)
strict M n m 1≤m m<n n≤M = order-lem A B a b B<A eq
  where
  k = kM M
  A = Sm M (λ p → k p ℕ.* LG.pos n m p)
  B = Sm M (λ p → k p ℕ.* LG.neg n m p)
  a = Sm M (λ p → k p ℕ.* pv p n)
  b = Sm M (λ p → k p ℕ.* pv p m)
  B<A : B ℕ.< A
  B<A = LG.gen-positive (modulus M) M n m 1≤m m<n (NP.≤-trans n≤M (NP.n≤1+n M))
    (ℕ.s≤s (NP.*-mono-≤ n≤M (NP.≤-trans (NP.<⇒≤ m<n) n≤M)))
  split : ∀ (f g : ℕ → ℕ) → Sm M (λ p → k p ℕ.* (f p ℕ.+ g p)) PE.≡ Sm M (λ p → k p ℕ.* f p) ℕ.+ Sm M (λ p → k p ℕ.* g p)
  split f g = PE.trans (Sm-ext M (λ p → NP.*-distribˡ-+ (k p) (f p) (g p))) (Sm-+ M (λ p → k p ℕ.* f p) (λ p → k p ℕ.* g p))
  eq : A ℕ.+ b PE.≡ B ℕ.+ a
  eq = PE.trans (PE.sym (split (LG.pos n m) (λ p → pv p m)))
         (PE.trans (Sm-ext M (λ p → PE.cong (k p ℕ.*_) (LG.monus-eq (pv p n) (pv p m)))) (split (LG.neg n m) (λ p → pv p n)))

-- L g = d·c with d ≥ 1
pos-form : ∀ {x y : ℕ} → y ℕ.< x → ∃ λ e → x PE.≡ y ℕ.+ suc e
pos-form {x} {y} y<x = go (x ℕ.∸ y) (NP.m<n⇒0<n∸m y<x) (NP.m+[n∸m]≡n (NP.<⇒≤ y<x))
  where
  go : ∀ d → 0 ℕ.< d → y ℕ.+ d PE.≡ x → ∃ λ e → x PE.≡ y ℕ.+ suc e
  go (suc e) _ h = e , PE.sym h

termGood : ∀ M c n m → P c → 1 ℕ.≤ m → m ℕ.≤ n → n ℕ.≤ M → GoodT M (c , n , m)
termGood M c n m pc 1≤m m≤n n≤M with NP.m≤n⇒m<n∨m≡n m≤n
... | inj₂ PE.refl = P-cong (sym d0) P-0 , λ _ → gen-diag c m
  where d0 : LM M (gen c m m) ≈ ε
        d0 = trans (LS-cong M (kM M) (gen-diag c m)) (LS-𝟎 M (kM M))
... | inj₁ m<n with pos-form (strict M n m 1≤m m<n n≤M)
...   | e , a≡b+d = P-cong (sym Lg) (·-P (suc e) pc) , van
  where
  k = kM M
  a = Sm M (λ p → k p ℕ.* pv p n)
  b = Sm M (λ p → k p ℕ.* pv p m)
  Lg : LM M (gen c n m) ≈ suc e · c
  Lg = ∙-cancelʳ (b · c) _ _ (begin
    LM M (gen c n m) ∙ b · c   ≈⟨ LS-gen M k c n m ⟩
    a · c                      ≈⟨ ·-ℕ-cong a≡b+d c ⟩
    (b ℕ.+ suc e) · c          ≈⟨ ·-+ b (suc e) c ⟩
    b · c ∙ suc e · c          ≈⟨ comm _ _ ⟩
    suc e · c ∙ b · c          ∎)
  van : LM M (gen c n m) ≈ ε → gen c n m ≐ 𝟎
  van h = gen-ε n m (·-vanish e pc (trans (sym Lg) h))

------------------------------------------------------------------------
-- Certificates

-- common bound for the ranks n of a certificate
bd : List Term → ℕ
bd [] = 0
bd ((c , n , m) ∷ r) = n ℕ.+ bd r

bd-all : ∀ s → All (λ t → proj₁ (proj₂ t) ℕ.≤ bd s) s
bd-all [] = []
bd-all ((c , n , m) ∷ r) = NP.m≤m+n n (bd r) ∷ All.map (λ le → NP.≤-trans le (NP.m≤n+m (bd r) n)) (bd-all r)

goods : ∀ M s → All Valid s → All (λ t → proj₁ (proj₂ t) ℕ.≤ M) s → All (GoodT M) s
goods M [] [] [] = []
goods M ((c , n , m) ∷ r) ((pc , 1≤m , m≤n) ∷ vs) (n≤M ∷ ls) = termGood M c n m pc 1≤m m≤n n≤M ∷ goods M r vs ls

sum-P : ∀ M s → All (GoodT M) s → P (LM M (sum s))
sum-P M [] [] = P-cong (sym (LS-𝟎 M (kM M))) P-0
sum-P M ((c , n , m) ∷ r) (g ∷ gs) = P-cong (sym (LS-⊕ M (kM M) (gen c n m) (sum r))) (P-+ (proj₁ g) (sum-P M r gs))

sum-vanish : ∀ M s → All (GoodT M) s → LM M (sum s) ≈ ε → sum s ≐ 𝟎
sum-vanish M [] [] h p = refl
sum-vanish M ((c , n , m) ∷ r) (g ∷ gs) h p =
  trans (∙-cong (proj₂ g (proj₁ both) p) (sum-vanish M r gs (proj₂ both) p)) (identityˡ ε)
  where
  both = both-zero (proj₁ g) (sum-P M r gs) (trans (sym (LS-⊕ M (kM M) (gen c n m) (sum r))) h)

-- Antisymmetry of the cone order.
≤v-antisym : ∀ {x y} → x ≤v y → y ≤v x → x ≐ y
≤v-antisym {x} {y} (s , cs , e) (t , ct , f) p = sym (trans (e p) (trans (∙-cong refl (sum-s p)) (identityʳ (x p))))
  where
  M = bd (s ++ t)
  gst = goods M (s ++ t) (++⁺ cs ct) (bd-all (s ++ t))
  gs = proj₁ (++⁻ s gst)
  gt = proj₂ (++⁻ s gst)
  st≐0 : sum (s ++ t) ≐ 𝟎
  st≐0 j = ∙-cancelˡ (x j) _ _ (begin
    x j ∙ sum (s ++ t) j        ≈⟨ ∙-cong refl (sum-++ s t j) ⟩
    x j ∙ (sum s j ∙ sum t j)   ≈⟨ sym (assoc (x j) (sum s j) (sum t j)) ⟩
    (x j ∙ sum s j) ∙ sum t j   ≈⟨ ∙-cong (sym (e j)) refl ⟩
    y j ∙ sum t j               ≈⟨ sym (f j) ⟩
    x j                         ≈⟨ sym (identityʳ (x j)) ⟩
    x j ∙ ε                     ∎)
  L0 : LM M (sum s) ∙ LM M (sum t) ≈ ε
  L0 = trans (sym (LS-⊕ M (kM M) (sum s) (sum t))) (trans (LS-cong M (kM M) (λ j → trans (sym (sum-++ s t j)) (st≐0 j))) (LS-𝟎 M (kM M)))
  sum-s : sum s ≐ 𝟎
  sum-s = sum-vanish M s gs (proj₁ (both-zero (sum-P M s gs) (sum-P M t gt) L0))
