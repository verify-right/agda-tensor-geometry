{-# OPTIONS --safe --without-K #-}
-- Antisymmetry of the log-cone order for the generators λ(n) − λ(m), n > m ≥ 1.
--
-- The generators are the vectors g with g p = v_p(n) − v_p(m) for some n > m ≥ 1.  For a finite list of
-- generators with n ≤ M, the functional L(v) = Σ_{p ∈ [2,M+1]} k_p v(p), k_p = ⌊log₂ p^N⌋, N = M² + 1,
-- is additive and strictly positive on every generator (`Arithmetic.LogConeGenerators.gen-positive`).
-- That discharges `Arithmetic.LogCone.Separator`.
module Arithmetic.LogConeSeparator where

open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; _+_; _*_; -_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
open import Level using (0ℓ)
open import Relation.Unary using (Pred)
open import Arithmetic.LogCone
open import Arithmetic.PrimeExponent using (pv)
open import Arithmetic.PrimeProduct using (Sm)
open import Arithmetic.LogConeBounds using (kf; K)
import Arithmetic.LogConeGenerators as G

-- g = λ(n) − λ(m)
GenData : ℕ → ℕ → Vec → Set
GenData n m g = 1 ℕ.≤ m × m ℕ.< n × ∀ p → g p ≡ + pv p n - + pv p m

Gen : Pred Vec 0ℓ
Gen g = ∃ λ n → ∃ λ m → GenData n m g

------------------------------------------------------------------------
-- The functional L_{i,k}(v) = Σ_{p ∈ [2,i+1]} k_p v(p)

LZ : ℕ → (ℕ → ℕ) → Vec → ℤ
LZ zero k v = 0ℤ
LZ (suc i) k v = LZ i k v + (+ k (2 ℕ.+ i)) * v (2 ℕ.+ i)

LZ-cong : ∀ i k {u v} → u ≈ v → LZ i k u ≡ LZ i k v
LZ-cong zero k h = refl
LZ-cong (suc i) k h = cong₂ _+_ (LZ-cong i k h) (cong (λ z → + k (2 ℕ.+ i) * z) (h (2 ℕ.+ i)))

LZ-+ : ∀ i k u v → LZ i k (u ⊕ v) ≡ LZ i k u + LZ i k v
LZ-+ zero k u v = refl
LZ-+ (suc i) k u v = trans (cong (λ z → z + (+ k (2 ℕ.+ i)) * (u (2 ℕ.+ i) + v (2 ℕ.+ i))) (LZ-+ i k u v)) (regroup (LZ i k u) (LZ i k v) (+ k (2 ℕ.+ i)) (u (2 ℕ.+ i)) (v (2 ℕ.+ i)))
  where
  regroup : ∀ x y c a b → x + y + c * (a + b) ≡ (x + c * a) + (y + c * b)
  regroup = solve-∀

-- L on a vector of the form +a − +b
LZ-diff : ∀ i k (a b : ℕ → ℕ) g → (∀ p → g p ≡ + a p - + b p) →
  LZ i k g ≡ + Sm i (λ p → k p ℕ.* a p) - + Sm i (λ p → k p ℕ.* b p)
LZ-diff zero k a b g h = refl
LZ-diff (suc i) k a b g h = begin
  LZ i k g + (+ k p) * g p
    ≡⟨ cong₂ _+_ (LZ-diff i k a b g h) (cong ((+ k p) *_) (h p)) ⟩
  (+ A - + B) + (+ k p) * (+ a p - + b p)
    ≡⟨ regroup (+ A) (+ B) (+ k p) (+ a p) (+ b p) ⟩
  (+ A + (+ k p) * (+ a p)) - (+ B + (+ k p) * (+ b p))
    ≡⟨ cong₂ _-_ (cong (λ z → + A + z) (sym (ZP.pos-* (k p) (a p)))) (cong (λ z → + B + z) (sym (ZP.pos-* (k p) (b p)))) ⟩
  (+ A + + (k p ℕ.* a p)) - (+ B + + (k p ℕ.* b p))
    ≡⟨ cong₂ _-_ (sym (ZP.pos-+ A (k p ℕ.* a p))) (sym (ZP.pos-+ B (k p ℕ.* b p))) ⟩
  + (A ℕ.+ k p ℕ.* a p) - + (B ℕ.+ k p ℕ.* b p) ∎
  where
  open ≡-Reasoning
  p = 2 ℕ.+ i
  A = Sm i (λ q → k q ℕ.* a q)
  B = Sm i (λ q → k q ℕ.* b q)
  regroup : ∀ A B c x y → (A - B) + c * (x - y) ≡ (A + c * x) - (B + c * y)
  regroup = solve-∀

------------------------------------------------------------------------
-- Positivity on a generator

diff-split : ∀ x y → + x - + y ≡ + (x ℕ.∸ y) - + (y ℕ.∸ x)
diff-split x y with NP.≤-total x y
... | inj₁ x≤y = trans (ZP.m-n≡m⊖n x y) (trans (ZP.⊖-≤ x≤y) (trans (sym (ZP.+-identityˡ (- + (y ℕ.∸ x))))
  (cong (λ z → + z - + (y ℕ.∸ x)) (sym (NP.m≤n⇒m∸n≡0 x≤y)))))
... | inj₂ y≤x = trans (ZP.m-n≡m⊖n x y) (trans (ZP.⊖-≥ y≤x) (trans (sym (ZP.+-identityʳ (+ (x ℕ.∸ y))))
  (cong (λ z → + (x ℕ.∸ y) - + z) (sym (NP.m≤n⇒m∸n≡0 y≤x)))))

positive-diff : ∀ x y → x ℕ.< y → 0ℤ ℤ.< + y - + x
positive-diff x y x<y = subst (0ℤ ℤ.<_) (sym (trans (ZP.m-n≡m⊖n y x) (ZP.⊖-≥ (NP.<⇒≤ x<y))))
  (ℤ.+<+ (NP.m<n⇒0<n∸m x<y))

-- bound N for generators with n ≤ M
modulus : ℕ → ℕ
modulus M = suc (M ℕ.* M)

Bd : ℕ → Vec → Set
Bd M g = ∃ λ n → ∃ λ m → GenData n m g × n ℕ.≤ M

positive : ∀ M g → Bd M g → 0ℤ ℤ.< LZ M (kf (modulus M)) g
positive M g (n , m , (1≤m , m<n , h) , n≤M) =
  subst (0ℤ ℤ.<_) (sym (LZ-diff M (kf (modulus M)) (G.pos n m) (G.neg n m) g (λ p → trans (h p) (diff-split (pv p n) (pv p m)))))
    (positive-diff _ _ (G.gen-positive (modulus M) M n m 1≤m m<n (NP.≤-trans n≤M (NP.n≤1+n M))
      (ℕ.s≤s (NP.*-mono-≤ n≤M (NP.≤-trans (NP.<⇒≤ m<n) n≤M)))))

functional : ℕ → Functional Gen
functional M = record
  { L = LZ M (kf (modulus M))
  ; L-cong = LZ-cong M (kf (modulus M))
  ; L-+ = LZ-+ M (kf (modulus M))
  }

------------------------------------------------------------------------
-- The separator

-- every finite certificate lies below a common bound M
bound : ∀ s → Certified Gen s → ∃ λ M → All (λ cg → Bd M (proj₂ cg)) s
bound [] [] = 0 , []
bound ((c , g) ∷ s) ((n , m , d) ∷ cs) = widen (bound s cs)
  where
  widen : (∃ λ M → All (λ cg → Bd M (proj₂ cg)) s) → ∃ λ M → All (λ cg → Bd M (proj₂ cg)) ((c , g) ∷ s)
  widen (M , r) = n ℕ.+ M , (n , m , d , NP.m≤m+n n M) ∷ All.map (λ { (n′ , m′ , d′ , le) → n′ , m′ , d′ , NP.≤-trans le (NP.m≤n+m M n) }) r

separator : Separator Gen
separator s cs = go (bound s cs)
  where
  go : (∃ λ M → All (λ cg → Bd M (proj₂ cg)) s) → ∃ λ F → All (λ cg → Good Gen F (proj₂ cg)) s
  go (M , r) = functional M , All.map (λ {cg} b → inj₂ (positive M (proj₂ cg) b)) r

-- Antisymmetry of the cone order for the generators λ(n) − λ(m).
≤-antisym-Gen : ∀ {x y} → _≤_ Gen x y → _≤_ Gen y x → x ≈ y
≤-antisym-Gen = ≤-antisym Gen separator
