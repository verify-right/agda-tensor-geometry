{-# OPTIONS --safe --without-K #-}
-- A one-sided alternative to Eto, Lemma A.13, for Theorem A.11(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=47
-- Only upper bounds are needed on the two routes. Search the adjacent
-- wire prices directly. No monotonicity of the differences is needed.
module Arithmetic.DegreePrice where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Algebra.Bundles using (CommutativeMonoid)

-- At edge i the next value is either higher, or lower, up to slack.
-- The two alternatives may overlap. The returned vertex is internal.
turn : ∀ {a b} (up : ℕ → Set a) (down : ℕ → Set b) →
  (∀ i → down i ⊎ up i) → ∀ i j → up i → down (suc (i + j)) →
  Σ ℕ (λ k → (k < suc (i + j)) × up k × down (suc k))
turn up down test i zero start end rewrite N.+-identityʳ i = i , N.≤-refl , start , end
turn up down test i (suc j) start end rewrite N.+-suc i j with test (suc i)
... | inj₁ stop = i , s≤s (N.≤-trans (N.m≤m+n i j) (N.n≤1+n (i + j))) , start , stop
... | inj₂ rise = turn up down test (suc i) j rise end

module Costs {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

  open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup using (medial)

  -- With Q = n+2 modes take W i to be the price of the wire of size
  -- choose Q i, doubled for the two mixed corners. W 0 = W Q = 0.
  -- The movement bounds are exactly the two endpoint comparisons.
  module Choice (p q slack : Carrier) (W : ℕ → Carrier) where
    up down : ℕ → Set _
    up i = (p ∙ W i) ≤ ((q ∙ W (suc i)) ∙ slack)
    down i = (q ∙ W (suc i)) ≤ ((p ∙ W i) ∙ slack)

    choose : (∀ x y → (x ≤ (y ∙ slack)) ⊎ (y ≤ (x ∙ slack))) →
      ∀ n → up 0 → down (suc n) →
      Σ ℕ (λ k → (suc k < suc (suc n)) × up k × down (suc k))
    choose compare n start end with turn up down
      (λ i → compare (q ∙ W (suc i)) (p ∙ W i)) 0 n start end
    ... | k , small , l , r = k , s≤s small , l , r

  -- Both routes pay the same baseline. Exchange p and q for the second
  -- route. For two moving groups p and q are the two row sums.
  route : ∀ p q w adjacent slack cost →
    (q ∙ adjacent) ≤ ((p ∙ w) ∙ slack) →
    cost ≤ ((q ∙ w) ∙ (q ∙ adjacent)) →
    cost ≤ (((p ∙ q) ∙ (w ∙ w)) ∙ slack)
  route p q w adjacent slack cost bound raw =
    chain raw (chain (mono (ref refl) bound)
      (chain (ref (sym (assoc (q ∙ w) (p ∙ w) slack)))
        (mono (ref (trans (comm (q ∙ w) (p ∙ w)) (medial p w q w))) (ref refl))))

  module Exterior (n : ℕ) (L : ℕ → Carrier) (unit : L 1 ≈ ε)
    (p q slack : Carrier) (nonneg : ε ≤ slack)
    (compare : ∀ x y → (x ≤ (y ∙ slack)) ⊎ (y ≤ (x ∙ slack))) where
    open import Data.Nat.Combinatorics using (nCk≡nC[n∸k]; nCn≡1)
    open import Probability.FixedWeight using (choose; choose-1; choose≡C)
    import Relation.Binary.PropositionalEquality as E

    Q = suc (suc n)
    W : ℕ → Carrier
    W i = L (choose Q i)

    private
      one : W 1 ≈ L Q
      one = reflexive (E.cong L (choose-1 Q))

      last : W (suc n) ≈ L Q
      last = trans (reflexive (E.cong L (E.trans (choose≡C Q (suc n))
        (E.trans (E.sym (nCk≡nC[n∸k] {k = 1} {n = Q} (s≤s z≤n))) (E.sym (choose≡C Q 1)))))) one

      top : W Q ≈ ε
      top = trans (reflexive (E.cong L (E.trans (choose≡C Q Q) (nCn≡1 Q)))) unit

      endpoint : ∀ a b u v → u ≈ ε → v ≈ L Q → a ≤ (b ∙ L Q) → (a ∙ u) ≤ ((b ∙ v) ∙ slack)
      endpoint a b u v empty full h = chain (ref (trans (∙-cong refl empty) (identityʳ a)))
        (chain h (chain (ref (sym (identityʳ (b ∙ L Q))))
          (mono (ref (∙-cong refl (sym full))) nonneg)))

    -- The bounds on p and q come from moving the distinguished leg.
    degree : p ≤ (q ∙ L Q) → q ≤ (p ∙ L Q) →
      Σ ℕ (λ k → (suc k < Q) × Choice.up p q slack W k × Choice.down p q slack W (suc k))
    degree h g = Choice.choose p q slack W compare n
      (endpoint p q (W 0) (W 1) unit one h)
      (endpoint q p (W Q) (W (suc n)) top last g)

    -- Apply both upper bounds with a single choice of degree and baseline.
    routes : p ≤ (q ∙ L Q) → q ≤ (p ∙ L Q) →
      Σ ℕ (λ k → (suc k < Q) ×
        (∀ a → a ≤ ((q ∙ W (suc k)) ∙ (q ∙ W (suc (suc k)))) →
          a ≤ (((p ∙ q) ∙ (W (suc k) ∙ W (suc k))) ∙ slack)) ×
        (∀ b → b ≤ ((p ∙ W (suc k)) ∙ (p ∙ W k)) →
          b ≤ (((p ∙ q) ∙ (W (suc k) ∙ W (suc k))) ∙ slack)))
    -- not a with-abstraction: that normalises the goal
    routes h g =
      let k , lt , up , down = degree h g
          w = W (suc k)
      in k , lt ,
         (λ a → route p q w (W (suc (suc k))) slack a down) ,
         (λ b raw → chain (route q p w (W k) slack b up raw)
           (ref (∙-cong (∙-cong (comm q p) refl) refl)))
