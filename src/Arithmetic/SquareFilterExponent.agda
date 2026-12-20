{-# OPTIONS --safe --without-K #-}
-- Exponent bookkeeping of the degeneration in the proof of Eto, Theorem 7.8 ("The values of T_C"), in
-- T. Eto, *The Integers We Thought We Knew*, v1, §7.3, pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Setting.  Q = {0, …, n}.  The source tensor has letters (h, ℓ) at the vertices a, a′ and (ℓ, m) at the centre O,
-- with ℓ ∈ {0, …, 4n}.  Eto's leg maps, restricted to the diagonal a, a′, are
--   a  : e(h,ℓ) ↦ Σ_v ω_ℓ ℓ^(n−h+v) ε^(2hv)           e(h,v),
--   a′ : e(h,ℓ) ↦ Σ_v     ℓ^(n−v)   ε^(3n²−h²−2hv)    e(h,v),
--   O  : e(ℓ,m) ↦ Σ_{g,g′} c⁻¹_{gg′} ℓ^g m^{g′} ε^(g²+g′²),
-- and the diagonal b, b′ uses the same maps with (k, m) in place of (h, ℓ).
-- An output entry at (h, v₁), (h, v₂) collects the node power `filter-power n h v₁ v₂ g` = (n−h+v₁) + (n−v₂) + g and
-- the ε-exponent `diagonal-exponent n h v₁ v₂ g` = 2hv₁ + (3n² − h² − 2hv₂) + g².  The proof uses two identities:
--
--   (I)  Filter identity (`filter-power-sum`, `filter-centre⇒`, `filter-centre⇐`).  For h, v₂ ≤ n,
--          filter-power n h v₁ v₂ g = 2n + g − h + v₁ − v₂,
--        so the Vandermonde filter Σ_ℓ ω_ℓ ℓʲ = [j = 2n] (0 ≤ j ≤ 4n) keeps exactly the terms with g = h + v₂ − v₁.
--        The power lies in [0, 4n] when v₁, g ≤ n (`filter-power-bound`).  `Filter.At.survives` and `Filter.At.vanishes`
--        apply the coefficient extraction `Arithmetic.EqualitySelector.extraction` to it.
--   (II) Square identity (`diagonal-exponent-square`).  If h² + 2hv₂ ≤ 3n² (true for h, v₂ ≤ n,
--        `a′-exponent-natural`) and g + v₁ = h + v₂, then
--          diagonal-exponent n h v₁ v₂ g = 3n² + (g − h)²,
--        because g² − h² − 2h(g − h) = (g − h)² (`square-completion`).
--
-- On both diagonals (`square-exponent-identity`) the surviving ε-exponent is E = 6n² + (g − h)² + (g′ − k)².  Hence
-- E ≥ 6n² (`cutoff-bound`), and E = 6n² forces g = h, g′ = k, v₁ = v₂, u₁ = u₂ (`cutoff-attained`), which is where
-- Eto's centre weight c⁻¹_{hk} cancels c_{hk}.  Assembling the full degeneration is not done here.
--
-- Natural subtraction appears only where Eto's exponents are natural numbers; each use carries the hypothesis that
-- makes it exact.  Over a commutative ring, (II) is the ring identity above; the ℕ form is what the polynomial leg
-- maps need.  Related: `Arithmetic.EqualitySelector.degree-gap` treats the quadratic filter of Alpöge's
-- EqualitySelector with a different exponent parametrization.
module Arithmetic.SquareFilterExponent where

open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _≤_; _<_; ∣_-_∣)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

------------------------------------------------------------------------
-- Exponents of one diagonal.

-- Power of the node ℓ in the a, a′ and O factors of an output entry at (h, v₁), (h, v₂).
filter-power : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
filter-power n h v₁ v₂ g = (n ∸ h) + v₁ + (n ∸ v₂) + g

-- Power of ε in the a, a′ and O factors.
diagonal-exponent : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
diagonal-exponent n h v₁ v₂ g = 2 * h * v₁ + (3 * n * n ∸ (h * h + 2 * h * v₂)) + g * g

------------------------------------------------------------------------
-- (I) The filter identity.

filter-power-sum : ∀ n h v₁ v₂ g → h ≤ n → v₂ ≤ n → filter-power n h v₁ v₂ g + (h + v₂) ≡ 2 * n + (g + v₁)
filter-power-sum n h v₁ v₂ g h≤n v₂≤n =
  trans (shuffle (n ∸ h) (n ∸ v₂) h v₁ v₂ g)
    (trans (cong₂ (λ x y → x + y + (g + v₁)) (NP.m∸n+n≡m h≤n) (NP.m∸n+n≡m v₂≤n)) (cong (_+ (g + v₁)) (two n)))
  where
  shuffle : ∀ a b h v₁ v₂ g → a + v₁ + b + g + (h + v₂) ≡ (a + h) + (b + v₂) + (g + v₁)
  shuffle = solve-∀
  two : ∀ n → n + n ≡ 2 * n
  two = solve-∀

-- The filter at degree 2n keeps exactly the terms with g + v₁ = h + v₂.
filter-centre⇒ : ∀ n h v₁ v₂ g → h ≤ n → v₂ ≤ n → filter-power n h v₁ v₂ g ≡ 2 * n → g + v₁ ≡ h + v₂
filter-centre⇒ n h v₁ v₂ g h≤n v₂≤n eq =
  sym (NP.+-cancelˡ-≡ (2 * n) (h + v₂) (g + v₁) (trans (cong (_+ (h + v₂)) (sym eq)) (filter-power-sum n h v₁ v₂ g h≤n v₂≤n)))

filter-centre⇐ : ∀ n h v₁ v₂ g → h ≤ n → v₂ ≤ n → g + v₁ ≡ h + v₂ → filter-power n h v₁ v₂ g ≡ 2 * n
filter-centre⇐ n h v₁ v₂ g h≤n v₂≤n eq =
  NP.+-cancelʳ-≡ (h + v₂) (filter-power n h v₁ v₂ g) (2 * n) (trans (filter-power-sum n h v₁ v₂ g h≤n v₂≤n) (cong (2 * n +_) eq))

-- The node power stays below the number 4n + 1 of nodes.
filter-power-bound : ∀ n h v₁ v₂ g → v₁ ≤ n → g ≤ n → filter-power n h v₁ v₂ g ≤ 4 * n
filter-power-bound n h v₁ v₂ g v₁≤n g≤n =
  NP.≤-trans (NP.+-mono-≤ (NP.+-mono-≤ (NP.+-mono-≤ (NP.m∸n≤m n h) v₁≤n) (NP.m∸n≤m n v₂)) g≤n) (NP.≤-reflexive (four n))
  where
  four : ∀ n → n + n + n + n ≡ 4 * n
  four = solve-∀

------------------------------------------------------------------------
-- (II) The square identity.

-- Eto's a′-exponent 3n² − h² − 2hv is a natural number for h, v ≤ n.
a′-exponent-natural : ∀ n h v → h ≤ n → v ≤ n → h * h + 2 * h * v ≤ 3 * n * n
a′-exponent-natural n h v h≤n v≤n =
  NP.≤-trans (NP.+-mono-≤ (NP.*-mono-≤ h≤n h≤n) (NP.*-mono-≤ (NP.*-monoʳ-≤ 2 h≤n) v≤n)) (NP.≤-reflexive (three n))
  where
  three : ∀ n → n * n + 2 * n * n ≡ 3 * n * n
  three = solve-∀

private
  above : ∀ h d v₁ → 2 * h * v₁ + (h + d) * (h + d) ≡ d * d + h * h + 2 * h * (d + v₁)
  above = solve-∀

  below : ∀ g d v₂ → 2 * (g + d) * (d + v₂) + g * g ≡ d * d + (g + d) * (g + d) + 2 * (g + d) * v₂
  below = solve-∀

-- g² − h² − 2h(g − h) = (g − h)², written without subtraction using g − h = v₂ − v₁.
square-completion : ∀ g h v₁ v₂ → g + v₁ ≡ h + v₂ → 2 * h * v₁ + g * g ≡ ∣ g - h ∣ * ∣ g - h ∣ + h * h + 2 * h * v₂
square-completion g h v₁ v₂ eq with NP.≤-total h g
... | inj₁ h≤g = case-above g h v₁ v₂ (g ∸ h) (sym (NP.m+[n∸m]≡n h≤g)) v₂≡ (NP.m≤n⇒∣n-m∣≡n∸m h≤g)
  where
  v₂≡ : v₂ ≡ g ∸ h + v₁
  v₂≡ = NP.+-cancelˡ-≡ h v₂ (g ∸ h + v₁)
          (trans (sym eq) (trans (cong (_+ v₁) (sym (NP.m+[n∸m]≡n h≤g))) (NP.+-assoc h (g ∸ h) v₁)))
  case-above : ∀ g h v₁ v₂ d → g ≡ h + d → v₂ ≡ d + v₁ → ∣ g - h ∣ ≡ d →
    2 * h * v₁ + g * g ≡ ∣ g - h ∣ * ∣ g - h ∣ + h * h + 2 * h * v₂
  case-above .(h + d) h v₁ .(d + v₁) d refl refl e = trans (above h d v₁) (cong (λ x → x * x + h * h + 2 * h * (d + v₁)) (sym e))
... | inj₂ g≤h = case-below g h v₁ v₂ (h ∸ g) (sym (NP.m+[n∸m]≡n g≤h)) v₁≡ (NP.m≤n⇒∣m-n∣≡n∸m g≤h)
  where
  v₁≡ : v₁ ≡ h ∸ g + v₂
  v₁≡ = NP.+-cancelˡ-≡ g v₁ (h ∸ g + v₂)
          (trans eq (trans (cong (_+ v₂) (sym (NP.m+[n∸m]≡n g≤h))) (NP.+-assoc g (h ∸ g) v₂)))
  case-below : ∀ g h v₁ v₂ d → h ≡ g + d → v₁ ≡ d + v₂ → ∣ g - h ∣ ≡ d →
    2 * h * v₁ + g * g ≡ ∣ g - h ∣ * ∣ g - h ∣ + h * h + 2 * h * v₂
  case-below g .(g + d) .(d + v₂) v₂ d refl refl e = trans (below g d v₂) (cong (λ x → x * x + (g + d) * (g + d) + 2 * (g + d) * v₂) (sym e))

diagonal-exponent-square : ∀ n h v₁ v₂ g → h * h + 2 * h * v₂ ≤ 3 * n * n → g + v₁ ≡ h + v₂ →
  diagonal-exponent n h v₁ v₂ g ≡ 3 * n * n + ∣ g - h ∣ * ∣ g - h ∣
diagonal-exponent-square n h v₁ v₂ g le eq =
  NP.+-cancelʳ-≡ s (diagonal-exponent n h v₁ v₂ g) (3 * n * n + d * d)
    (trans (regroup (2 * h * v₁) (3 * n * n ∸ s) (g * g) s)
      (trans (cong₂ _+_ (NP.m∸n+n≡m le) (square-completion g h v₁ v₂ eq))
        (regroup′ (3 * n * n) (d * d) (h * h) (2 * h * v₂))))
  where
  s = h * h + 2 * h * v₂
  d = ∣ g - h ∣
  regroup : ∀ p x q s → p + x + q + s ≡ (x + s) + (p + q)
  regroup = solve-∀
  regroup′ : ∀ t e a b → t + (e + a + b) ≡ t + e + (a + b)
  regroup′ = solve-∀

------------------------------------------------------------------------
-- Both diagonals.

square-exponent : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
square-exponent n h v₁ v₂ g k u₁ u₂ g′ = diagonal-exponent n h v₁ v₂ g + diagonal-exponent n k u₁ u₂ g′

-- E = 6n² + (g − h)² + (g′ − k)².
square-exponent-identity : ∀ n h v₁ v₂ g k u₁ u₂ g′ →
  h * h + 2 * h * v₂ ≤ 3 * n * n → k * k + 2 * k * u₂ ≤ 3 * n * n → g + v₁ ≡ h + v₂ → g′ + u₁ ≡ k + u₂ →
  square-exponent n h v₁ v₂ g k u₁ u₂ g′ ≡ 6 * n * n + ∣ g - h ∣ * ∣ g - h ∣ + ∣ g′ - k ∣ * ∣ g′ - k ∣
square-exponent-identity n h v₁ v₂ g k u₁ u₂ g′ le le′ eq eq′ =
  trans (cong₂ _+_ (diagonal-exponent-square n h v₁ v₂ g le eq) (diagonal-exponent-square n k u₁ u₂ g′ le′ eq′))
        (six n (∣ g - h ∣ * ∣ g - h ∣) (∣ g′ - k ∣ * ∣ g′ - k ∣))
  where
  six : ∀ n a b → 3 * n * n + a + (3 * n * n + b) ≡ 6 * n * n + a + b
  six = solve-∀

module _ {n h v₁ v₂ g k u₁ u₂ g′ : ℕ}
         (le : h * h + 2 * h * v₂ ≤ 3 * n * n) (le′ : k * k + 2 * k * u₂ ≤ 3 * n * n)
         (eq : g + v₁ ≡ h + v₂) (eq′ : g′ + u₁ ≡ k + u₂) where

  private
    identity = square-exponent-identity n h v₁ v₂ g k u₁ u₂ g′ le le′ eq eq′

  -- Every surviving coefficient sits at ε-degree at least 6n².
  cutoff-bound : 6 * n * n ≤ square-exponent n h v₁ v₂ g k u₁ u₂ g′
  cutoff-bound = NP.≤-trans (NP.≤-trans (NP.m≤m+n _ _) (NP.m≤m+n _ _)) (NP.≤-reflexive (sym identity))

  -- Degree exactly 6n² forces the diagonal terms g = h, g′ = k and v₁ = v₂, u₁ = u₂.
  cutoff-attained : square-exponent n h v₁ v₂ g k u₁ u₂ g′ ≡ 6 * n * n → (g ≡ h × g′ ≡ k) × (v₁ ≡ v₂ × u₁ ≡ u₂)
  cutoff-attained E≡ = (g≡h , g′≡k) , (cancel g≡h eq , cancel g′≡k eq′)
    where
    a = ∣ g - h ∣ * ∣ g - h ∣
    b = ∣ g′ - k ∣ * ∣ g′ - k ∣
    a+b≡0 : a + b ≡ 0
    a+b≡0 = NP.+-cancelˡ-≡ (6 * n * n) (a + b) 0
              (trans (sym (NP.+-assoc (6 * n * n) a b)) (trans (sym identity) (trans E≡ (sym (NP.+-identityʳ _)))))
    root : ∀ x y → ∣ x - y ∣ * ∣ x - y ∣ ≡ 0 → x ≡ y
    root x y sq with NP.m*n≡0⇒m≡0∨n≡0 ∣ x - y ∣ sq
    ... | inj₁ z = NP.∣m-n∣≡0⇒m≡n z
    ... | inj₂ z = NP.∣m-n∣≡0⇒m≡n z
    g≡h : g ≡ h
    g≡h = root g h (NP.m+n≡0⇒m≡0 a a+b≡0)
    g′≡k : g′ ≡ k
    g′≡k = root g′ k (NP.m+n≡0⇒n≡0 a a+b≡0)
    cancel : ∀ {x y p q} → x ≡ y → x + p ≡ y + q → p ≡ q
    cancel {x} refl e = NP.+-cancelˡ-≡ x _ _ e

------------------------------------------------------------------------
-- (I) as a Vandermonde filter.  With 4n+1 nodes having unit differences and the extraction row at index 2n,
-- Σ_j N(2n, j) · u_j^P = [P = 2n] for P = filter-power n h v₁ v₂ g, i.e. 1 if g + v₁ = h + v₂ and 0 otherwise.

open import Algebra.Bundles using (CommutativeRing)
open import Data.List.Base using (List; length; lookup)
open import Data.Fin.Base using (Fin; toℕ)

module Filter {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R using (Carrier; _≈_; 1#; 0#; reflexive) renaming (_*_ to _·_; trans to ≈-trans)
  open import Matrix.Base (CommutativeRing.semiring R) using (sum)
  open import Polynomial.UnitNodeVanishing R using (Sep)
  open import Polynomial.MonomialExpansion R using (kron; kron-refl; kron-neq)
  open import Arithmetic.VandermondeInverse R using (pw; N)
  open import Arithmetic.EqualitySelector R using (extraction)

  module At (as : List Carrier) (sep : Sep as) (n : ℕ) (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 * n)
            (nodes : 4 * n < length as) where

    -- Σ_j N(2n, j) · u_jᴾ for P = filter-power n h v₁ v₂ g.
    filtered-sum : ℕ → ℕ → ℕ → ℕ → Carrier
    filtered-sum h v₁ v₂ g = sum {length as} (λ j → N as sep centre j · pw (lookup as j) (filter-power n h v₁ v₂ g))

    private
      filtered : ∀ {h v₁ v₂ g} → v₁ ≤ n → g ≤ n → filtered-sum h v₁ v₂ g ≈ kron (2 * n) (filter-power n h v₁ v₂ g)
      filtered {h} {v₁} {v₂} {g} v₁≤n g≤n =
        ≈-trans (extraction as sep centre _ (NP.≤-<-trans (filter-power-bound n h v₁ v₂ g v₁≤n g≤n) nodes))
                (reflexive (cong (λ z → kron z (filter-power n h v₁ v₂ g)) centre≡))

    survives : ∀ {h v₁ v₂ g} → h ≤ n → v₁ ≤ n → v₂ ≤ n → g ≤ n → g + v₁ ≡ h + v₂ → filtered-sum h v₁ v₂ g ≈ 1#
    survives {h} {v₁} {v₂} {g} h≤n v₁≤n v₂≤n g≤n eq =
      ≈-trans (filtered {h} {v₁} {v₂} {g} v₁≤n g≤n) (≈-trans (reflexive (cong (kron (2 * n)) (filter-centre⇐ n h v₁ v₂ g h≤n v₂≤n eq))) (kron-refl (2 * n)))

    vanishes : ∀ {h v₁ v₂ g} → h ≤ n → v₁ ≤ n → v₂ ≤ n → g ≤ n → g + v₁ ≢ h + v₂ → filtered-sum h v₁ v₂ g ≈ 0#
    vanishes {h} {v₁} {v₂} {g} h≤n v₁≤n v₂≤n g≤n ne =
      ≈-trans (filtered {h} {v₁} {v₂} {g} v₁≤n g≤n) (kron-neq (2 * n) _ (λ e → ne (filter-centre⇒ n h v₁ v₂ g h≤n v₂≤n (sym e))))
