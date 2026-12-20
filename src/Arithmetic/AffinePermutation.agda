{-# OPTIONS --safe --without-K #-}
-- The affine map x ↦ P x + u of an arbitrary permutation, orbit by orbit.
--
-- Let σ : I → I be any map and u : I → ℤ. The affine map of Cornut's finite apartment model is
--     (α x) i = x (σ i) + u i,
-- i.e. α x = P x + u with P the permutation matrix of σ and u = v − w. Write σᵏ for `it k` and
--     W k i = u i + u (σ i) + … + u (σᵏ⁻¹ i)
-- for the sum of u along the first k steps of the walk from i. A return time of i is an r with σʳ i = i; the
-- least positive one is the length of the cycle through i, and W r i is then the cycle sum. Results:
--   * `iter-formula`  αᵏ x i = x (σᵏ i) + W k i, and W k = αᵏ 0 (by definition): the walk sums are the orbit of 0.
--   * `lap`, `drift`  if σʳ i = i then W (q r) i = q · W r i and α^{qr} x i = x i + q · W r i.
--   * `obstruction`   a fixed point forces W r i = 0 for every return time r of every i.
--   * `solve`         conversely, if all these cycle sums vanish, then for any t : I → ℕ for which σ^{t i} i is
--                     constant along orbits (a choice of one base point per cycle), x i = W (t i) i is a fixed
--                     point: sum u forward from i to the base point of its cycle. The key step is `path`: when all
--                     cycle sums vanish, W s i depends only on the endpoint σˢ i.
--   * `translate`, `shift`  two fixed points differ by a σ-invariant vector, and adding a σ-invariant vector to a
--                     fixed point gives a fixed point; the solution set is a translate of the cycle-constant vectors.
--   * `bounded⇔`      if σʳ i = i with r > 0, the coordinate sequence k ↦ αᵏ x i is bounded iff W r i = 0.
--   * `average`, `rotate`  for two return times r, s of i, s · W r i = r · W s i, and W r (σ i) = W r i. So the cycle
--                     average W r i / r does not depend on the return time or on the point of the cycle. With N a
--                     common return time of all points, α^N is translation by the vector W N (`power-translation`),
--                     whose i-th coordinate is N times the average of u over the cycle of i.
-- The last point is the integral form of "Newton slopes are cycle averages": a cycle of length d with u-sum C
-- contributes the slope C/d with multiplicity d. In Dieudonné–Manin terms the cycle is an isocrystal whose basis is
-- permuted by F up to the factors p^{u j}, so that F^d is p^C on each basis vector; when u is concentrated at one point
-- and gcd(C, d) = 1 this is Manin's simple object of slope C/d (F eⱼ = eⱼ₊₁, F e_d = p^C e₁). The identification
-- with the Newton polygon of an isocrystal (or of the characteristic polynomial) is not formalized here.
-- Nothing uses finiteness of I: the finite case, where return times and base points exist, is
-- `Arithmetic.CycleDecomposition`. `Arithmetic.AffineCycle` and `Arithmetic.AffineOrbit` are the case of a single
-- cycle written on ℕ-positions.
-- References: C. Cornut, "Mazur's Inequality and Laffaille's Theorem", the finite apartment model (affine maps
-- x ↦ Px + v − w with P a permutation matrix); Yu. I. Manin, "The theory of commutative formal groups over fields
-- of finite characteristic", Russian Math. Surveys 18 (1963) (simple isocrystals of slope r/s); M. Demazure,
-- Lectures on p-divisible groups, LNM 302 (1972), Ch. IV (the Dieudonné–Manin classification).
module Arithmetic.AffinePermutation where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; -_; 0ℤ; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

private
  cancelˡ : ∀ a b c → a + b ≡ a + c → b ≡ c
  cancelˡ a b c e = PE.trans (PE.sym (r a b)) (PE.trans (PE.cong (λ t → - a + t) e) (r a c))
    where r : ∀ a x → - a + (a + x) ≡ x
          r = solve-∀

  -- A finite sum of naturals bounds each of its terms.
  Sℕ : ℕ → (ℕ → ℕ) → ℕ
  Sℕ zero f = 0
  Sℕ (suc n) f = Sℕ n f +ₙ f n

  term≤ : ∀ n f s → s < n → f s ≤ Sℕ n f
  term≤ (suc n) f s lt with NP.m<1+n⇒m<n∨m≡n lt
  ... | inj₁ lt′ = NP.≤-trans (term≤ n f s lt′) (NP.m≤m+n (Sℕ n f) (f n))
  ... | inj₂ PE.refl = NP.m≤n+m (f s) (Sℕ n f)

  -- (b + 1) · n ≤ b forces n = 0.
  small : ∀ b n → suc b *ₙ n ≤ b → n ≡ 0
  small b zero _ = PE.refl
  small b (suc n) le = ⊥-elim (NP.1+n≰n (NP.≤-trans (NP.m≤m*n (suc b) (suc n)) le))

------------------------------------------------------------------------
-- Iterates of σ.

module Walk {ℓ} {I : Set ℓ} (σ : I → I) where

  -- σᵏ, taking the first step first.
  it : ℕ → I → I
  it zero i = i
  it (suc k) i = it k (σ i)

  it-+ : ∀ a b i → it (a +ₙ b) i ≡ it b (it a i)
  it-+ zero b i = PE.refl
  it-+ (suc a) b i = it-+ a b (σ i)

  it-comm : ∀ k i → it k (σ i) ≡ σ (it k i)
  it-comm zero i = PE.refl
  it-comm (suc k) i = it-comm k (σ i)

  -- A return time can be repeated.
  it-lap : ∀ {r i} → it r i ≡ i → ∀ q → it (q *ₙ r) i ≡ i
  it-lap e zero = PE.refl
  it-lap {r} {i} e (suc q) = PE.trans (it-+ r (q *ₙ r) i) (PE.trans (PE.cong (it (q *ₙ r)) e) (it-lap e q))

  -- A σ-invariant function is constant along orbits.
  invariant-it : ∀ {b} {B : Set b} (c : I → B) → (∀ i → c (σ i) ≡ c i) → ∀ k i → c (it k i) ≡ c i
  invariant-it c inv zero i = PE.refl
  invariant-it c inv (suc k) i = PE.trans (invariant-it c inv k (σ i)) (inv i)

------------------------------------------------------------------------
-- The affine map.

module Affine {ℓ} {I : Set ℓ} (σ : I → I) (u : I → ℤ) where

  open Walk σ public

  α : (I → ℤ) → (I → ℤ)
  α x i = x (σ i) + u i

  iter : ℕ → (I → ℤ) → (I → ℤ)
  iter zero x = x
  iter (suc k) x = α (iter k x)

  -- The walk sum is the orbit of the zero vector.
  W : ℕ → I → ℤ
  W k = iter k (λ _ → 0ℤ)

  Fixed : (I → ℤ) → Set ℓ
  Fixed x = ∀ i → x i ≡ x (σ i) + u i

  -- Every cycle sum vanishes.
  Balanced : Set ℓ
  Balanced = ∀ r i → it r i ≡ i → W r i ≡ 0ℤ

  Bounded : (I → ℤ) → I → Set
  Bounded x i = ∃ λ B → ∀ k → ∣ iter k x i ∣ ≤ B

  iter-formula : ∀ k x i → iter k x i ≡ x (it k i) + W k i
  iter-formula zero x i = PE.sym (ZP.+-identityʳ (x i))
  iter-formula (suc k) x i =
    PE.trans (PE.cong (_+ u i) (iter-formula k x (σ i))) (ZP.+-assoc (x (it k (σ i))) (W k (σ i)) (u i))

  iter-compose : ∀ a b x → iter (a +ₙ b) x ≡ iter a (iter b x)
  iter-compose zero b x = PE.refl
  iter-compose (suc a) b x = PE.cong α (iter-compose a b x)

  W-+ : ∀ a b i → W (a +ₙ b) i ≡ W b (it a i) + W a i
  W-+ a b i = PE.trans (PE.cong (λ f → f i) (iter-compose a b (λ _ → 0ℤ))) (iter-formula a (W b) i)

  -- On a return time the walk sum is additive in the number of laps.
  lap : ∀ r i → it r i ≡ i → ∀ q → W (q *ₙ r) i ≡ + q * W r i
  lap r i e zero = PE.sym (ZP.*-zeroˡ (W r i))
  lap r i e (suc q) =
    PE.trans (W-+ r (q *ₙ r) i)
      (PE.trans (PE.cong (_+ W r i) (PE.trans (PE.cong (W (q *ₙ r)) e) (lap r i e q)))
        (PE.trans (ZP.+-comm (+ q * W r i) (W r i)) (PE.sym (ZP.suc-* (+ q) (W r i)))))

  drift : ∀ r i → it r i ≡ i → ∀ q x → iter (q *ₙ r) x i ≡ x i + + q * W r i
  drift r i e q x = PE.trans (iter-formula (q *ₙ r) x i) (PE.cong₂ _+_ (PE.cong x (it-lap e q)) (lap r i e q))

  -- On a common return time N, α^N is translation by W N.
  power-translation : ∀ N i → it N i ≡ i → ∀ x → iter N x i ≡ x i + W N i
  power-translation N i e x = PE.trans (iter-formula N x i) (PE.cong (_+ W N i) (PE.cong x e))

  ----------------------------------------------------------------------
  -- Fixed points.

  iter-fixed : ∀ {x} → Fixed x → ∀ k i → iter k x i ≡ x i
  iter-fixed fx zero i = PE.refl
  iter-fixed fx (suc k) i = PE.trans (PE.cong (_+ u i) (iter-fixed fx k (σ i))) (PE.sym (fx i))

  obstruction : ∀ {x} → Fixed x → Balanced
  obstruction {x} fx r i e = cancelˡ (x i) (W r i) 0ℤ
    (PE.trans (PE.cong (_+ W r i) (PE.sym (PE.cong x e)))
      (PE.trans (PE.sym (iter-formula r x i)) (PE.trans (iter-fixed fx r i) (PE.sym (ZP.+-identityʳ (x i))))))

  translate : ∀ {x y} → Fixed x → Fixed y → ∀ i → x i - y i ≡ x (σ i) - y (σ i)
  translate {x} {y} fx fy i = PE.trans (PE.cong₂ _-_ (fx i) (fy i)) (r (x (σ i)) (y (σ i)) (u i))
    where r : ∀ a b c → (a + c) - (b + c) ≡ a - b
          r = solve-∀

  shift : ∀ {x c : I → ℤ} → Fixed x → (∀ i → c (σ i) ≡ c i) → Fixed (λ i → x i + c i)
  shift {x} {c} fx inv i = PE.trans (PE.cong₂ _+_ (fx i) (PE.sym (inv i))) (r (x (σ i)) (c (σ i)) (u i))
    where r : ∀ a b c → (a + c) + b ≡ (a + b) + c
          r = solve-∀

  -- Given one fixed point x, the fixed points are exactly x + c with c σ-invariant.
  solutions : ∀ {x} → Fixed x → ∀ y → Fixed y ⇔ (∀ i → y (σ i) - x (σ i) ≡ y i - x i)
  solutions {x} fx y = mk⇔ (λ fy i → PE.sym (translate fy fx i)) back
    where
    r₁ : ∀ a b → b ≡ a + (b - a)
    r₁ = solve-∀
    r₂ : ∀ a b c → (a + c) + (b - a) ≡ b + c
    r₂ = solve-∀
    back : (∀ i → y (σ i) - x (σ i) ≡ y i - x i) → Fixed y
    back inv i = PE.trans (r₁ (x i) (y i))
      (PE.trans (PE.cong₂ _+_ (fx i) (PE.sym (inv i))) (r₂ (x (σ i)) (y (σ i)) (u i)))

  ----------------------------------------------------------------------
  -- Cycle averages.

  -- Two return times give the same average: s · W r i = r · W s i.
  average : ∀ r s i → it r i ≡ i → it s i ≡ i → + s * W r i ≡ + r * W s i
  average r s i er es =
    PE.trans (PE.sym (lap r i er s)) (PE.trans (PE.cong (λ k → W k i) (NP.*-comm s r)) (lap s i es r))

  -- The cycle sum does not depend on where the walk starts.
  rotate : ∀ r i → it r i ≡ i → W r (σ i) ≡ W r i
  rotate r i e = cancelˡ (u i) (W r (σ i)) (W r i)
    (PE.trans (ZP.+-comm (u i) (W r (σ i)))
      (PE.trans (PE.cong (λ k → W k i) (NP.+-comm 1 r))
        (PE.trans (W-+ r 1 i)
          (PE.trans (PE.cong (λ j → (0ℤ + u j) + W r i) e)
            (PE.cong (_+ W r i) (ZP.+-identityˡ (u i)))))))

  -- A cycle sum vanishes for one positive return time iff it vanishes for all.
  lap-zero : ∀ r s i → it r i ≡ i → it (suc s) i ≡ i → W (suc s) i ≡ 0ℤ → W r i ≡ 0ℤ
  lap-zero r s i er es z with ZP.i*j≡0⇒i≡0∨j≡0 (+ suc s) {W r i}
    (PE.trans (average r (suc s) i er es) (PE.trans (PE.cong (λ v → + r * v) z) (ZP.*-zeroʳ (+ r))))
  ... | inj₁ ()
  ... | inj₂ w = w

  ----------------------------------------------------------------------
  -- Existence of fixed points.

  -- With all cycle sums zero, the walk sum depends only on the endpoint.
  path≤ : Balanced → ∀ s c i → it (s +ₙ c) i ≡ it s i → W (s +ₙ c) i ≡ W s i
  path≤ bal s c i e = PE.trans (W-+ s c i)
    (PE.trans (PE.cong (_+ W s i) (bal c (it s i) (PE.trans (PE.sym (it-+ s c i)) e))) (ZP.+-identityˡ (W s i)))

  path : Balanced → ∀ s t i → it s i ≡ it t i → W s i ≡ W t i
  path bal s t i e with NP.≤-total s t
  ... | inj₁ le with NP.m≤n⇒∃[o]m+o≡n le
  ...   | c , eq = PE.subst (λ t → it s i ≡ it t i → W s i ≡ W t i) eq
                     (λ e′ → PE.sym (path≤ bal s c i (PE.sym e′))) e
  path bal s t i e | inj₂ le with NP.m≤n⇒∃[o]m+o≡n le
  ...   | c , eq = PE.subst (λ s → it s i ≡ it t i → W s i ≡ W t i) eq
                     (λ e′ → path≤ bal t c i e′) e

  -- A base point per cycle, given as hitting times t with σ^{t i} i constant along orbits, turns forward partial
  -- sums into a fixed point.
  solve : Balanced → (t : I → ℕ) → (∀ i → it (t (σ i)) (σ i) ≡ it (t i) i) → Fixed (λ i → W (t i) i)
  solve bal t inv i = path bal (t i) (suc (t (σ i))) i (PE.sym (inv i))

  ----------------------------------------------------------------------
  -- Boundedness of orbits, one coordinate at a time.

  iter-mod : ∀ R i → it R i ≡ i → W R i ≡ 0ℤ → ∀ q s x → iter (q *ₙ R +ₙ s) x i ≡ iter s x i
  iter-mod R i e z q s x =
    PE.trans (PE.cong (λ f → f i) (iter-compose (q *ₙ R) s x))
      (PE.trans (drift R i e q (iter s x))
        (PE.trans (PE.cong (λ w → iter s x i + + q * w) z)
          (PE.trans (PE.cong (λ v → iter s x i + v) (ZP.*-zeroʳ (+ q))) (ZP.+-identityʳ (iter s x i)))))

  bounded-if : ∀ r i → it (suc r) i ≡ i → W (suc r) i ≡ 0ℤ → ∀ x → Bounded x i
  bounded-if r i e z x = Sℕ (suc r) (λ s → ∣ iter s x i ∣) , bound
    where
    bound : ∀ k → ∣ iter k x i ∣ ≤ Sℕ (suc r) (λ s → ∣ iter s x i ∣)
    bound k = PE.subst (λ v → ∣ v ∣ ≤ Sℕ (suc r) (λ s → ∣ iter s x i ∣)) (PE.sym eq)
                (term≤ (suc r) (λ s → ∣ iter s x i ∣) (k % suc r) (m%n<n k (suc r)))
      where
      split : k ≡ (k / suc r) *ₙ suc r +ₙ k % suc r
      split = PE.trans (m≡m%n+[m/n]*n k (suc r)) (NP.+-comm (k % suc r) _)
      eq : iter k x i ≡ iter (k % suc r) x i
      eq = PE.trans (PE.cong (λ k′ → iter k′ x i) split) (iter-mod (suc r) i e z (k / suc r) (k % suc r) x)

  bounded-only-if : ∀ r i → it (suc r) i ≡ i → ∀ x → Bounded x i → W (suc r) i ≡ 0ℤ
  bounded-only-if r i e x (B , bd) = ZP.∣i∣≡0⇒i≡0 (small (B +ₙ ∣ x i ∣) ∣ w ∣ le)
    where
    w : ℤ
    w = W (suc r) i
    K : ℕ
    K = suc (B +ₙ ∣ x i ∣)
    y : ℤ
    y = iter (K *ₙ suc r) x i
    diff : + K * w ≡ y - x i
    diff = PE.trans (r′ (x i) (+ K * w)) (PE.cong (_- x i) (PE.sym (drift (suc r) i e K x)))
      where r′ : ∀ a b → b ≡ (a + b) - a
            r′ = solve-∀
    le : K *ₙ ∣ w ∣ ≤ B +ₙ ∣ x i ∣
    le = PE.subst (_≤ B +ₙ ∣ x i ∣) (ZP.abs-* (+ K) w)
           (PE.subst (λ v → ∣ v ∣ ≤ B +ₙ ∣ x i ∣) (PE.sym diff)
             (NP.≤-trans (ZP.∣i-j∣≤∣i∣+∣j∣ y (x i)) (NP.+-monoˡ-≤ ∣ x i ∣ (bd (K *ₙ suc r)))))

  -- An orbit coordinate on a cycle is bounded exactly when the cycle sum vanishes.
  bounded⇔ : ∀ r i → it (suc r) i ≡ i → ∀ x → Bounded x i ⇔ (W (suc r) i ≡ 0ℤ)
  bounded⇔ r i e x = mk⇔ (bounded-only-if r i e x) (λ z → bounded-if r i e z x)
