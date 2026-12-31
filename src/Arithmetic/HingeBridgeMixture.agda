{-# OPTIONS --safe --without-K #-}
-- Mixtures of integer profiles.
--
-- Profiles lam p : ℕ → ℤ with weights c p, p < m, are compared with one
-- profile g, all of length r. Put C = Σ_{p<m} c p,
--     M F = Σ_{p<m} c p·Σ_{i<r} F (lam p i),     S F = C·Σ_{i<r} F (g i).
-- The check is S (· − h)₊ ≤ M (· − h)₊ for h among the entries of g and of
-- the lam p. It gives
--   `mixture-hinge`       the same inequality for every integer h;
--   `mixture-transfer`    S Φ ≤ M Φ for Φ = `HingeFunctional.Phi`;
--   `karamata-weak-ℤ`     S F ≤ M F for integer values F of a convex
--                         nondecreasing f : ℚ → ℚ;
--   `karamata-ℤ`          the same for convex f, if S id ≡ M id.
-- The weights have any sign, no profile need be monotone, and no single
-- lam p need dominate g. Proof: cast to ℚ and apply
-- `Arithmetic.ConvexOrderFinite` (agda-convex-geometry).
module Arithmetic.HingeBridgeMixture where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_; _≤_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as Q
open import Data.List.Base using (List; []; _∷_; _++_; map; applyUpTo)
open import Data.List.Properties using (map-++; map-∘; map-id)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_,_; proj₂)
open import Function.Base using (id; _∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Finite.SumZ using (sumZ; sumZ-head; sumZ-add; sumZ-scale; sumZ-cong)
open import Arithmetic.RationalInclusion using (ι; ι-+; ι-*)
open import Arithmetic.HingeBridgeCast using (ι-reflect; ι-mono; ι-sub)
open import Arithmetic.HingeBridgeComparison using (casts; sumBy-cast; pos-cast)
open import Arithmetic.HingeComparison using (pos)
open import Arithmetic.HingeFunctional using (Phi)
import Arithmetic.HingeRepresentationRational as R
open import Arithmetic.DiscreteConvexInterpolationRational using (Convex; Increasing)
open import Arithmetic.KaramataMajorization using (sumBy; hingeSum)
open import Arithmetic.ConvexOrderMixture using (Mixture; mix; total; flatten; points; one)
open import Arithmetic.ConvexOrderFinite
  using (MixtureCheck; mixture-hinges; karamata-mixture-finite; karamata-mixture-weak-finite)

private
  mixture : (ℕ → ℤ) → (ℕ → ℕ → ℤ) → ℕ → ℕ → Mixture
  mixture c lam r = applyUpTo (λ p → ι (c p) , casts (lam p) r)

  total-cast : ∀ c lam r m → total (mixture c lam r m) ≡ ι (sumZ m c)
  total-cast c lam r zero = refl
  total-cast c lam r (suc m) = trans (cong (ι (c 0) ℚ.+_) (total-cast (c ∘ suc) (lam ∘ suc) r m))
    (trans (sym (ι-+ (c 0) _)) (cong ι (sym (sumZ-head m c))))

  mix-cast : ∀ f F → (∀ z → f (ι z) ≡ ι (F z)) → ∀ c lam r m →
    mix f (mixture c lam r m) ≡ ι (sumZ m (λ p → c p * sumZ r (λ i → F (lam p i))))
  mix-cast f F v c lam r zero = refl
  mix-cast f F v c lam r (suc m) =
    trans (cong₂ ℚ._+_
             (trans (cong (ι (c 0) ℚ.*_) (sumBy-cast f (lam 0) (F ∘ lam 0) (v ∘ lam 0) r)) (sym (ι-* (c 0) _)))
             (mix-cast f F v (c ∘ suc) (lam ∘ suc) r m))
      (trans (sym (ι-+ (c 0 * sumZ r (F ∘ lam 0)) _))
        (cong ι (sym (sumZ-head m (λ p → c p * sumZ r (F ∘ lam p))))))

  points-mixture : ∀ {P : ℚ → Set} c lam r m → (∀ p i → p ℕ.< m → i ℕ.< r → P (ι (lam p i))) →
    All P (points (flatten (mixture c lam r m)))
  points-mixture c lam r zero _ = []
  points-mixture {P} c lam r (suc m) h =
    subst (All P) (sym (trans (map-++ proj₂ (map (ι (c 0) ,_) (casts (lam 0) r)) rest)
                      (cong (_++ map proj₂ rest) (trans (sym (map-∘ (casts (lam 0) r))) (map-id _)))))
      (AllP.++⁺ (AllP.applyUpTo⁺₁ (ι ∘ lam 0) r (λ i<r → h 0 _ (ℕ.s≤s ℕ.z≤n) i<r))
        (points-mixture (c ∘ suc) (lam ∘ suc) r m (λ p i p<m → h (suc p) i (ℕ.s≤s p<m))))
    where rest = flatten (mixture (c ∘ suc) (lam ∘ suc) r m)

  hinge-value : ∀ h z → R.pos (ι z ℚ.- ι h) ≡ ι (pos (z - h))
  hinge-value h z = sym (trans (pos-cast (z - h)) (cong R.pos (ι-sub z h)))

module _ (m r : ℕ) (c : ℕ → ℤ) (lam : ℕ → ℕ → ℤ) (g : ℕ → ℤ) where

  C : ℤ
  C = sumZ m c

  M S : (ℤ → ℤ) → ℤ
  M F = sumZ m (λ p → c p * sumZ r (λ i → F (lam p i)))
  S F = C * sumZ r (λ i → F (g i))

  HingeAt : ℤ → Set
  HingeAt h = S (λ z → pos (z - h)) ≤ M (λ z → pos (z - h))

  -- Constants have equal sums: all profiles have length r.
  const-eq : ∀ k → S (λ _ → k) ≡ M (λ _ → k)
  const-eq k = trans (ZP.*-comm C _) (trans (sym (sumZ-scale m (sumZ r (λ _ → k)) c))
    (sumZ-cong m (λ p _ → ZP.*-comm _ (c p))))

  private
    A : Mixture
    A = mixture c lam r m

    xs : List ℚ
    xs = casts g r

    S-cast : ∀ f F → (∀ z → f (ι z) ≡ ι (F z)) → total A ℚ.* sumBy f xs ≡ ι (S F)
    S-cast f F v = trans (cong₂ ℚ._*_ (total-cast c lam r m) (sumBy-cast f g (F ∘ g) (v ∘ g) r))
      (sym (ι-* C _))

    M-cast : ∀ f F → (∀ z → f (ι z) ≡ ι (F z)) → mix f A ≡ ι (M F)
    M-cast f F v = mix-cast f F v c lam r m

    down : ∀ f F → (∀ z → f (ι z) ≡ ι (F z)) → total A ℚ.* sumBy f xs ℚ.≤ mix f A → S F ≤ M F
    down f F v h = ι-reflect (subst₂ ℚ._≤_ (S-cast f F v) (M-cast f F v) h)

    mass : mix one A ≡ total A ℚ.* sumBy one xs
    mass = trans (M-cast one (λ _ → + 1) (λ _ → refl))
      (trans (cong ι (sym (const-eq (+ 1)))) (sym (S-cast one (λ _ → + 1) (λ _ → refl))))

  module _ (check-g : ∀ j → j ℕ.< r → HingeAt (g j))
           (check-lam : ∀ p j → p ℕ.< m → j ℕ.< r → HingeAt (lam p j)) where

    private
      At : ℚ → Set
      At t = total A ℚ.* hingeSum t xs ℚ.≤ mix (λ x → R.pos (x ℚ.- t)) A

      up : ∀ h → HingeAt h → At (ι h)
      up h le = subst₂ ℚ._≤_ (sym (S-cast _ _ (hinge-value h))) (sym (M-cast _ _ (hinge-value h))) (ι-mono le)

      check : MixtureCheck A xs
      check = AllP.++⁺ (AllP.applyUpTo⁺₁ (ι ∘ g) r (λ {j} j<r → up (g j) (check-g j j<r)))
        (points-mixture c lam r m (λ p j p<m j<r → up (lam p j) (check-lam p j p<m j<r)))

    mixture-hinge : ∀ h → HingeAt h
    mixture-hinge h = down _ _ (hinge-value h) (mixture-hinges A xs mass check (ι h))

    karamata-weak-ℤ : ∀ f F → Convex f → Increasing f → (∀ z → f (ι z) ≡ ι (F z)) → S F ≤ M F
    karamata-weak-ℤ f F cv inc v = down f F v (karamata-mixture-weak-finite f cv inc A xs mass check)

    karamata-ℤ : ∀ f F → Convex f → (∀ z → f (ι z) ≡ ι (F z)) → S id ≡ M id → S F ≤ M F
    karamata-ℤ f F cv v moment = down f F v (karamata-mixture-finite f cv A xs mass
      (trans (M-cast id id (λ _ → refl)) (trans (cong ι (sym moment)) (sym (S-cast id id (λ _ → refl))))) check)

    private
      S-add : ∀ F G w → S (λ z → F z + w * G z) ≡ S F + w * S G
      S-add F G w = trans (cong (C *_) (trans (sumZ-add r (λ i → F (g i)) (λ i → w * G (g i)))
          (cong (λ t → sumZ r (λ i → F (g i)) + t) (sumZ-scale r w (λ i → G (g i))))))
        (ring C (sumZ r (λ i → F (g i))) w (sumZ r (λ i → G (g i))))
        where
        ring : ∀ C a w b → C * (a + w * b) ≡ C * a + w * (C * b)
        ring = solve-∀

      M-add : ∀ F G w → M (λ z → F z + w * G z) ≡ M F + w * M G
      M-add F G w = trans (sumZ-cong m (λ p _ → trans
            (cong (c p *_) (trans (sumZ-add r (λ i → F (lam p i)) (λ i → w * G (lam p i)))
              (cong (λ t → sumZ r (λ i → F (lam p i)) + t) (sumZ-scale r w (λ i → G (lam p i))))))
            (ring (c p) (sumZ r (λ i → F (lam p i))) w (sumZ r (λ i → G (lam p i))))))
        (trans (sumZ-add m (λ p → c p * sumZ r (λ i → F (lam p i))) (λ p → w * (c p * sumZ r (λ i → G (lam p i)))))
          (cong (λ t → M F + t) (sumZ-scale m w (λ p → c p * sumZ r (λ i → G (lam p i))))))
        where
        ring : ∀ C a w b → C * (a + w * b) ≡ C * a + w * (C * b)
        ring = solve-∀

    mixture-transfer : ∀ k ws → S (Phi k ws) ≤ M (Phi k ws)
    mixture-transfer k [] = ZP.≤-reflexive (const-eq k)
    mixture-transfer k ((w , h) ∷ ws) =
      subst₂ _≤_ (sym (S-add (Phi k ws) (λ z → pos (z - h)) (+ w)))
        (sym (M-add (Phi k ws) (λ z → pos (z - h)) (+ w)))
        (ZP.+-mono-≤ (mixture-transfer k ws) (ZP.*-monoˡ-≤-nonNeg (+ w) (mixture-hinge h)))
