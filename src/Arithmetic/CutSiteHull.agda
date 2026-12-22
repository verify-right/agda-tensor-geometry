{-# OPTIONS --safe --without-K #-}
-- Rational positions for the sites of Arithmetic.PathHull, and the
-- segment certificate `Between` from a convex split.
--
-- Eto, The Integers We Thought We Knew, Corollary A.4(c) and Lemma A.8:
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- Sites are Fin n with positions pts : Vec Point n. The pair price is
-- assumed to be a length of the positions, δ {p,q} = ℓ (pts p) (pts q)
-- (`pair-length`). PathHull needs only the reverse triangle bound
--   d p z + d z q ≤ d p q   (`Between p z q`)
-- for the sites z it certifies. It follows, with equality, from
--   ℓ p (mix s p q) = v ℓ p q   and   ℓ (mix s p q) q = u ℓ p q
-- (`LengthLaws`), where mix s p q = u p + v q is a blend of Arithmetic.ConvexSplit.
--
-- `affine-length g p q = |g p − g q|` satisfies LengthLaws for every
-- affine form g. This is the width of Arithmetic.CutGeometryWidth. The
-- Euclidean length satisfies the same laws over the reals but takes
-- irrational values on ℚ², so it is not an instance here; matching δ to
-- it is a separate hypothesis (`pair-length`) and is not proved here.
module Arithmetic.CutSiteHull where

open import Arithmetic.ConvexSplit using (Point; Split; module Blend)
open import Arithmetic.ProjectionBlend using (AffineForm; module Projection)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)

-- A length on points that is linear along segments.
record LengthLaws (ℓ : Point → Point → ℚ) : Set where
  field
    near : ∀ {a b} (s : Split a b) p q →
      ℓ p (Blend.mix s p q) ≡ Split.v s * ℓ p q
    far  : ∀ {a b} (s : Split a b) p q →
      ℓ (Blend.mix s p q) q ≡ Split.u s * ℓ p q

-- Linearity along a segment gives the segment equality, hence Between.
segment-sum : ∀ {ℓ} → LengthLaws ℓ → ∀ {a b} (s : Split a b) p q →
  ℓ p (Blend.mix s p q) + ℓ (Blend.mix s p q) q ≡ ℓ p q
segment-sum {ℓ} L s p q =
  trans (cong₂+ (near s p q) (far s p q))
    (trans (comm (Split.v s) (Split.u s) (ℓ p q))
      (trans (cong (_* ℓ p q) (Split.unit s)) (Q.*-identityˡ (ℓ p q))))
  where
  open LengthLaws L
  cong₂+ : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x + y ≡ x′ + y′
  cong₂+ refl refl = refl
  comm : ∀ v u l → v * l + u * l ≡ (u + v) * l
  comm = solve-∀

private
  left-diff : ∀ u v a b → (u + v) * a - (u * a + v * b) ≡ v * (a - b)
  left-diff = solve-∀

  right-diff : ∀ u v a b → (u * a + v * b) - (u + v) * b ≡ u * (a - b)
  right-diff = solve-∀

-- |g p − g q| for an affine form g.
affine-length : AffineForm → Point → Point → ℚ
affine-length g p q = ∣ AffineForm.eval g p - AffineForm.eval g q ∣

affine-laws : ∀ g → LengthLaws (affine-length g)
affine-laws g = record { near = near ; far = far }
  where
  eg = AffineForm.eval g
  near : ∀ {a b} (s : Split a b) p q →
    affine-length g p (Blend.mix s p q) ≡ Split.v s * affine-length g p q
  near s p q =
    trans (cong (λ t → ∣ eg p - t ∣) (Projection.commute s g p q))
      (trans (cong ∣_∣ (trans (cong (λ t → t - (u * eg p + v * eg q)) (sym unity))
                (left-diff u v (eg p) (eg q))))
        (trans (Q.∣p*q∣≡∣p∣*∣q∣ v _) (cong (_* _) (Q.0≤p⇒∣p∣≡p right⁺))))
    where
    open Split s
    unity : (u + v) * eg p ≡ eg p
    unity = trans (cong (_* eg p) unit) (Q.*-identityˡ _)
  far : ∀ {a b} (s : Split a b) p q →
    affine-length g (Blend.mix s p q) q ≡ Split.u s * affine-length g p q
  far s p q =
    trans (cong (λ t → ∣ t - eg q ∣) (Projection.commute s g p q))
      (trans (cong ∣_∣ (trans (cong (λ t → (u * eg p + v * eg q) - t) (sym unity))
                (right-diff u v (eg p) (eg q))))
        (trans (Q.∣p*q∣≡∣p∣*∣q∣ u _) (cong (_* _) (Q.0≤p⇒∣p∣≡p left⁺))))
    where
    open Split s
    unity : (u + v) * eg q ≡ eg q
    unity = trans (cong (_* eg q) unit) (Q.*-identityˡ _)
