{-# OPTIONS --safe --without-K #-}
-- A point on the segment between two integers projects between their
-- minimum and maximum, when the segment is given by a denominator-cleared
-- convex combination with nonnegative integer weights a, b and positive
-- denominator d ≡ a + b:
--
--   + d * z ≡ + a * x + + b * y   ⟹   (x ⊓ y) ≤ z  and  z ≤ (x ⊔ y).
--
-- `bound-lo`/`bound-hi` prove this scalar bound. `dot-between` specializes
-- it to one coordinate of a projected convex combination of two integer
-- vectors, where the dot product is the ℤ-linear form `foldr _+_ 0ℤ` of
-- `c i * point i`. `Arithmetic.ProjectionCut.Interval.width-add` is a
-- different statement, the overlapping-interval width identity, and is
-- not reused or reproved here.
module Arithmetic.SegmentExtrema where

open import Data.Fin.Base using (Fin)
open import Data.Integer.Base
  using (ℤ; +_; _+_; _*_; _≤_; _⊔_; _⊓_; 0ℤ; +<+; positive; Positive)
open import Data.Integer.Properties
  using ( ≤-total; i≤j⇒i⊓j≡i; i≥j⇒i⊓j≡j; i≤j⇒i⊔j≡j; i≥j⇒i⊔j≡i
        ; +-monoˡ-≤; +-monoʳ-≤; *-monoˡ-≤-nonNeg; *-cancelˡ-≤-pos
        ; *-distribʳ-+; pos-+ )
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ℕ_)
open import Data.Nat.Properties using (n≢0⇒n>0)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Data.Fin.Base using () renaming (zero to fzero; suc to fsuc)
open import Data.Vec.Functional using (Vector; foldr; head; tail)
open import Relation.Binary.PropositionalEquality as PE
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

-- The denominator is a positive integer whenever it is a nonzero natural.
d-positive : ∀ {d : ℕ} → d ≢ 0 → Positive (+ d)
d-positive d≢0 = positive (+<+ (n≢0⇒n>0 d≢0))

module _ {a b d : ℕ} (d≡a+b : d ≡ a +ℕ b) (d≢0 : d ≢ 0) where

  instance
    d-pos : Positive (+ d)
    d-pos = d-positive d≢0

  -- + a * w + + b * w ≡ + d * w, the weight identity behind both bounds.
  weight-sum : ∀ w → (+ a) * w + (+ b) * w ≡ (+ d) * w
  weight-sum w =
    trans (sym (*-distribʳ-+ w (+ a) (+ b)))
          (cong (_* w) (trans (sym (pos-+ a b)) (cong +_ (sym d≡a+b))))

  -- The lower bound: the combination projects no lower than min(x, y).
  bound-lo : ∀ {x y z} → (+ d) * z ≡ (+ a) * x + (+ b) * y → (x ⊓ y) ≤ z
  bound-lo {x} {y} {z} dz≡axby with ≤-total x y
  ... | inj₁ x≤y = subst (_≤ z) (sym (i≤j⇒i⊓j≡i x≤y))
      (*-cancelˡ-≤-pos x z (+ d)
        (subst ((+ d) * x ≤_) (sym dz≡axby)
          (subst (_≤ (+ a) * x + (+ b) * y) (weight-sum x)
            (+-monoʳ-≤ ((+ a) * x) (*-monoˡ-≤-nonNeg (+ b) x≤y)))))
  ... | inj₂ y≤x = subst (_≤ z) (sym (i≥j⇒i⊓j≡j y≤x))
      (*-cancelˡ-≤-pos y z (+ d)
        (subst ((+ d) * y ≤_) (sym dz≡axby)
          (subst (_≤ (+ a) * x + (+ b) * y) (weight-sum y)
            (+-monoˡ-≤ ((+ b) * y) (*-monoˡ-≤-nonNeg (+ a) y≤x)))))

  -- The upper bound: the combination projects no higher than max(x, y).
  bound-hi : ∀ {x y z} → (+ d) * z ≡ (+ a) * x + (+ b) * y → z ≤ (x ⊔ y)
  bound-hi {x} {y} {z} dz≡axby with ≤-total x y
  ... | inj₁ x≤y = subst (z ≤_) (sym (i≤j⇒i⊔j≡j x≤y))
      (*-cancelˡ-≤-pos z y (+ d)
        (subst ((+ d) * z ≤_) (weight-sum y)
          (subst (_≤ (+ a) * y + (+ b) * y) (sym dz≡axby)
            (+-monoˡ-≤ ((+ b) * y) (*-monoˡ-≤-nonNeg (+ a) x≤y)))))
  ... | inj₂ y≤x = subst (z ≤_) (sym (i≥j⇒i⊔j≡i y≤x))
      (*-cancelˡ-≤-pos z x (+ d)
        (subst ((+ d) * z ≤_) (weight-sum x)
          (subst (_≤ (+ a) * x + (+ b) * x) (sym dz≡axby)
            (+-monoʳ-≤ ((+ a) * x) (*-monoˡ-≤-nonNeg (+ b) y≤x)))))

-- The dot product c · p, defined as foldr _+_ 0ℤ of the pointwise product.
dot : ∀ {n} → (Fin n → ℤ) → (Fin n → ℤ) → ℤ
dot c p = foldr _+_ 0ℤ (λ i → c i * p i)

private
  -- Pure ring identities used to push + d through the dot product.
  distrib1 : ∀ c0 d z0 dz → d * (c0 * z0 + dz) ≡ c0 * (d * z0) + d * dz
  distrib1 = solve-∀

  distrib2 : ∀ c0 a b x0 y0 dx dy →
    c0 * (a * x0 + b * y0) + (a * dx + b * dy) ≡
      a * (c0 * x0 + dx) + b * (c0 * y0 + dy)
  distrib2 = solve-∀

  zero-eq : ∀ d a b → d * 0ℤ ≡ a * 0ℤ + b * 0ℤ
  zero-eq = solve-∀

-- The denominator-cleared combination transfers from each coordinate to
-- the dot product: + d * dot c Z ≡ + a * dot c X + + b * dot c Y.
dot-combo : ∀ {n a b d} (c X Y Z : Fin n → ℤ) →
  (∀ i → (+ d) * Z i ≡ (+ a) * X i + (+ b) * Y i) →
  (+ d) * dot c Z ≡ (+ a) * dot c X + (+ b) * dot c Y
dot-combo {n = 0} {a} {b} {d} c X Y Z combo = zero-eq (+ d) (+ a) (+ b)
dot-combo {n = suc n} {a} {b} {d} c X Y Z combo =
  trans (distrib1 (c fzero) (+ d) (Z fzero) (dot (tail c) (tail Z)))
  (trans (cong₂ _+_ (cong (c fzero *_) (combo fzero))
                     (dot-combo {n = n} {a} {b} {d} (tail c) (tail X) (tail Y) (tail Z)
                                        (λ i → combo (fsuc i))))
         (distrib2 (c fzero) (+ a) (+ b) (X fzero) (Y fzero)
                   (dot (tail c) (tail X)) (dot (tail c) (tail Y))))

-- The betweenness corollary for the ℤ-linear form: the dot product of the
-- combination point lies between the dot products of the two endpoints.
dot-between : ∀ {n a b d} (d≡a+b : d ≡ a +ℕ b) (d≢0 : d ≢ 0) (c X Y Z : Fin n → ℤ) →
  (∀ i → (+ d) * Z i ≡ (+ a) * X i + (+ b) * Y i) →
  (dot c X ⊓ dot c Y) ≤ dot c Z × dot c Z ≤ (dot c X ⊔ dot c Y)
dot-between {n} {a} {b} {d} d≡a+b d≢0 c X Y Z combo =
  bound-lo {a} {b} {d} d≡a+b d≢0 (dot-combo {n} {a} {b} {d} c X Y Z combo) ,
  bound-hi {a} {b} {d} d≡a+b d≢0 (dot-combo {n} {a} {b} {d} c X Y Z combo)
