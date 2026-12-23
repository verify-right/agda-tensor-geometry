{-# OPTIONS --safe --without-K #-}
-- The splitting-line lemma for four points of the rational plane.
--
-- Let a, b, c be non-collinear and d a fourth point different from a, b, c.
-- Then some line through two of the four points has the other two strictly
-- on opposite sides: orient p q x > 0 > orient p q y.
--
-- Barycentric proof. Put D = orient a b c and
--   oA = orient b c d,  oB = orient c a d,  oC = orient a b d.
-- Then oA + oB + oC = D, and oA/D, oB/D, oC/D are the barycentric
-- coordinates of d. Orientations of the six lines through pairs of points:
--
--   line b c separates a, d   iff  D·oA < 0   (orient b c a = D, orient b c d = oA)
--   line c a separates b, d   iff  D·oB < 0
--   line a b separates c, d   iff  D·oC < 0
--   line a d separates b, c   iff  oB·oC > 0   (orient a d b = −oC, orient a d c = oB)
--   line b d separates c, a   iff  oC·oA > 0
--   line c d separates a, b   iff  oA·oB > 0
--
-- If no D·o is negative, all barycentric coordinates are ≥ 0 and sum to 1.
-- At most one vanishes: two zero coordinates put d at a vertex
-- (D·(d − a) = oB (b − a) + oC (c − a)). So two coordinates are positive,
-- and the line through d and the third vertex separates the other two.
-- All identities are polynomial and proved by the ring solver; the case
-- analysis uses only `Q.<-cmp`. No division is performed.
-- Source: Eto, The Integers We Thought We Knew, Lemma A.7(a), as used in
-- the campaign notes; the argument here is a direct barycentric derivation.
module Arithmetic.SplittingLine where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Orientation
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_; Σ; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_; positive; negative; nonNegative; NonZero; ≢-nonZero)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

-- The four points, indexed by Fin 4.
quad : Point → Point → Point → Point → Fin 4 → Point
quad a b c d zero = a
quad a b c d (suc zero) = b
quad a b c d (suc (suc zero)) = c
quad a b c d (suc (suc (suc zero))) = d

-- A line through P i, P j with P k and P l strictly on opposite sides.
record SplitLine (P : Fin 4 → Point) : Set where
  constructor splitLine
  field
    i j k l : Fin 4
    i≢j : i ≢ j
    pos : 0ℚ < orient (P i) (P j) (P k)
    neg : orient (P i) (P j) (P l) < 0ℚ

private
  -- A product of two rationals is negative iff they have opposite strict signs.
  opposite : ∀ x y → x * y < 0ℚ → (0ℚ < x × y < 0ℚ) ⊎ (x < 0ℚ × 0ℚ < y)
  opposite x y h with Q.<-cmp x 0ℚ | Q.<-cmp y 0ℚ
  ... | tri< x<0 _ _ | tri> _ _ 0<y = inj₂ (x<0 , 0<y)
  ... | tri> _ _ 0<x | tri< y<0 _ _ = inj₁ (0<x , y<0)
  ... | tri< x<0 _ _ | tri< y<0 _ _ = ⊥-elim (Q.<-asym h (Q.positive⁻¹ (x * y) {{Q.neg*neg⇒pos x {{negative x<0}} y {{negative y<0}}}}))
  ... | tri> _ _ 0<x | tri> _ _ 0<y = ⊥-elim (Q.<-asym h (Q.positive⁻¹ (x * y) {{Q.pos*pos⇒pos x {{positive 0<x}} y {{positive 0<y}}}}))
  ... | tri≈ _ x≡0 _ | _ = ⊥-elim (Q.<-irrefl (trans (cong (_* y) x≡0) (Q.*-zeroˡ y)) h)
  ... | _ | tri≈ _ y≡0 _ = ⊥-elim (Q.<-irrefl (trans (cong (x *_) y≡0) (Q.*-zeroʳ x)) h)

  sep : ∀ {P : Fin 4 → Point} (i j k l : Fin 4) → i ≢ j →
    orient (P i) (P j) (P k) * orient (P i) (P j) (P l) < 0ℚ → SplitLine P
  sep i j k l i≢j h with opposite _ _ h
  ... | inj₁ (p , n) = splitLine i j k l i≢j p n
  ... | inj₂ (n , p) = splitLine i j l k i≢j p n

  mul-zero : ∀ x y → x ≢ 0ℚ → x * y ≡ 0ℚ → y ≡ 0ℚ
  mul-zero x y x≢0 h =
    trans (sym (Q.*-identityˡ y))
      (trans (cong (_* y) (sym (Q.*-inverseˡ x {{≢-nonZero x≢0}})))
        (trans (Q.*-assoc r x y) (trans (cong (r *_) h) (Q.*-zeroʳ r))))
    where r = (1/ x) {{≢-nonZero x≢0}}

  pos-div : ∀ k x → 0ℚ < k → 0ℚ < k * x → 0ℚ < x
  pos-div k x 0<k h with Q.<-cmp 0ℚ x
  ... | tri< 0<x _ _ = 0<x
  ... | tri≈ _ e _ = ⊥-elim (Q.<-irrefl (sym (trans (cong (k *_) (sym e)) (Q.*-zeroʳ k))) h)
  ... | tri> _ _ x<0 = ⊥-elim (Q.<-asym h (Q.negative⁻¹ (k * x) {{Q.pos*neg⇒neg k {{positive 0<k}} x {{negative x<0}}}}))

  sum-ident : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ →
    ((c₁ - b₁) * (d₂ - b₂) - (c₂ - b₂) * (d₁ - b₁)) + ((a₁ - c₁) * (d₂ - c₂) - (a₂ - c₂) * (d₁ - c₁)) + ((b₁ - a₁) * (d₂ - a₂) - (b₂ - a₂) * (d₁ - a₁)) ≡ ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁))
  sum-ident = solve-∀

  cramer₁ : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ →
    ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁)) * (d₁ - a₁) ≡ ((a₁ - c₁) * (d₂ - c₂) - (a₂ - c₂) * (d₁ - c₁)) * (b₁ - a₁) + ((b₁ - a₁) * (d₂ - a₂) - (b₂ - a₂) * (d₁ - a₁)) * (c₁ - a₁)
  cramer₁ = solve-∀

  cramer₂ : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ →
    ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁)) * (d₂ - a₂) ≡ ((a₁ - c₁) * (d₂ - c₂) - (a₂ - c₂) * (d₁ - c₁)) * (b₂ - a₂) + ((b₁ - a₁) * (d₂ - a₂) - (b₂ - a₂) * (d₁ - a₁)) * (c₂ - a₂)
  cramer₂ = solve-∀

  diff-zero : ∀ x y → x - y ≡ 0ℚ → x ≡ y
  diff-zero x y h = trans (sym (back x y)) (trans (cong (y +_) h) (Q.+-identityʳ y))
    where
    back : ∀ x y → y + (x - y) ≡ x
    back = solve-∀

  -- Two vanishing barycentric numerators put d at the vertex a.
  two-zero : ∀ a b c d → orient a b c ≢ 0ℚ → orient c a d ≡ 0ℚ → orient a b d ≡ 0ℚ → d ≡ a
  two-zero (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) (d₁ , d₂) nz oB oC = cong₂ _,_
    (diff-zero d₁ a₁ (mul-zero _ _ nz (trans (cramer₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) (zero-comb oB oC))))
    (diff-zero d₂ a₂ (mul-zero _ _ nz (trans (cramer₂ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) (zero-comb oB oC))))
    where
    zero-comb : ∀ {x y u v} → x ≡ 0ℚ → y ≡ 0ℚ → x * u + y * v ≡ 0ℚ
    zero-comb {u = u} {v = v} refl refl = trans (cong₂ _+_ (Q.*-zeroˡ u) (Q.*-zeroˡ v)) (Q.+-identityˡ 0ℚ)

  sq-pos : ∀ x → x ≢ 0ℚ → 0ℚ < x * x
  sq-pos x x≢0 with Q.<-cmp x 0ℚ
  ... | tri< x<0 _ _ = Q.positive⁻¹ (x * x) {{Q.neg*neg⇒pos x {{negative x<0}} x {{negative x<0}}}}
  ... | tri≈ _ e _ = ⊥-elim (x≢0 e)
  ... | tri> _ _ 0<x = Q.positive⁻¹ (x * x) {{Q.pos*pos⇒pos x {{positive 0<x}} x {{positive 0<x}}}}

  -- If D·X > 0 and D·Y > 0 then X·Y > 0.
  pair-pos : ∀ D X Y → D ≢ 0ℚ → 0ℚ < D * X → 0ℚ < D * Y → 0ℚ < X * Y
  pair-pos D X Y nz px py = pos-div (D * D) (X * Y) (sq-pos D nz)
    (subst (0ℚ <_) (go D X Y) (Q.positive⁻¹ _ {{Q.pos*pos⇒pos (D * X) {{positive px}} (D * Y) {{positive py}}}}))
    where
    go : ∀ D X Y → (D * X) * (D * Y) ≡ (D * D) * (X * Y)
    go = solve-∀

  neg-of-pos : ∀ p → 0ℚ < p → - p < 0ℚ
  neg-of-pos p h = Q.neg-antimono-< h

  -- (−y)·x = −(x·y) and similar sign rewriting.
  flip-prod : ∀ x y → (- y) * x ≡ - (x * y)
  flip-prod = solve-∀

split4 : ∀ a b c d → orient a b c ≢ 0ℚ → d ≢ a → d ≢ b → d ≢ c → SplitLine (quad a b c d)
split4 a b c d nz da db dc = go (Q.<-cmp (D * oA) 0ℚ) (Q.<-cmp (D * oB) 0ℚ) (Q.<-cmp (D * oC) 0ℚ)
  where
  D = orient a b c
  oA = orient b c d
  oB = orient c a d
  oC = orient a b d

  cyc₁ : D ≡ orient b c a
  cyc₁ = orient-cyclic a b c
  cyc₂ : D ≡ orient c a b
  cyc₂ = trans cyc₁ (orient-cyclic b c a)

  nz₁ : orient b c a ≢ 0ℚ
  nz₁ e = nz (trans cyc₁ e)
  nz₂ : orient c a b ≢ 0ℚ
  nz₂ e = nz (trans cyc₂ e)

  lineBC : D * oA < 0ℚ → SplitLine (quad a b c d)
  lineBC h = sep (suc zero) (suc (suc zero)) zero (suc (suc (suc zero))) (λ ())
    (subst (_< 0ℚ) (cong (_* oA) cyc₁) h)

  lineCA : D * oB < 0ℚ → SplitLine (quad a b c d)
  lineCA h = sep (suc (suc zero)) zero (suc zero) (suc (suc (suc zero))) (λ ())
    (subst (_< 0ℚ) (cong (_* oB) cyc₂) h)

  lineAB : D * oC < 0ℚ → SplitLine (quad a b c d)
  lineAB h = sep zero (suc zero) (suc (suc zero)) (suc (suc (suc zero))) (λ ()) h

  -- orient a d b = −oC, orient a d c = oB
  lineAD : 0ℚ < oB * oC → SplitLine (quad a b c d)
  lineAD h = sep zero (suc (suc (suc zero))) (suc zero) (suc (suc zero)) (λ ())
    (subst (_< 0ℚ)
      (sym (cong₂ _*_ (orient-swap′ a b d) (trans (orient-cyclic a d c) (orient-cyclic d c a))))
      (subst (_< 0ℚ) (sym (flip-prod oB oC)) (neg-of-pos _ h)))

  -- orient b d c = −oA, orient b d a = oC
  lineBD : 0ℚ < oC * oA → SplitLine (quad a b c d)
  lineBD h = sep (suc zero) (suc (suc (suc zero))) (suc (suc zero)) zero (λ ())
    (subst (_< 0ℚ)
      (sym (cong₂ _*_ (orient-swap′ b c d) (trans (orient-cyclic b d a) (orient-cyclic d a b))))
      (subst (_< 0ℚ) (sym (flip-prod oC oA)) (neg-of-pos _ h)))

  -- orient c d a = −oB, orient c d b = oA
  lineCD : 0ℚ < oA * oB → SplitLine (quad a b c d)
  lineCD h = sep (suc (suc zero)) (suc (suc (suc zero))) zero (suc zero) (λ ())
    (subst (_< 0ℚ)
      (sym (cong₂ _*_ (orient-swap′ c a d) (trans (orient-cyclic c d b) (orient-cyclic d b c))))
      (subst (_< 0ℚ) (sym (flip-prod oA oB)) (neg-of-pos _ h)))

  zA : D * oA ≡ 0ℚ → oA ≡ 0ℚ
  zA = mul-zero D oA nz
  zB : D * oB ≡ 0ℚ → oB ≡ 0ℚ
  zB = mul-zero D oB nz
  zC : D * oC ≡ 0ℚ → oC ≡ 0ℚ
  zC = mul-zero D oC nz

  T : ℚ → Set
  T x = Tri (x < 0ℚ) (x ≡ 0ℚ) (0ℚ < x)

  go : T (D * oA) → T (D * oB) → T (D * oC) → SplitLine (quad a b c d)
  go (tri< h _ _) _ _ = lineBC h
  go _ (tri< h _ _) _ = lineCA h
  go _ _ (tri< h _ _) = lineAB h
  go (tri> _ _ pa) (tri> _ _ pb) (tri> _ _ pc) = lineAD (pair-pos D oB oC nz pb pc)
  go (tri> _ _ pa) (tri> _ _ pb) (tri≈ _ _ _) = lineCD (pair-pos D oA oB nz pa pb)
  go (tri> _ _ pa) (tri≈ _ _ _) (tri> _ _ pc) = lineBD (pair-pos D oC oA nz pc pa)
  go (tri≈ _ _ _) (tri> _ _ pb) (tri> _ _ pc) = lineAD (pair-pos D oB oC nz pb pc)
  go (tri> _ _ _) (tri≈ _ zb _) (tri≈ _ zc _) =
    ⊥-elim (da (two-zero a b c d nz (zB zb) (zC zc)))
  go (tri≈ _ za _) (tri> _ _ _) (tri≈ _ zc _) =
    ⊥-elim (db (two-zero b c a d nz₁ (zC zc) (zA za)))
  go (tri≈ _ za _) (tri≈ _ zb _) (tri> _ _ _) =
    ⊥-elim (dc (two-zero c a b d nz₂ (zA za) (zB zb)))
  go (tri≈ _ _ _) (tri≈ _ zb _) (tri≈ _ zc _) =
    ⊥-elim (da (two-zero a b c d nz (zB zb) (zC zc)))
