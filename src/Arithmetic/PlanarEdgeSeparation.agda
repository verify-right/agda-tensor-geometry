{-# OPTIONS --safe --without-K #-}
-- Separation of a point from a finite planar set by a hull edge.
--
-- Let Z be a finite list of rational points that are not all collinear
-- (`NonCollinear`) and x ∉ conv Z. Then there are p, q ∈ Z with
--
--   orient p q z ≥ 0 for every z ∈ Z   (the edge p→q supports Z) and
--   orient p q x < 0                   (x is strictly right of it).
--
-- Theorem `edge-separation`.
-- Proof. Arithmetic.Separation.sep gives u with dot u z < dot u x on Z. Take a
-- ∈ Z maximising dot u (`select`).
--  * If another point z ≠ a also maximises dot u, then z−a ⟂ u, the line
--    through a and z is the line dot u · = dot u a, Z lies on one side and x
--    strictly on the other (`edgeA`, Lagrange identity `ident-orient`).
--  * Otherwise a is the unique maximiser and every z ≠ a has dot u (z−a) < 0.
--    Cross products of such vectors are ordered transitively, by
--    cross a c · ⟨u,b⟩ = cross a b · ⟨u,c⟩ + cross b c · ⟨u,a⟩ (`plu`). Choose
--    m₁, m₂ ∈ Z∖{a} with all of Z counterclockwise of a→m₁ and clockwise of
--    a→m₂. If x were left of a→m₁ and of m₂→a, the same identity
--    for (m₁−a, x−a, m₂−a) gives cross(m₁−a, m₂−a)·⟨u,x−a⟩ ≤ 0, while
--    non-collinearity gives cross(m₁−a, m₂−a) > 0 and ⟨u,x−a⟩ > 0.
-- No square roots, no sorting by angle: only selection of an extremum under
-- a transitive total relation.
module Arithmetic.PlanarEdgeSeparation where

open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.EuclidLength using (norm²; dot)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.ProjectionChain using (cross)
open import Arithmetic.Segment using (_≟ₚ_; zero-or-pos; diff≡0⇒≡)
open import Arithmetic.Separation using (sep)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; filter)
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?)
import Data.List.Relation.Unary.Any as Any
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; _>_; positive; negative; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; ¬?; _×?_)
open import Relation.Nullary.Negation.Core using (¬_)

NonCollinear : List Point → Set
NonCollinear Z = Σ Point λ p → Σ Point λ q → Σ Point λ r →
  p ∈ Z × q ∈ Z × r ∈ Z × ¬ orient p q r ≡ 0ℚ

EdgeWitness : List Point → Point → Set
EdgeWitness Z x = Σ Point λ p → Σ Point λ q → p ∈ Z × q ∈ Z ×
  (∀ {z} → z ∈ Z → 0ℚ ≤ orient p q z) × orient p q x < 0ℚ

------------------------------------------------------------------------
-- Selecting an extremum under a transitive total relation

select : ∀ {A : Set} (R : A → A → Set) → (∀ x y → R x y ⊎ R y x) → ∀ {L : List A} {e} → e ∈ L →
  (∀ {x y z} → x ∈ L → y ∈ L → z ∈ L → R x y → R y z → R x z) →
  Σ A λ m → m ∈ L × (∀ {z} → z ∈ L → R m z)
select {A} R tot {[]} () _
select {A} R tot {y ∷ ys} _ tr = sel y ys tr
  where
  rfl : ∀ x → R x x
  rfl x = [ (λ r → r) , (λ r → r) ]′ (tot x x)

  pick : ∀ y ws m → m ∈ ws → (∀ {z} → z ∈ ws → R m z) →
    (∀ {x y′ z} → x ∈ y ∷ ws → y′ ∈ y ∷ ws → z ∈ y ∷ ws → R x y′ → R y′ z → R x z) →
    Σ A λ m′ → m′ ∈ y ∷ ws × (∀ {z} → z ∈ y ∷ ws → R m′ z)
  pick y ws m m∈ f t with tot y m
  ... | inj₁ ym = y , here refl , λ { (here refl) → rfl y ; (there z∈) → t (here refl) (there m∈) (there z∈) ym (f z∈) }
  ... | inj₂ my = m , there m∈ , λ { (here refl) → my ; (there z∈) → f z∈ }

  sel : ∀ y ys → (∀ {x y′ z} → x ∈ y ∷ ys → y′ ∈ y ∷ ys → z ∈ y ∷ ys → R x y′ → R y′ z → R x z) →
    Σ A λ m → m ∈ y ∷ ys × (∀ {z} → z ∈ y ∷ ys → R m z)
  sel y [] t = y , here refl , λ { (here refl) → rfl y }
  sel y (w ∷ ws) t with sel w ws (λ a b c → t (there a) (there b) (there c))
  ... | m , m∈ , f = pick y (w ∷ ws) m m∈ f t

------------------------------------------------------------------------
-- Rational sign lemmas

private
  neg0 : - 0ℚ ≡ 0ℚ
  neg0 = trans (sym (Q.+-identityʳ (- 0ℚ))) (Q.+-inverseˡ 0ℚ)

  nonneg-of-mul : ∀ {X t} → t < 0ℚ → X * t ≤ 0ℚ → 0ℚ ≤ X
  nonneg-of-mul {X} {t} t<0 h with Q.<-cmp X 0ℚ
  ... | tri< X<0 _ _ = ⊥-elim (Q.≤⇒≯ h (subst (_< X * t) (Q.*-zeroˡ t) (Q.*-monoˡ-<-neg t {{negative t<0}} X<0)))
  ... | tri≈ _ e _ = Q.≤-reflexive (sym e)
  ... | tri> _ _ 0<X = Q.<⇒≤ 0<X

  neg-of-mul : ∀ {X t} → t < 0ℚ → 0ℚ < X → X * t < 0ℚ
  neg-of-mul {X} {t} t<0 0<X = subst (X * t <_) (Q.*-zeroˡ t) (Q.*-monoˡ-<-neg t {{negative t<0}} 0<X)

  pos-of-mul : ∀ {X t} → t < 0ℚ → X * t < 0ℚ → 0ℚ < X
  pos-of-mul {X} {t} t<0 h with Q.<-cmp X 0ℚ
  ... | tri< X<0 _ _ = ⊥-elim (Q.<-asym h (subst (_< X * t) (Q.*-zeroˡ t) (Q.*-monoˡ-<-neg t {{negative t<0}} X<0)))
  ... | tri≈ _ e _ = ⊥-elim (Q.<-irrefl (trans (cong (_* t) e) (Q.*-zeroˡ t)) h)
  ... | tri> _ _ 0<X = 0<X

  zero-of-mul : ∀ {X t} → t < 0ℚ → X * t ≡ 0ℚ → X ≡ 0ℚ
  zero-of-mul {X} {t} t<0 e with Q.<-cmp X 0ℚ
  ... | tri< X<0 _ _ = ⊥-elim (Q.<-irrefl (sym e) (subst (_< X * t) (Q.*-zeroˡ t) (Q.*-monoˡ-<-neg t {{negative t<0}} X<0)))
  ... | tri≈ _ x0 _ = x0
  ... | tri> _ _ 0<X = ⊥-elim (Q.<-irrefl e (neg-of-mul t<0 0<X))

  pos*pos : ∀ {X t} → 0ℚ < X → 0ℚ < t → 0ℚ < X * t
  pos*pos {X} {t} 0<X 0<t = subst (_< X * t) (Q.*-zeroʳ X) (Q.*-monoʳ-<-pos X {{positive 0<X}} 0<t)

  nonneg*neg : ∀ {X t} → 0ℚ ≤ X → t < 0ℚ → X * t ≤ 0ℚ
  nonneg*neg {X} {t} 0≤X t<0 = Q.≤-trans (Q.*-monoˡ-≤-nonNeg X {{nonNegative 0≤X}} (Q.<⇒≤ t<0)) (Q.≤-reflexive (Q.*-zeroʳ X))

  nonneg*nonpos : ∀ {X t} → 0ℚ ≤ X → t ≤ 0ℚ → X * t ≤ 0ℚ
  nonneg*nonpos {X} {t} 0≤X t≤0 = Q.≤-trans (Q.*-monoˡ-≤-nonNeg X {{nonNegative 0≤X}} t≤0) (Q.≤-reflexive (Q.*-zeroʳ X))

  nonpos+nonpos : ∀ {a b} → a ≤ 0ℚ → b ≤ 0ℚ → a + b ≤ 0ℚ
  nonpos+nonpos a≤0 b≤0 = Q.≤-trans (Q.+-mono-≤ a≤0 b≤0) (Q.≤-reflexive (Q.+-identityˡ 0ℚ))

  neg-nonpos : ∀ {a} → a ≤ 0ℚ → 0ℚ ≤ - a
  neg-nonpos {a} a≤0 = Q.≤-trans (Q.≤-reflexive (sym neg0)) (Q.neg-antimono-≤ a≤0)

  neg-pos : ∀ {a} → 0ℚ < a → - a < 0ℚ
  neg-pos {a} 0<a = subst (- a <_) neg0 (Q.neg-antimono-< 0<a)

  sub-nonpos : ∀ {x y} → x ≤ y → x - y ≤ 0ℚ
  sub-nonpos {x} {y} x≤y = Q.≤-trans (Q.+-monoˡ-≤ (- y) x≤y) (Q.≤-reflexive (Q.+-inverseʳ y))

  sub-pos : ∀ {x y} → x < y → 0ℚ < y - x
  sub-pos {x} {y} x<y = subst (_< y - x) (Q.+-inverseʳ x) (Q.+-monoˡ-< (- x) x<y)

  scale-nonneg : ∀ {N o} → 0ℚ < N → 0ℚ ≤ N * o → 0ℚ ≤ o
  scale-nonneg {N} {o} 0<N h = Q.*-cancelˡ-≤-pos N {{positive 0<N}} (subst (_≤ N * o) (sym (Q.*-zeroʳ N)) h)

  scale-neg : ∀ {N o} → 0ℚ < N → N * o < 0ℚ → o < 0ℚ
  scale-neg {N} {o} 0<N h = Q.*-cancelˡ-<-nonNeg N {{nonNegative (Q.<⇒≤ 0<N)}} (subst (N * o <_) (sym (Q.*-zeroʳ N)) h)

  scale-zero : ∀ {N X} → 0ℚ < N → N * X ≡ 0ℚ → X ≡ 0ℚ
  scale-zero {N} {X} 0<N e = Q.≤-antisym
    (Q.*-cancelˡ-≤-pos N {{positive 0<N}} (subst (N * X ≤_) (sym (Q.*-zeroʳ N)) (Q.≤-reflexive e)))
    (scale-nonneg 0<N (Q.≤-reflexive (sym e)))

------------------------------------------------------------------------
-- Polynomial identities

private
  plu : ∀ u a b c → cross a c * dot u b ≡ cross a b * dot u c + cross b c * dot u a
  plu (u₁ , u₂) (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) = go u₁ u₂ a₁ a₂ b₁ b₂ c₁ c₂
    where
    go : ∀ u₁ u₂ a₁ a₂ b₁ b₂ c₁ c₂ →
      (a₁ * c₂ - a₂ * c₁) * (u₁ * b₁ + u₂ * b₂) ≡
      (a₁ * b₂ - a₂ * b₁) * (u₁ * c₁ + u₂ * c₂) + (b₁ * c₂ - b₂ * c₁) * (u₁ * a₁ + u₂ * a₂)
    go = solve-∀

  ident-orient : ∀ u p q r → norm² u * orient p q r ≡
    dot u (diff q p) * cross u (diff r p) - cross u (diff q p) * dot u (diff r p)
  ident-orient (u₁ , u₂) (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) = go u₁ u₂ p₁ p₂ q₁ q₂ r₁ r₂
    where
    go : ∀ u₁ u₂ p₁ p₂ q₁ q₂ r₁ r₂ →
      (u₁ * u₁ + u₂ * u₂) * ((q₁ - p₁) * (r₂ - p₂) - (q₂ - p₂) * (r₁ - p₁)) ≡
      (u₁ * (q₁ - p₁) + u₂ * (q₂ - p₂)) * (u₁ * (r₂ - p₂) - u₂ * (r₁ - p₁))
      - (u₁ * (q₂ - p₂) - u₂ * (q₁ - p₁)) * (u₁ * (r₁ - p₁) + u₂ * (r₂ - p₂))
    go = solve-∀

  lin-diff : ∀ u z p → dot u (diff z p) ≡ dot u z - dot u p
  lin-diff (u₁ , u₂) (z₁ , z₂) (p₁ , p₂) = go u₁ u₂ z₁ z₂ p₁ p₂
    where
    go : ∀ u₁ u₂ z₁ z₂ p₁ p₂ → u₁ * (z₁ - p₁) + u₂ * (z₂ - p₂) ≡ (u₁ * z₁ + u₂ * z₂) - (u₁ * p₁ + u₂ * p₂)
    go = solve-∀

  fin0 : ∀ c s t → 0ℚ * c - s * t ≡ - (s * t)
  fin0 = solve-∀

  cross-swap : ∀ a b → cross b a ≡ - cross a b
  cross-swap (a₁ , a₂) (b₁ , b₂) = go a₁ a₂ b₁ b₂
    where
    go : ∀ a₁ a₂ b₁ b₂ → b₁ * a₂ - b₂ * a₁ ≡ - (a₁ * b₂ - a₂ * b₁)
    go = solve-∀

  cross0r : ∀ w a → cross w (diff a a) ≡ 0ℚ
  cross0r (w₁ , w₂) (a₁ , a₂) = go w₁ w₂ a₁ a₂
    where
    go : ∀ w₁ w₂ a₁ a₂ → w₁ * (a₂ - a₂) - w₂ * (a₁ - a₁) ≡ 0ℚ
    go = solve-∀

  orient-aaa : ∀ a → orient a a a ≡ 0ℚ
  orient-aaa (a₁ , a₂) = go a₁ a₂
    where
    go : ∀ a₁ a₂ → (a₁ - a₁) * (a₂ - a₂) - (a₂ - a₂) * (a₁ - a₁) ≡ 0ℚ
    go = solve-∀

  orient-decomp : ∀ a p q r → orient p q r ≡
    cross (diff p a) (diff q a) + (cross (diff q a) (diff r a) + cross (diff r a) (diff p a))
  orient-decomp (a₁ , a₂) (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) = go a₁ a₂ p₁ p₂ q₁ q₂ r₁ r₂
    where
    go : ∀ a₁ a₂ p₁ p₂ q₁ q₂ r₁ r₂ →
      (q₁ - p₁) * (r₂ - p₂) - (q₂ - p₂) * (r₁ - p₁) ≡
      (p₁ - a₁) * (q₂ - a₂) - (p₂ - a₂) * (q₁ - a₁)
      + ((q₁ - a₁) * (r₂ - a₂) - (q₂ - a₂) * (r₁ - a₁) + ((r₁ - a₁) * (p₂ - a₂) - (r₂ - a₂) * (p₁ - a₁)))
    go = solve-∀

  orient-flip : ∀ a m z → cross (diff a m) (diff z m) ≡ cross (diff z a) (diff m a)
  orient-flip (a₁ , a₂) (m₁ , m₂) (z₁ , z₂) = go a₁ a₂ m₁ m₂ z₁ z₂
    where
    go : ∀ a₁ a₂ m₁ m₂ z₁ z₂ →
      (a₁ - m₁) * (z₂ - m₂) - (a₂ - m₂) * (z₁ - m₁) ≡ (z₁ - a₁) * (m₂ - a₂) - (z₂ - a₂) * (m₁ - a₁)
    go = solve-∀

  dot0 : ∀ z → dot (0ℚ , 0ℚ) z ≡ 0ℚ
  dot0 (z₁ , z₂) = go z₁ z₂
    where
    go : ∀ a b → 0ℚ * a + 0ℚ * b ≡ 0ℚ
    go = solve-∀

  nd1 : ∀ u d → norm² u * proj₁ d ≡ dot u d * proj₁ u - cross u d * proj₂ u
  nd1 (u₁ , u₂) (d₁ , d₂) = go u₁ u₂ d₁ d₂
    where
    go : ∀ u₁ u₂ d₁ d₂ → (u₁ * u₁ + u₂ * u₂) * d₁ ≡ (u₁ * d₁ + u₂ * d₂) * u₁ - (u₁ * d₂ - u₂ * d₁) * u₂
    go = solve-∀

  nd2 : ∀ u d → norm² u * proj₂ d ≡ dot u d * proj₂ u + cross u d * proj₁ u
  nd2 (u₁ , u₂) (d₁ , d₂) = go u₁ u₂ d₁ d₂
    where
    go : ∀ u₁ u₂ d₁ d₂ → (u₁ * u₁ + u₂ * u₂) * d₂ ≡ (u₁ * d₁ + u₂ * d₂) * u₂ + (u₁ * d₂ - u₂ * d₁) * u₁
    go = solve-∀

------------------------------------------------------------------------
-- Several maximisers: the edge lies on the line dot u · = max

private
  edgeA : ∀ {Z x} u p q → 0ℚ < norm² u → dot u (diff q p) ≡ 0ℚ → 0ℚ < cross u (diff q p) →
    (∀ {z} → z ∈ Z → dot u z ≤ dot u p) → dot u p < dot u x → p ∈ Z → q ∈ Z → EdgeWitness Z x
  edgeA {Z} {x} u p q 0<N hd 0<s bound px p∈ q∈ = p , q , p∈ , q∈ , left , right
    where
    N*o : ∀ r → norm² u * orient p q r ≡ - (cross u (diff q p) * dot u (diff r p))
    N*o r = trans (ident-orient u p q r)
      (trans (cong (λ e → e * cross u (diff r p) - cross u (diff q p) * dot u (diff r p)) hd)
        (fin0 (cross u (diff r p)) (cross u (diff q p)) (dot u (diff r p))))

    left : ∀ {z} → z ∈ Z → 0ℚ ≤ orient p q z
    left {z} z∈ = scale-nonneg 0<N (subst (0ℚ ≤_) (sym (N*o z))
      (neg-nonpos (nonneg*nonpos (Q.<⇒≤ 0<s)
        (subst (_≤ 0ℚ) (sym (lin-diff u z p)) (sub-nonpos (bound z∈))))))

    right : orient p q x < 0ℚ
    right = scale-neg 0<N (subst (_< 0ℚ) (sym (N*o x))
      (neg-pos (pos*pos 0<s (subst (0ℚ <_) (sym (lin-diff u x p)) (sub-pos px)))))

  caseA : ∀ {Z x} u p q → 0ℚ < norm² u → ¬ q ≡ p → dot u q ≡ dot u p →
    (∀ {z} → z ∈ Z → dot u z ≤ dot u p) → dot u p < dot u x → p ∈ Z → q ∈ Z → EdgeWitness Z x
  caseA {Z} {x} u p q 0<N q≢p eq bound px p∈ q∈ with Q.<-cmp 0ℚ (cross u (diff q p))
  ... | tri< 0<s _ _ = edgeA u p q 0<N hd 0<s bound px p∈ q∈
    where
    hd : dot u (diff q p) ≡ 0ℚ
    hd = trans (lin-diff u q p) (trans (cong (λ e → e - dot u p) eq) (Q.+-inverseʳ (dot u p)))
  ... | tri≈ _ s0 _ = ⊥-elim (q≢p (diff≡0⇒≡ q p (cong₂ _,_ d1 d2)))
    where
    hd : dot u (diff q p) ≡ 0ℚ
    hd = trans (lin-diff u q p) (trans (cong (λ e → e - dot u p) eq) (Q.+-inverseʳ (dot u p)))
    d1 : proj₁ (diff q p) ≡ 0ℚ
    d1 = scale-zero 0<N (trans (nd1 u (diff q p)) (trans (cong₂ (λ a b → a * proj₁ u - b * proj₂ u) hd (sym s0)) (z1 (proj₁ u) (proj₂ u))))
      where
      z1 : ∀ a b → 0ℚ * a - 0ℚ * b ≡ 0ℚ
      z1 = solve-∀
    d2 : proj₂ (diff q p) ≡ 0ℚ
    d2 = scale-zero 0<N (trans (nd2 u (diff q p)) (trans (cong₂ (λ a b → a * proj₂ u + b * proj₁ u) hd (sym s0)) (z2 (proj₁ u) (proj₂ u))))
      where
      z2 : ∀ a b → 0ℚ * b + 0ℚ * a ≡ 0ℚ
      z2 = solve-∀
  ... | tri> _ _ s<0 = edgeA u q p 0<N hd′ 0<s′ (λ z∈ → Q.≤-trans (bound z∈) (Q.≤-reflexive (sym eq))) (subst (_< dot u x) (sym eq) px) q∈ p∈
    where
    hd′ : dot u (diff p q) ≡ 0ℚ
    hd′ = trans (lin-diff u p q) (trans (cong (λ e → dot u p - e) eq) (Q.+-inverseʳ (dot u p)))
    0<s′ : 0ℚ < cross u (diff p q)
    0<s′ = subst (0ℚ <_) (sym (cs u p q)) (neg-flip s<0)
      where
      cs : ∀ u p q → cross u (diff p q) ≡ - cross u (diff q p)
      cs (u₁ , u₂) (p₁ , p₂) (q₁ , q₂) = go u₁ u₂ p₁ p₂ q₁ q₂
        where
        go : ∀ u₁ u₂ p₁ p₂ q₁ q₂ → u₁ * (p₂ - q₂) - u₂ * (p₁ - q₁) ≡ - (u₁ * (q₂ - p₂) - u₂ * (q₁ - p₁))
        go = solve-∀
      neg-flip : ∀ {a} → a < 0ℚ → 0ℚ < - a
      neg-flip {a} a<0 = subst (_< - a) neg0 (Q.neg-antimono-< a<0)

------------------------------------------------------------------------
-- A unique maximiser: the two edges at a

private
  other : ∀ {Z} a → NonCollinear Z → Σ Point λ z → z ∈ Z × ¬ z ≡ a
  other {Z} a (p , q , r , p∈ , q∈ , r∈ , nz) = go (p ≟ₚ a) (q ≟ₚ a) (r ≟ₚ a)
    where
    go : Dec (p ≡ a) → Dec (q ≡ a) → Dec (r ≡ a) → Σ Point λ z → z ∈ Z × ¬ z ≡ a
    go (no np) _ _ = p , p∈ , np
    go (yes _) (no nq) _ = q , q∈ , nq
    go (yes _) (yes _) (no nr) = r , r∈ , nr
    go (yes pa) (yes qa) (yes ra) = ⊥-elim (nz (trans (cong₃ orient pa qa ra) (orient-aaa a)))
      where
      cong₃ : ∀ (f : Point → Point → Point → ℚ) {a₁ a₂ b₁ b₂ c₁ c₂} → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
      cong₃ f refl refl refl = refl

  caseB : ∀ {Z x} u a → 0ℚ < norm² u → a ∈ Z → (∀ {z} → z ∈ Z → ¬ z ≡ a → dot u z < dot u a) →
    dot u a < dot u x → NonCollinear Z → EdgeWitness Z x
  caseB {Z} {x} u a 0<N a∈ strict ax nc = result
    where
    P? : ∀ z → Dec (¬ z ≡ a)
    P? z = ¬? (z ≟ₚ a)

    L : List Point
    L = filter P? Z

    -- dot u (z − a) < 0 for z ∈ L
    neg-u : ∀ {z} → z ∈ L → dot u (diff z a) < 0ℚ
    neg-u {z} zL with ∈-filter⁻ P? zL
    ... | z∈ , z≢a = subst (_< 0ℚ) (sym (lin-diff u z a)) (subst (dot u z - dot u a <_) (Q.+-inverseʳ (dot u a))
      (Q.+-monoˡ-< (- dot u a) (strict z∈ z≢a)))

    pos-u : 0ℚ < dot u (diff x a)
    pos-u = subst (0ℚ <_) (sym (lin-diff u x a)) (sub-pos ax)

    R : Point → Point → Set
    R y z = 0ℚ ≤ cross (diff y a) (diff z a)

    tot : ∀ y z → R y z ⊎ R z y
    tot y z with Q.≤-total 0ℚ (cross (diff y a) (diff z a))
    ... | inj₁ h = inj₁ h
    ... | inj₂ h = inj₂ (subst (0ℚ ≤_) (sym (cross-swap (diff y a) (diff z a))) (neg-nonpos h))

    tr : ∀ {y z w} → y ∈ L → z ∈ L → w ∈ L → R y z → R z w → R y w
    tr {y} {z} {w} yL zL wL ryz rzw = nonneg-of-mul (neg-u zL)
      (subst (_≤ 0ℚ) (sym (plu u (diff y a) (diff z a) (diff w a)))
        (nonpos+nonpos (nonneg*neg ryz (neg-u wL)) (nonneg*neg rzw (neg-u yL))))

    tot′ : ∀ y z → R z y ⊎ R y z
    tot′ y z = [ inj₂ , inj₁ ]′ (tot y z)

    tr′ : ∀ {y z w} → y ∈ L → z ∈ L → w ∈ L → R z y → R w z → R w y
    tr′ yL zL wL a b = tr wL zL yL b a

    e∈L : ∀ {z} → z ∈ Z → ¬ z ≡ a → z ∈ L
    e∈L = ∈-filter⁺ P?

    o : Σ Point λ z → z ∈ Z × ¬ z ≡ a
    o = other a nc

    sel₁ : Σ Point λ m → m ∈ L × (∀ {z} → z ∈ L → R m z)
    sel₁ = select R tot {L} (e∈L (proj₁ (proj₂ o)) (proj₂ (proj₂ o))) tr

    sel₂ : Σ Point λ m → m ∈ L × (∀ {z} → z ∈ L → R z m)
    sel₂ = select (λ y z → R z y) tot′ {L} (e∈L (proj₁ (proj₂ o)) (proj₂ (proj₂ o))) tr′

    finish : ∀ m₁ → m₁ ∈ L → (∀ {z} → z ∈ L → R m₁ z) → ∀ m₂ → m₂ ∈ L → (∀ {z} → z ∈ L → R z m₂) → EdgeWitness Z x
    finish m₁ m₁L f₁ m₂ m₂L f₂ = result
      where
      -- extend to all of Z (the point a gives the zero vector)
      ext₁ : ∀ {z} → z ∈ Z → R m₁ z
      ext₁ {z} z∈ with z ≟ₚ a
      ... | no z≢a = f₁ (e∈L z∈ z≢a)
      ... | yes e = subst (R m₁) (sym e) (Q.≤-reflexive (sym (cross0r (diff m₁ a) a)))

      ext₂ : ∀ {z} → z ∈ Z → R z m₂
      ext₂ {z} z∈ with z ≟ₚ a
      ... | no z≢a = f₂ (e∈L z∈ z≢a)
      ... | yes e = subst (λ y → R y m₂) (sym e) (Q.≤-reflexive (trans (sym (Q.*-zeroˡ 0ℚ)) (sym (c0l a (diff m₂ a)))))
        where
        c0l : ∀ a w → cross (diff a a) w ≡ 0ℚ * 0ℚ
        c0l (a₁ , a₂) (w₁ , w₂) = go a₁ a₂ w₁ w₂
          where
          go : ∀ a₁ a₂ w₁ w₂ → (a₁ - a₁) * w₂ - (a₂ - a₂) * w₁ ≡ 0ℚ * 0ℚ
          go = solve-∀

      w₁ w₂ : Point
      w₁ = diff m₁ a
      w₂ = diff m₂ a

      m₁∈ : m₁ ∈ Z
      m₁∈ = proj₁ (∈-filter⁻ P? m₁L)
      m₂∈ : m₂ ∈ Z
      m₂∈ = proj₁ (∈-filter⁻ P? m₂L)

      -- collinearity contradiction when no z is strictly counterclockwise of a→m₁
      all-zero : (∀ {z} → z ∈ Z → ¬ 0ℚ < cross w₁ (diff z a)) → ⊥
      all-zero = all-zero′ nc
        where
        all-zero′ : NonCollinear Z → (∀ {z} → z ∈ Z → ¬ 0ℚ < cross w₁ (diff z a)) → ⊥
        all-zero′ (p , q , r , p∈ , q∈ , r∈ , nz) none = nz (trans (orient-decomp a p q r)
          (trans (cong₂ _+_ (zc p∈ q∈) (cong₂ _+_ (zc q∈ r∈) (zc r∈ p∈)))
            (trans (cong (0ℚ +_) (Q.+-identityˡ 0ℚ)) (Q.+-identityˡ 0ℚ))))
          where
          c1 : ∀ {z} → z ∈ Z → cross w₁ (diff z a) ≡ 0ℚ
          c1 z∈ = Q.≤-antisym (Q.≮⇒≥ (none z∈)) (ext₁ z∈)
          zc : ∀ {s t} → s ∈ Z → t ∈ Z → cross (diff s a) (diff t a) ≡ 0ℚ
          zc {s} {t} s∈ t∈ = zero-of-mul (neg-u m₁L)
            (trans (plu u (diff s a) w₁ (diff t a))
              (trans (cong₂ _+_ (cong (_* dot u (diff t a)) (trans (cross-swap w₁ (diff s a)) (trans (cong -_ (c1 s∈)) neg0)))
                                (cong (_* dot u (diff s a)) (c1 t∈)))
                     (z3 (dot u (diff t a)) (dot u (diff s a)))))
            where
            z3 : ∀ a b → 0ℚ * a + 0ℚ * b ≡ 0ℚ
            z3 = solve-∀

      final : ∀ z₀ → z₀ ∈ Z → 0ℚ < cross w₁ (diff z₀ a) → EdgeWitness Z x
      final z₀ z₀∈ pos₀ = decide1 (Q.<-cmp (cross w₁ v) 0ℚ)
        where
        v : Point
        v = diff x a

        z₀≢a : ¬ z₀ ≡ a
        z₀≢a e = Q.<-irrefl (sym (trans (cong (λ y → cross w₁ (diff y a)) e) (cross0r w₁ a))) pos₀

        0≤z₀w₂ : 0ℚ ≤ cross (diff z₀ a) w₂
        0≤z₀w₂ = f₂ (e∈L z₀∈ z₀≢a)

        t₀ : dot u (diff z₀ a) < 0ℚ
        t₀ = neg-u (e∈L z₀∈ z₀≢a)

        T₁ : cross w₁ (diff z₀ a) * dot u w₂ < 0ℚ
        T₁ = neg-of-mul (neg-u m₂L) pos₀

        T₂ : cross (diff z₀ a) w₂ * dot u w₁ ≤ 0ℚ
        T₂ = nonneg*neg 0≤z₀w₂ (neg-u m₁L)

        sum<0 : cross w₁ (diff z₀ a) * dot u w₂ + cross (diff z₀ a) w₂ * dot u w₁ < 0ℚ
        sum<0 = Q.<-≤-trans (Q.+-mono-<-≤ T₁ T₂) (Q.≤-reflexive (Q.+-identityˡ 0ℚ))

        0<w₁w₂ : 0ℚ < cross w₁ w₂
        0<w₁w₂ = pos-of-mul t₀ (subst (_< 0ℚ) (sym (plu u w₁ (diff z₀ a) w₂)) sum<0)

        absurd : 0ℚ ≤ cross w₁ v → 0ℚ ≤ cross v w₂ → EdgeWitness Z x
        absurd h₁ h₂ = ⊥-elim (Q.≤⇒≯ rhs≤0 (pos*pos 0<w₁w₂ pos-u))
          where
          rhs≤0 : cross w₁ w₂ * dot u v ≤ 0ℚ
          rhs≤0 = subst (_≤ 0ℚ) (sym (plu u w₁ v w₂))
            (nonpos+nonpos (nonneg*neg h₁ (neg-u m₂L)) (nonneg*neg h₂ (neg-u m₁L)))

        decide2 : 0ℚ ≤ cross w₁ v → Tri (cross v w₂ < 0ℚ) (cross v w₂ ≡ 0ℚ) (cross v w₂ > 0ℚ) → EdgeWitness Z x
        decide2 h₁ (tri< c<0 _ _) = m₂ , a , m₂∈ , a∈ ,
          (λ {z} z∈ → subst (0ℚ ≤_) (sym (orient-flip a m₂ z)) (ext₂ z∈)) ,
          subst (_< 0ℚ) (sym (orient-flip a m₂ x)) c<0
        decide2 h₁ (tri≈ _ e _) = absurd h₁ (Q.≤-reflexive (sym e))
        decide2 h₁ (tri> _ _ p) = absurd h₁ (Q.<⇒≤ p)

        decide1 : Tri (cross w₁ v < 0ℚ) (cross w₁ v ≡ 0ℚ) (cross w₁ v > 0ℚ) → EdgeWitness Z x
        decide1 (tri< c<0 _ _) = a , m₁ , a∈ , m₁∈ , (λ z∈ → ext₁ z∈) , c<0
        decide1 (tri≈ _ e _) = decide2 (Q.≤-reflexive (sym e)) (Q.<-cmp (cross v w₂) 0ℚ)
        decide1 (tri> _ _ p) = decide2 (Q.<⇒≤ p) (Q.<-cmp (cross v w₂) 0ℚ)

      exists : Dec (Any (λ z → 0ℚ < cross w₁ (diff z a)) Z) → EdgeWitness Z x
      exists (no ¬any) = ⊥-elim (all-zero (λ {z} z∈ pos → ¬any (Any.map (λ { refl → pos }) z∈)))
      exists (yes any) with find any
      ... | z₀ , z₀∈ , pos₀ = final z₀ z₀∈ pos₀

      result : EdgeWitness Z x
      result = exists (any? (λ z → 0ℚ Q.<? cross w₁ (diff z a)) Z)

    result : EdgeWitness Z x
    result = finish (proj₁ sel₁) (proj₁ (proj₂ sel₁)) (proj₂ (proj₂ sel₁)) (proj₁ sel₂) (proj₁ (proj₂ sel₂)) (proj₂ (proj₂ sel₂))

------------------------------------------------------------------------
-- Main theorem

private
  at : ∀ {A : List Point} {z} {P : Point → Set} → z ∈ A → P z → Any P A
  at m h = Any.map (λ { refl → h }) m

edge-separation : ∀ {Z x} → NonCollinear Z → ¬ InHull Z x → EdgeWitness Z x
edge-separation {Z} {x} nc ¬h = go nc (sep Z x ¬h)
  where
  go : NonCollinear Z → (Σ Point λ u → ∀ a → a ∈ Z → dot u a < dot u x) → EdgeWitness Z x
  go (p₀ , _ , _ , p₀∈ , _) (u , su) = step u su (select (λ a b → dot u b ≤ dot u a) (λ a b → Q.≤-total (dot u b) (dot u a)) {Z} p₀∈
        (λ _ _ _ r s → Q.≤-trans s r))
    where
    step : ∀ u → (∀ a → a ∈ Z → dot u a < dot u x) → (Σ Point λ a → a ∈ Z × (∀ {z} → z ∈ Z → dot u z ≤ dot u a)) → EdgeWitness Z x
    step u su (a , a∈ , mx) = with-norm (zero-or-pos u)
      where
      with-norm : (u ≡ (0ℚ , 0ℚ)) ⊎ 0ℚ < norm² u → EdgeWitness Z x
      with-norm (inj₁ e) = ⊥-elim (Q.<-irrefl (trans (cong (λ v → dot v a) e) (trans (dot0 a) (trans (sym (dot0 x)) (cong (λ v → dot v x) (sym e))))) (su a a∈))
      with-norm (inj₂ 0<N) = branch (any? (λ z → ¬? (z ≟ₚ a) ×? (dot u z Q.≟ dot u a)) Z)
        where
        branch : Dec (Any (λ z → (¬ z ≡ a) × dot u z ≡ dot u a) Z) → EdgeWitness Z x
        branch (yes any) with find any
        ... | z , z∈ , z≢a , eq = caseA u a z 0<N z≢a eq mx (su a a∈) a∈ z∈
        branch (no ¬any) = caseB u a 0<N a∈ strict (su a a∈) nc
          where
          strict : ∀ {z} → z ∈ Z → ¬ z ≡ a → dot u z < dot u a
          strict {z} z∈ z≢a with Q.<-cmp (dot u z) (dot u a)
          ... | tri< lt _ _ = lt
          ... | tri≈ _ eq _ = ⊥-elim (¬any (at z∈ (z≢a , eq)))
          ... | tri> _ _ gt = ⊥-elim (Q.≤⇒≯ (mx z∈) gt)
