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
module Arithmetic.PEStest where

open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.CauchySchwarz using (square-zero)
open import Arithmetic.EuclidLength using (norm²; dot)
open import Arithmetic.EuclidNewton using (square-nonneg)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.ProjectionChain using (cross)
open import Arithmetic.Segment using (_≟ₚ_; diff≡0⇒≡; norm²-nonneg)
open import Arithmetic.Separation using (sep)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; filter)
open import Data.List.Membership.Propositional using (_∈_; find; lose)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?)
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

  cross0l : ∀ a w → cross (diff a a) w ≡ 0ℚ
  cross0l (a₁ , a₂) (w₁ , w₂) = go a₁ a₂ w₁ w₂
    where
    go : ∀ a₁ a₂ w₁ w₂ → (a₁ - a₁) * w₂ - (a₂ - a₂) * w₁ ≡ 0ℚ
    go = solve-∀

  -- All of Z lies between the rays a→m₁ and a→m₂, which are on the negative side of u, and x on the positive
  -- side. Then x is strictly outside one of the two edges.
  unique-max : ∀ {Z x} u a w₁ w₂ m₁ m₂ → w₁ ≡ diff m₁ a → w₂ ≡ diff m₂ a → a ∈ Z → m₁ ∈ Z → m₂ ∈ Z →
    dot u w₁ < 0ℚ → dot u w₂ < 0ℚ → 0ℚ < dot u (diff x a) →
    (∀ {z} → z ∈ Z → 0ℚ ≤ cross w₁ (diff z a)) → (∀ {z} → z ∈ Z → 0ℚ ≤ cross (diff z a) w₂) →
    NonCollinear Z → EdgeWitness Z x
  unique-max {Z} {x} u a _ _ m₁ m₂ refl refl a∈ m₁∈ m₂∈ n₁ n₂ px above₁ below₂ (p , q , r , p∈ , q∈ , r∈ , nc) =
    first (Q.<-cmp (orient a m₁ x) 0ℚ) (Q.<-cmp (orient m₂ a x) 0ℚ)
    where
    w₁ w₂ X : Point
    w₁ = diff m₁ a
    w₂ = diff m₂ a
    X = diff x a

    edge₂ : ∀ {z} → z ∈ Z → 0ℚ ≤ orient m₂ a z
    edge₂ {z} z∈ = subst (0ℚ ≤_) (sym (orient-flip a m₂ z)) (below₂ z∈)

    nonpos : 0ℚ ≤ cross w₁ X → 0ℚ ≤ cross X w₂ → cross w₁ w₂ * dot u X ≤ 0ℚ
    nonpos h k = subst (_≤ 0ℚ) (sym (plu u w₁ X w₂)) (nonpos+nonpos (nonneg*neg h n₂) (nonneg*neg k n₁))

    -- If the two rays are parallel, all of Z is on the line of the first.
    flat : cross w₁ w₂ ≡ 0ℚ → ∀ {z} → z ∈ Z → cross w₁ (diff z a) ≡ 0ℚ
    flat e {z} z∈ = zero-of-mul n₂ (Q.≤-antisym (nonneg*neg (above₁ z∈) n₂) lower)
      where
      P = diff z a
      total : cross w₁ P * dot u w₂ + cross P w₂ * dot u w₁ ≡ 0ℚ
      total = trans (sym (plu u w₁ P w₂)) (trans (cong (_* dot u P) e) (Q.*-zeroˡ (dot u P)))
      lower : 0ℚ ≤ cross w₁ P * dot u w₂
      lower = Q.≤-trans (Q.≤-reflexive (sym total))
        (Q.≤-trans (Q.+-monoʳ-≤ (cross w₁ P * dot u w₂) (nonneg*neg (below₂ z∈) n₁))
          (Q.≤-reflexive (Q.+-identityʳ (cross w₁ P * dot u w₂))))

    collinear : cross w₁ w₂ ≡ 0ℚ → orient p q r ≡ 0ℚ
    collinear e = trans (orient-decomp a p q r)
      (cong₂ _+_ (pair p∈ q∈) (cong₂ _+_ (pair q∈ r∈) (pair r∈ p∈)))
      where
      pair : ∀ {y z} → y ∈ Z → z ∈ Z → cross (diff y a) (diff z a) ≡ 0ℚ
      pair {y} {z} y∈ z∈ = zero-of-mul n₁ (sym (trans
        (sym (trans (cong (_* dot u (diff y a)) (flat e z∈)) (Q.*-zeroˡ (dot u (diff y a)))))
        (trans (plu u w₁ (diff y a) (diff z a))
          (trans (cong (λ t → t * dot u (diff z a) + cross (diff y a) (diff z a) * dot u w₁) (flat e y∈))
            (trans (cong (_+ cross (diff y a) (diff z a) * dot u w₁) (Q.*-zeroˡ (dot u (diff z a))))
              (Q.+-identityˡ (cross (diff y a) (diff z a) * dot u w₁)))))))

    turn : 0ℚ < cross w₁ w₂
    turn with Q.<-cmp 0ℚ (cross w₁ w₂)
    ... | tri< lt _ _ = lt
    ... | tri≈ _ e _ = ⊥-elim (nc (collinear (sym e)))
    ... | tri> _ _ gt = ⊥-elim (Q.≤⇒≯ (below₂ m₁∈) gt)

    first : Tri (orient a m₁ x < 0ℚ) (orient a m₁ x ≡ 0ℚ) (orient a m₁ x > 0ℚ) →
      Tri (orient m₂ a x < 0ℚ) (orient m₂ a x ≡ 0ℚ) (orient m₂ a x > 0ℚ) → EdgeWitness Z x
    first (tri< out _ _) _ = a , m₁ , a∈ , m₁∈ , above₁ , out
    first _ (tri< out _ _) = m₂ , a , m₂∈ , a∈ , edge₂ , out
    first (tri≈ ¬lt _ _) (tri≈ ¬lt′ _ _) = ⊥-elim (inside ¬lt ¬lt′)
      where
      inside : ¬ orient a m₁ x < 0ℚ → ¬ orient m₂ a x < 0ℚ → ⊥
      inside h k = Q.≤⇒≯ (nonpos (Q.≮⇒≥ h) (subst (0ℚ ≤_) (orient-flip a m₂ x) (Q.≮⇒≥ k))) (pos*pos turn px)
    first (tri≈ ¬lt _ _) (tri> ¬lt′ _ _) =
      ⊥-elim (Q.≤⇒≯ (nonpos (Q.≮⇒≥ ¬lt) (subst (0ℚ ≤_) (orient-flip a m₂ x) (Q.≮⇒≥ ¬lt′))) (pos*pos turn px))
    first (tri> ¬lt _ _) (tri≈ ¬lt′ _ _) =
      ⊥-elim (Q.≤⇒≯ (nonpos (Q.≮⇒≥ ¬lt) (subst (0ℚ ≤_) (orient-flip a m₂ x) (Q.≮⇒≥ ¬lt′))) (pos*pos turn px))
    first (tri> ¬lt _ _) (tri> ¬lt′ _ _) =
      ⊥-elim (Q.≤⇒≯ (nonpos (Q.≮⇒≥ ¬lt) (subst (0ℚ ≤_) (orient-flip a m₂ x) (Q.≮⇒≥ ¬lt′))) (pos*pos turn px))

  norm²-pos : ∀ u {p x} → dot u p < dot u x → 0ℚ < norm² u
  norm²-pos (u₁ , u₂) {p} {x} lt with Q.<-cmp 0ℚ (u₁ * u₁ + u₂ * u₂)
  ... | tri< pos _ _ = pos
  ... | tri≈ _ e _ = ⊥-elim (Q.<-irrefl (trans (vanish p) (sym (vanish x))) lt)
    where
    zero : ∀ s t → s * s + t * t ≡ 0ℚ → s ≡ 0ℚ
    zero s t h = square-zero s (Q.≤-antisym
      (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (s * s))))
        (Q.≤-trans (Q.+-monoʳ-≤ (s * s) (square-nonneg t)) (Q.≤-reflexive h)))
      (square-nonneg s))
    vanish : ∀ z → dot (u₁ , u₂) z ≡ 0ℚ
    vanish z = trans (cong₂ (λ s t → dot (s , t) z) (zero u₁ u₂ (sym e)) (zero u₂ u₁ (trans (Q.+-comm (u₂ * u₂) (u₁ * u₁)) (sym e))))
      (dot0 z)
  ... | tri> _ _ neg = ⊥-elim (Q.≤⇒≯ (norm²-nonneg (u₁ , u₂)) neg)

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

    m₁ m₂ : Point
    m₁ = proj₁ sel₁
    m₂ = proj₁ sel₂
    m₁L : m₁ ∈ L
    m₁L = proj₁ (proj₂ sel₁)
    m₂L : m₂ ∈ L
    m₂L = proj₁ (proj₂ sel₂)

    -- extend to all of Z (the point a gives the zero vector).
    -- The case split is on an argument, so that Agda does not evaluate m₁ and m₂.
    e₁ : ∀ {z} → z ∈ Z → Dec (z ≡ a) → R m₁ z
    e₁ z∈ (no z≢a) = proj₂ (proj₂ sel₁) (e∈L z∈ z≢a)
    e₁ z∈ (yes e) = subst (R m₁) (sym e) (Q.≤-reflexive (sym (cross0r (diff m₁ a) a)))

    e₂ : ∀ {z} → z ∈ Z → Dec (z ≡ a) → R z m₂
    e₂ z∈ (no z≢a) = proj₂ (proj₂ sel₂) (e∈L z∈ z≢a)
    e₂ z∈ (yes e) = subst (λ y → R y m₂) (sym e) (Q.≤-reflexive (sym (cross0l a (diff m₂ a))))

    ext₁ : ∀ {z} → z ∈ Z → R m₁ z
    ext₁ {z} z∈ = e₁ z∈ (z ≟ₚ a)

    ext₂ : ∀ {z} → z ∈ Z → R z m₂
    ext₂ {z} z∈ = e₂ z∈ (z ≟ₚ a)

    w₁ w₂ : Point
    w₁ = diff m₁ a
    w₂ = diff m₂ a

    m₁∈ : m₁ ∈ Z
    m₁∈ = proj₁ (∈-filter⁻ P? m₁L)
    m₂∈ : m₂ ∈ Z
    m₂∈ = proj₁ (∈-filter⁻ P? m₂L)

    result : EdgeWitness Z x
    result = unique-max {Z} {x} u a w₁ w₂ m₁ m₂ refl refl a∈ m₁∈ m₂∈ (neg-u m₁L) (neg-u m₂L) pos-u ext₁ ext₂ nc

-- The theorem.
edge-separation : ∀ {Z x} → NonCollinear Z → ¬ InHull Z x → EdgeWitness Z x
edge-separation {Z} {x} nc@(p , _ , _ , p∈ , _) x∉ = from-functional (sep Z x x∉)
  where
  from-functional : (Σ Point λ u → ∀ z → z ∈ Z → dot u z < dot u x) → EdgeWitness Z x
  from-functional (u , below) = from-max (select (λ y z → dot u z ≤ dot u y)
      (λ y z → Q.≤-total (dot u z) (dot u y)) p∈ (λ _ _ _ h k → Q.≤-trans k h))
    where
    0<N : 0ℚ < norm² u
    0<N = norm²-pos u (below p p∈)

    from-max : (Σ Point λ a → a ∈ Z × (∀ {z} → z ∈ Z → dot u z ≤ dot u a)) → EdgeWitness Z x
    from-max (a , a∈ , bound) = split (any? (λ z → ¬? (z ≟ₚ a) ×? (dot u z Q.≟ dot u a)) Z)
      where
      split : Dec (Any (λ z → ¬ z ≡ a × dot u z ≡ dot u a) Z) → EdgeWitness Z x
      split (yes another) =
        let z , z∈ , z≢a , eq = find another
        in caseA u a z 0<N z≢a eq bound (below a a∈) a∈ z∈
      split (no none) = caseB u a 0<N a∈ strict (below a a∈) nc
        where
        strict : ∀ {z} → z ∈ Z → ¬ z ≡ a → dot u z < dot u a
        strict {z} z∈ z≢a with Q.<-cmp (dot u z) (dot u a)
        ... | tri< lt _ _ = lt
        ... | tri≈ _ eq _ = ⊥-elim (none (lose z∈ (z≢a , eq)))
        ... | tri> _ _ gt = ⊥-elim (Q.≤⇒≯ (bound z∈) gt)
