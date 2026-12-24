{-# OPTIONS --safe --without-K #-}
-- The directional-width price of a finite list of rational points:
--
--   wDir D A = Σ_{(u,c) ∈ D} c · (h_A(u) + h_A(−u)),   c ≥ 0,
--
-- where h_A(u) = max_{x∈A} ⟨u,x⟩ is the support value of conv A and D is a finite list
-- of (direction, weight) pairs. This is a discrete mean width: Σ c·(width of conv A in
-- direction u). It is NOT the Euclidean perimeter. The Euclidean perimeter is the
-- Cauchy formula  per K = ∫₀^π width_K(θ) dθ  (Schneider, Convex Bodies: The
-- Brunn–Minkowski Theory, §5.3, Cauchy surface-area formula); wDir replaces the
-- integral by a finite weighted sum, and equals the perimeter only for a special D.
--
-- Every law of `Arithmetic.ListPrice.ListPrice` holds for wDir for every D with
-- nonnegative weights, with no integral. Each law is the pointwise law of
-- `Arithmetic.SupportFunction` (support-mono, support-sub) summed with weights c ≥ 0;
-- hull invariance is `Arithmetic.HullHalfPlane.hull-halfplane`. The carrier is ℚ, the
-- carrier of the hull and support machinery.
module Arithmetic.DirectionalWidth where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.HullHalfPlane using (hull-halfplane)
open import Arithmetic.OrderedGroup using (ℚ-group)
open import Arithmetic.ListPrice ℚ-group using (ListPrice)
open import Arithmetic.PlanarHull using (InHull; hull-point; hull-empty)
open import Arithmetic.SupportFunction using (dot; IsMax; ismax; max-exists; support-union; support-mono; support-sub)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; -_; _≤_; _⊔_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Total support value

-- h_A(u), with the value 0 on the empty list (never used by the laws).
supp : Point → List Point → ℚ
supp u [] = 0ℚ
supp u (x ∷ A) = proj₁ (max-exists u x A)

-- The support value of a list with a member is its maximum.
maxOf : ∀ u {A x} → x ∈ A → IsMax u A (supp u A)
maxOf u {[]} ()
maxOf u {y ∷ A} _ = proj₂ (max-exists u y A)

IsMax-unique : ∀ {u A a b} → IsMax u A a → IsMax u A b → a ≡ b
IsMax-unique Ma Mb = Q.≤-antisym (support-mono Ma Mb (λ p → p)) (support-mono Mb Ma (λ p → p))

supp-IsMax : ∀ {u A a x} → x ∈ A → IsMax u A a → supp u A ≡ a
supp-IsMax x∈A M = IsMax-unique (maxOf _ x∈A) M

neg : Point → Point
neg (a , b) = - a , - b

-- Width of conv A in direction u.
wid : Point → List Point → ℚ
wid u A = supp u A + supp (neg u) A

------------------------------------------------------------------------
-- Pointwise laws of the width

wid-point : ∀ u x → wid u (x ∷ []) ≡ 0ℚ
wid-point u x = trans (cong₂ _+_ (supp-IsMax (here refl) (single u x)) (supp-IsMax (here refl) (single (neg u) x))) (go u x)
  where
  single : ∀ u x → IsMax u (x ∷ []) (dot u x)
  single u x = ismax (x , here refl , refl) (λ { (here refl) → Q.≤-refl })
  go : ∀ u x → dot u x + dot (neg u) x ≡ 0ℚ
  go (u₁ , u₂) (x₁ , x₂) = go′ u₁ u₂ x₁ x₂
    where
    go′ : ∀ a b c d → a * c + b * d + (- a * c + - b * d) ≡ 0ℚ
    go′ = solve-∀

supp-mono : ∀ u {A B x} → x ∈ A → (∀ {p} → p ∈ A → p ∈ B) → supp u A ≤ supp u B
supp-mono u {x = x} x∈A AB = support-mono (maxOf u x∈A) (maxOf u (AB x∈A)) AB

wid-mono : ∀ u {A B x} → x ∈ A → (∀ {p} → p ∈ A → p ∈ B) → wid u A ≤ wid u B
wid-mono u x∈A AB = Q.+-mono-≤ (supp-mono u x∈A AB) (supp-mono (neg u) x∈A AB)

supp-++ : ∀ u {A B x y} → x ∈ A → y ∈ B → supp u (A ++ B) ≡ supp u A ⊔ supp u B
supp-++ u {A} x∈A y∈B = supp-IsMax (∈-++⁺ˡ x∈A) (support-union (maxOf u x∈A) (maxOf u y∈B))

private
  rearr : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
  rearr = solve-∀

-- Transport an inequality along equations on both sides.
≤-cast : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x′ ≤ y′ → x ≤ y
≤-cast refl refl h = h

wid-sub : ∀ u {A B I x} → x ∈ I → (∀ {y} → y ∈ I → y ∈ A) → (∀ {y} → y ∈ I → y ∈ B) →
  wid u (A ++ B) + wid u I ≤ wid u A + wid u B
wid-sub u {A} {B} {I} x∈I IA IB = ≤-cast eqL (rearr (supp u A) (supp (neg u) A) (supp u B) (supp (neg u) B)) (Q.+-mono-≤ (sup u) (sup (neg u)))
  where
  xA = IA x∈I
  xB = IB x∈I
  sup : ∀ v → (supp v A ⊔ supp v B) + supp v I ≤ supp v A + supp v B
  sup v = support-sub (maxOf v xA) (maxOf v xB) (maxOf v x∈I) IA IB
  eqL : wid u (A ++ B) + wid u I ≡ ((supp u A ⊔ supp u B) + supp u I) + ((supp (neg u) A ⊔ supp (neg u) B) + supp (neg u) I)
  eqL = trans (cong₂ (λ a b → (a + b) + wid u I) (supp-++ u xA xB) (supp-++ (neg u) xA xB))
              (rearr (supp u A ⊔ supp u B) (supp (neg u) A ⊔ supp (neg u) B) (supp u I) (supp (neg u) I))

-- Hull invariance: a list member lying in conv B has support value at most h_B.
supp-hull : ∀ u {A B x} → x ∈ A → (∀ {y} → y ∈ A → InHull B y) → supp u A ≤ supp u B
supp-hull u {A} {[]} x∈A h = ⊥-elim (hull-empty (h x∈A))
supp-hull u {A} {y ∷ B} x∈A h with IsMax.attained (maxOf u x∈A)
... | p , p∈A , e = subst (_≤ supp u (y ∷ B)) e
  (hull-halfplane u (supp u (y ∷ B)) (IsMax.bound (maxOf u (here refl))) (h p∈A))

wid-hull : ∀ u {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) → wid u A ≡ wid u B
wid-hull u {[]} {[]} _ _ = refl
wid-hull u {[]} {y ∷ B} _ BA = ⊥-elim (hull-empty (BA (hull-point (here refl))))
wid-hull u {x ∷ A} {[]} AB _ = ⊥-elim (hull-empty (AB (hull-point (here refl))))
wid-hull u {x ∷ A} {y ∷ B} AB BA = cong₂ _+_ (one u) (one (neg u))
  where
  one : ∀ v → supp v (x ∷ A) ≡ supp v (y ∷ B)
  one v = Q.≤-antisym (supp-hull v (here refl) (λ m → AB (hull-point m))) (supp-hull v (here refl) (λ m → BA (hull-point m)))

------------------------------------------------------------------------
-- Weighted sum over a finite list of directions

Weights : Set
Weights = List (Point × ℚ)

NonNeg : Weights → Set
NonNeg = All (λ d → 0ℚ ≤ proj₂ d)

wDir : Weights → List Point → ℚ
wDir [] A = 0ℚ
wDir ((u , c) ∷ D) A = c * wid u A + wDir D A

private
  nn : ∀ {c} → 0ℚ ≤ c → ∀ {x y} → x ≤ y → c * x ≤ c * y
  nn {c} 0≤c = Q.*-monoˡ-≤-nonNeg c {{nonNegative 0≤c}}

  split : ∀ a b c → a * (b + c) ≡ a * b + a * c
  split = solve-∀

wDir-hull : ∀ D {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) → wDir D A ≡ wDir D B
wDir-hull [] _ _ = refl
wDir-hull ((u , c) ∷ D) AB BA = cong₂ _+_ (cong (c *_) (wid-hull u AB BA)) (wDir-hull D AB BA)

wDir-point : ∀ D x → wDir D (x ∷ []) ≡ 0ℚ
wDir-point [] x = refl
wDir-point ((u , c) ∷ D) x = trans (cong₂ _+_ (trans (cong (c *_) (wid-point u x)) (Q.*-zeroʳ c)) (wDir-point D x)) (Q.+-identityˡ 0ℚ)

wDir-mono : ∀ {D} → NonNeg D → ∀ {A B x} → x ∈ A → (∀ {p} → p ∈ A → p ∈ B) → wDir D A ≤ wDir D B
wDir-mono [] x∈A AB = Q.≤-refl
wDir-mono {(u , c) ∷ D} (0≤c ∷ nd) x∈A AB = Q.+-mono-≤ (nn 0≤c (wid-mono u x∈A AB)) (wDir-mono nd x∈A AB)

wDir-[] : ∀ D → wDir D [] ≡ 0ℚ
wDir-[] [] = refl
wDir-[] ((u , c) ∷ D) = trans (cong₂ _+_ (trans (cong (c *_) (Q.+-identityˡ 0ℚ)) (Q.*-zeroʳ c)) (wDir-[] D)) (Q.+-identityˡ 0ℚ)

wDir-sub : ∀ {D} → NonNeg D → ∀ {A B I x} → x ∈ I → (∀ {y} → y ∈ I → y ∈ A) → (∀ {y} → y ∈ I → y ∈ B) →
  wDir D (A ++ B) + wDir D I ≤ wDir D A + wDir D B
wDir-sub [] x∈I IA IB = Q.≤-refl
wDir-sub {(u , c) ∷ D} (0≤c ∷ nd) {A} {B} {I} x∈I IA IB =
  ≤-cast (rearr (c * wid u (A ++ B)) (wDir D (A ++ B)) (c * wid u I) (wDir D I)) (rearr (c * wid u A) (wDir D A) (c * wid u B) (wDir D B)) (Q.+-mono-≤ head (wDir-sub nd x∈I IA IB))
  where
  head : c * wid u (A ++ B) + c * wid u I ≤ c * wid u A + c * wid u B
  head = ≤-cast (sym (split c _ _)) (sym (split c _ _)) (nn 0≤c (wid-sub u x∈I IA IB))

------------------------------------------------------------------------
-- The ListPrice

module _ (D : Weights) (nd : NonNeg D) where
  import Arithmetic.ListPriceFromStep ℚ-group as FS

  wDir-add : ∀ x A → wDir D A ≤ wDir D (x ∷ A)
  wDir-add x [] = Q.≤-reflexive (trans (wDir-[] D) (sym (wDir-point D x)))
  wDir-add x (y ∷ A) = wDir-mono nd (here refl) there

  wDir-ListPrice : ListPrice (wDir D)
  wDir-ListPrice = FS.step-ListPrice (wDir D) (λ {A} {B} → wDir-hull D {A} {B}) (wDir-point D) wDir-add
    (λ x∈I I⊆AB _ → wDir-sub nd x∈I (λ m → proj₁ (I⊆AB m)) (λ m → proj₂ (I⊆AB m)))
