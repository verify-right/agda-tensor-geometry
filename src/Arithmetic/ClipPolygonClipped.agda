{-# OPTIONS --safe --without-K #-}
-- The clipped walk of a sorted polygon rotation is a rotation of a polygon.
--
-- Let T be the `t-ordered-rotation` of a polygon P in direction u
-- (Arithmetic.ClipRotateSorted) and X a cut of its walk D ++ U
-- (Arithmetic.ClipDecomp). The clipped walk of Arithmetic.ClipPerimeter is
--
--     clipped X = D₁ ++ t·ed ∷ ch ∷ (1−s)·ed′ ∷ U₃ ,    ch = Σ run X.
--
-- Theorem `clipped-polygon`. There are a polygon Q and lists c, d with
-- edges Q ≡ c ++ d and dropZero (clipped X) ≡ d ++ c.
--
-- Proof. The exit edge ed lies in D and the entry edge ed′ in U, because
-- ⟨u,ed⟩ < 0 < ⟨u,ed′⟩ (`cut-blocks`). So D′ = D₁ ++ t·ed ∷ [] is a scaled
-- prefix of D and U′ = (1−s)·ed′ ∷ U₃ a scaled suffix of U. Scaling by a
-- nonnegative number keeps `Sorted`, `DOrd` and `UOrd`. The chord follows D′ and
-- precedes U′ (Arithmetic.ClipChordRotated). Apply Arithmetic.ClipPolygonize.
--
-- Theorem `clipped-hull-polygon`. The vertices of the clipped walk and of Q span
-- the same convex hull (Arithmetic.PolygonRotate.normalise-hull and its converse).
module Arithmetic.ClipPolygonClipped where

open import Arithmetic.ClipArcsArith using (PA)
open import Arithmetic.ClipChordPosition using (along; chord-perp; cut-norm-pos)
open import Arithmetic.ClipChordRotated using (rotated-chord-side; rotated-chord-position)
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipExit using (dot-add)
open import Arithmetic.ClipPerimeter using (run; clipped; clipped-sum)
open import Arithmetic.ClipPolygonize using (polygonize)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted as CRS using (TOrderedRotation; SortedRotation)
open CRS.Arith using (nn*; np*; pn*)
open import Arithmetic.ClipWalk using (start∈)
open import Arithmetic.ConvexCalculus
open import Arithmetic.PolygonRotate using (normalise-hull; normalise-hull⁻)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm)
open import Arithmetic.ProjectionChain using (vertices)
open import Arithmetic.ClipZeroOrder using (vd; UOrd; DOrd; ZeroOrder)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; vecSum; closed; dot; cross; Sorted)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as AP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; positive; negative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (Conv; conv-mono)

------------------------------------------------------------------------
-- Scaling an edge by a nonnegative factor

private
  dot-scale : ∀ u k e → dot u (scale k e) ≡ k * dot u e
  dot-scale (u₁ , u₂) k (e₁ , e₂) = lem u₁ u₂ k e₁ e₂
    where
    lem : ∀ u₁ u₂ k e₁ e₂ → u₁ * (k * e₁) + u₂ * (k * e₂) ≡ k * (u₁ * e₁ + u₂ * e₂)
    lem = solve-∀

  vd-scale : ∀ u k e → vd u (scale k e) ≡ k * vd u e
  vd-scale (u₁ , u₂) k (e₁ , e₂) = lem u₁ u₂ k e₁ e₂
    where
    lem : ∀ u₁ u₂ k e₁ e₂ → u₂ * (k * e₁) - u₁ * (k * e₂) ≡ k * (u₂ * e₁ - u₁ * e₂)
    lem = solve-∀

  cross-scale-r : ∀ x k e → cross x (scale k e) ≡ k * cross x e
  cross-scale-r (x₁ , x₂) k (e₁ , e₂) = lem x₁ x₂ k e₁ e₂
    where
    lem : ∀ x₁ x₂ k e₁ e₂ → x₁ * (k * e₂) - x₂ * (k * e₁) ≡ k * (x₁ * e₂ - x₂ * e₁)
    lem = solve-∀

  cross-scale-l : ∀ k e y → cross (scale k e) y ≡ k * cross e y
  cross-scale-l k (e₁ , e₂) (y₁ , y₂) = lem k e₁ e₂ y₁ y₂
    where
    lem : ∀ k e₁ e₂ y₁ y₂ → (k * e₁) * y₂ - (k * e₂) * y₁ ≡ k * (e₁ * y₂ - e₂ * y₁)
    lem = solve-∀

  factors⁻ : ∀ {k w} → 0ℚ ≤ k → k * w < 0ℚ → 0ℚ < k × w < 0ℚ
  factors⁻ {k} {w} 0≤k h with Q.<-cmp 0ℚ k
  ... | tri≈ _ eq _ = ⊥-elim (Q.<-irrefl refl (subst (_< 0ℚ) (trans (cong (_* w) (sym eq)) (Q.*-zeroˡ w)) h))
  ... | tri> _ _ k<0 = ⊥-elim (Q.≤⇒≯ 0≤k k<0)
  ... | tri< 0<k _ _ with Q.<-cmp w 0ℚ
  ...   | tri< w<0 _ _ = 0<k , w<0
  ...   | tri≈ _ eq _ = ⊥-elim (Q.<-irrefl refl (subst (_< 0ℚ) (trans (cong (k *_) eq) (Q.*-zeroʳ k)) h))
  ...   | tri> _ _ 0<w = ⊥-elim (Q.≤⇒≯ (nn* (Q.<⇒≤ 0<k) (Q.<⇒≤ 0<w)) h)

  factors⁺ : ∀ {k w} → 0ℚ ≤ k → 0ℚ < k * w → 0ℚ < k × 0ℚ < w
  factors⁺ {k} {w} 0≤k h with Q.<-cmp 0ℚ k
  ... | tri≈ _ eq _ = ⊥-elim (Q.<-irrefl refl (subst (0ℚ <_) (trans (cong (_* w) (sym eq)) (Q.*-zeroˡ w)) h))
  ... | tri> _ _ k<0 = ⊥-elim (Q.≤⇒≯ 0≤k k<0)
  ... | tri< 0<k _ _ with Q.<-cmp 0ℚ w
  ...   | tri< 0<w _ _ = 0<k , 0<w
  ...   | tri≈ _ eq _ = ⊥-elim (Q.<-irrefl refl (subst (0ℚ <_) (trans (cong (k *_) (sym eq)) (Q.*-zeroʳ k)) h))
  ...   | tri> _ _ w<0 = ⊥-elim (Q.≤⇒≯ (Q.<⇒≤ h) (Q.negative⁻¹ (k * w) {{Q.pos*neg⇒neg k {{positive 0<k}} w {{negative w<0}}}}))

  -- k > 0 and k·a = 0 give a = 0.
  pos-zero : ∀ {k a} → 0ℚ < k → k * a ≡ 0ℚ → a ≡ 0ℚ
  pos-zero {k} {a} 0<k h with Q.<-cmp a 0ℚ
  ... | tri≈ _ eq _ = eq
  ... | tri< a<0 _ _ = ⊥-elim (Q.<-irrefl h (Q.negative⁻¹ (k * a) {{Q.pos*neg⇒neg k {{positive 0<k}} a {{negative a<0}}}}))
  ... | tri> _ _ 0<a = ⊥-elim (Q.<-irrefl (sym h) (Q.positive⁻¹ (k * a) {{Q.pos*pos⇒pos k {{positive 0<k}} a {{positive 0<a}}}}))

  sorted-scale-r : ∀ {k} x e → 0ℚ ≤ k → Sorted x e → Sorted x (scale k e)
  sorted-scale-r {k} x e 0≤k s = subst (0ℚ ≤_) (sym (cross-scale-r x k e)) (nn* 0≤k s)

  sorted-scale-l : ∀ {k} e y → 0ℚ ≤ k → Sorted e y → Sorted (scale k e) y
  sorted-scale-l {k} e y 0≤k s = subst (0ℚ ≤_) (sym (cross-scale-l k e y)) (nn* 0≤k s)

  dord-scale : ∀ {u x e k} → 0ℚ ≤ k → DOrd u x e → DOrd u x (scale k e)
  dord-scale {u} {x} {e} {k} 0≤k d dx dy vx vy with factors⁻ 0≤k (subst (_< 0ℚ) (vd-scale u k e) vy)
  ... | 0<k , ve<0 = d dx (pos-zero 0<k (trans (sym (dot-scale u k e)) dy)) vx ve<0

  uord-scale : ∀ {u e y k} → 0ℚ ≤ k → UOrd u e y → UOrd u (scale k e) y
  uord-scale {u} {e} {y} {k} 0≤k d dx dy vx vy with factors⁻ 0≤k (subst (_< 0ℚ) (vd-scale u k e) vx)
  ... | 0<k , ve<0 = d (pos-zero 0<k (trans (sym (dot-scale u k e)) dx)) dy ve<0 vy

  fall-scale : ∀ {u e k} → 0ℚ ≤ k → dot u e ≤ 0ℚ → dot u (scale k e) ≤ 0ℚ
  fall-scale {u} {e} {k} 0≤k h = subst (_≤ 0ℚ) (sym (dot-scale u k e)) (np* 0≤k h)

  rise-scale : ∀ {u e k} → 0ℚ ≤ k → 0ℚ ≤ dot u e → 0ℚ ≤ dot u (scale k e)
  rise-scale {u} {e} {k} 0≤k h = subst (0ℚ ≤_) (sym (dot-scale u k e)) (nn* 0≤k h)

  0≤1-s : ∀ {s} → s ≤ 1ℚ → 0ℚ ≤ 1ℚ - s
  0≤1-s {s} h = subst (_≤ 1ℚ - s) (Q.+-inverseʳ s) (Q.+-monoˡ-≤ (- s) h)

  -- Splitting of lists of pairs.
  ap-cat : ∀ {R : Vec → Vec → Set} xs ys → AllPairs R (xs ++ ys) →
    AllPairs R xs × AllPairs R ys × All (λ x → All (R x) ys) xs
  ap-cat [] ys h = [] , h , []
  ap-cat (x ∷ xs) ys (px ∷ h) with ap-cat xs ys h
  ... | a , b , c = All.++⁻ˡ xs px ∷ a , b , All.++⁻ʳ xs px ∷ c

  step⁻ : ∀ a b c → a + b < c → c ≤ a → b < 0ℚ
  step⁻ a b c h k with Q.<-cmp b 0ℚ
  ... | tri< b<0 _ _ = b<0
  ... | tri≈ _ eq _ = ⊥-elim (Q.<-irrefl refl (Q.≤-<-trans (Q.≤-trans k (a≤a+b (Q.≤-reflexive (sym eq)))) h))
    where
    a≤a+b : 0ℚ ≤ b → a ≤ a + b
    a≤a+b 0≤b = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a))) (Q.+-monoʳ-≤ a 0≤b)
  ... | tri> _ _ 0<b = ⊥-elim (Q.<-irrefl refl (Q.≤-<-trans (Q.≤-trans k (a≤a+b (Q.<⇒≤ 0<b))) h))
    where
    a≤a+b : 0ℚ ≤ b → a ≤ a + b
    a≤a+b 0≤b = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a))) (Q.+-monoʳ-≤ a 0≤b)

  step⁺ : ∀ a b c → a < c → c ≤ a + b → 0ℚ < b
  step⁺ a b c h k with Q.<-cmp 0ℚ b
  ... | tri< 0<b _ _ = 0<b
  ... | tri≈ _ eq _ = ⊥-elim (Q.<-irrefl refl (Q.≤-<-trans (Q.≤-trans k (a+b≤a (Q.≤-reflexive (sym eq)))) h))
    where
    a+b≤a : b ≤ 0ℚ → a + b ≤ a
    a+b≤a b≤0 = Q.≤-trans (Q.+-monoʳ-≤ a b≤0) (Q.≤-reflexive (Q.+-identityʳ a))
  ... | tri> _ _ b<0 = ⊥-elim (Q.<-irrefl refl (Q.≤-<-trans (Q.≤-trans k (a+b≤a (Q.<⇒≤ b<0))) h))
    where
    a+b≤a : b ≤ 0ℚ → a + b ≤ a
    a+b≤a b≤0 = Q.≤-trans (Q.+-monoʳ-≤ a b≤0) (Q.≤-reflexive (Q.+-identityʳ a))

  vecSum≡sumV : ∀ E → vecSum E ≡ sumV E
  vecSum≡sumV [] = refl
  vecSum≡sumV (e ∷ es) = cong (add e) (vecSum≡sumV es)

  add-comm′ : ∀ v w → add v w ≡ add w v
  add-comm′ (a , b) (c , d) = cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d)

  -- The walk of a rotation is closed.
  closed-rot : ∀ {P u} (R : Rotation P u) → sumV (Rotation.D R ++ Rotation.U R) ≡ (0ℚ , 0ℚ)
  closed-rot {P} R = trans (cong sumV (sym (Rotation.rot R)))
    (trans (sumV-++ (Rotation.d R) (Rotation.c R))
      (trans (add-comm′ (sumV (Rotation.d R)) (sumV (Rotation.c R)))
        (trans (sym (sumV-++ (Rotation.c R) (Rotation.d R)))
          (trans (cong sumV (sym (Rotation.split R)))
            (trans (sym (vecSum≡sumV (edges P))) (closed P))))))

------------------------------------------------------------------------
-- The exit edge lies in D and the entry edge in U

module _ {u : Vec} {c p₀ D U} (X : Cut u c p₀ D U)
  (fall : All (λ e → dot u e ≤ 0ℚ) D) (rise : All (λ e → 0ℚ ≤ dot u e) U) where
  open Cut X

  private
    d<0 : dot u ed < 0ℚ
    d<0 = step⁻ (dot u q) (dot u ed) c
      (subst (_< c) (dot-add u q ed) (mid-out (start∈ (add q ed) (D₃ ++ U₁)))) q-in

    0<d′ : 0ℚ < dot u ed′
    0<d′ = step⁺ (dot u r) (dot u ed′) c r-out (subst (c ≤_) (dot-add u r ed′) r-in)

    head≤ : ∀ {e es} → All (λ x → dot u x ≤ 0ℚ) (e ∷ es) → dot u e ≤ 0ℚ
    head≤ (h ∷ _) = h
    head≥ : ∀ {e es} → All (λ x → 0ℚ ≤ dot u x) (e ∷ es) → 0ℚ ≤ dot u e
    head≥ (h ∷ _) = h
    tail≤ : ∀ {e es} → All (λ x → dot u x ≤ 0ℚ) (e ∷ es) → All (λ x → dot u x ≤ 0ℚ) es
    tail≤ (_ ∷ t) = t

  open import Arithmetic.ClipChordSide using (split-at)

  -- Theorem. D = D₁ ++ ed ∷ D₃′ and U = U₀ ++ ed′ ∷ U₃.
  cut-blocks : ∃ λ D₃′ → ∃ λ U₀ → D ≡ D₁ ++ ed ∷ D₃′ × U ≡ U₀ ++ ed′ ∷ U₃
  cut-blocks = case₁ (split-at D U D₁ ((D₃ ++ U₁) ++ ed′ ∷ U₃) edges-eq)
    where
    case₁ : (∃ λ xs′ → D ≡ D₁ ++ ed ∷ xs′ × ((D₃ ++ U₁) ++ ed′ ∷ U₃) ≡ xs′ ++ U) ⊎
            (∃ λ ys′ → D₁ ≡ D ++ ys′ × U ≡ ys′ ++ ed ∷ ((D₃ ++ U₁) ++ ed′ ∷ U₃)) →
      ∃ λ D₃′ → ∃ λ U₀ → D ≡ D₁ ++ ed ∷ D₃′ × U ≡ U₀ ++ ed′ ∷ U₃
    case₁ (inj₁ (D₃′ , eqD , eqR)) = case₂ (split-at D₃′ U (D₃ ++ U₁) U₃ (sym eqR))
      where
      case₂ : (∃ λ xs′ → D₃′ ≡ (D₃ ++ U₁) ++ ed′ ∷ xs′ × U₃ ≡ xs′ ++ U) ⊎
              (∃ λ U₀ → (D₃ ++ U₁) ≡ D₃′ ++ U₀ × U ≡ U₀ ++ ed′ ∷ U₃) →
        ∃ λ D₃′ → ∃ λ U₀ → D ≡ D₁ ++ ed ∷ D₃′ × U ≡ U₀ ++ ed′ ∷ U₃
      case₂ (inj₁ (xs′ , eq₁ , _)) = ⊥-elim (Q.≤⇒≯ (head≤ (All.++⁻ʳ (D₃ ++ U₁)
        (subst (All (λ x → dot u x ≤ 0ℚ)) eq₁ (tail≤ (All.++⁻ʳ D₁ (subst (All (λ x → dot u x ≤ 0ℚ)) eqD fall)))))) 0<d′)
      case₂ (inj₂ (U₀ , _ , eqU)) = D₃′ , U₀ , eqD , eqU
    case₁ (inj₂ (ys′ , _ , eqU)) = ⊥-elim (Q.≤⇒≯ (head≥ (All.++⁻ʳ ys′ (subst (All (λ x → 0ℚ ≤ dot u x)) eqU rise))) d<0)

------------------------------------------------------------------------
-- The clipped walk is a rotation of a polygon

private
  head-all : ∀ {R : Vec → Vec → Set} {x e es} → All (R x) (e ∷ es) → R x e
  head-all (h ∷ _) = h

  head-pairs : ∀ {R : Vec → Vec → Set} {e es} → AllPairs R (e ∷ es) → All (R e) es × AllPairs R es
  head-pairs (h ∷ t) = h , t

  head≤′ : ∀ {u e es} → All (λ x → dot u x ≤ 0ℚ) (e ∷ es) → dot u e ≤ 0ℚ × All (λ x → dot u x ≤ 0ℚ) es
  head≤′ (h ∷ t) = h , t

  head≥′ : ∀ {u e es} → All (λ x → 0ℚ ≤ dot u x) (e ∷ es) → 0ℚ ≤ dot u e × All (λ x → 0ℚ ≤ dot u x) es
  head≥′ (h ∷ t) = h , t

module _ {P : Polygon} {u : Vec} (T : TOrderedRotation P u) where
  private
    S = TOrderedRotation.sorted T
    R = SortedRotation.base S
    Z = TOrderedRotation.zeros T

  -- Theorem. The clipped walk, without zero edges, is a rotation of a polygon.
  clipped-polygon : ∀ {c p₀} (X : Cut u c p₀ (Rotation.D R) (Rotation.U R)) →
    ∃ λ (Q : Polygon) → ∃ λ c′ → ∃ λ d′ → edges Q ≡ c′ ++ d′ × dropZero (clipped X) ≡ d′ ++ c′
  clipped-polygon {c} {p₀} X = body (cut-blocks X (Rotation.falling R) (Rotation.rising R))
    where
    open Cut X

    D′ U′ : List Vec
    D′ = D₁ ++ scale t ed ∷ []
    U′ = scale (1ℚ - s) ed′ ∷ U₃

    clipped≡ : clipped X ≡ D′ ++ sumV (run X) ∷ U′
    clipped≡ = sym (++-assoc D₁ (scale t ed ∷ []) (sumV (run X) ∷ scale (1ℚ - s) ed′ ∷ U₃))

    0≤1-s′ : 0ℚ ≤ 1ℚ - s
    0≤1-s′ = 0≤1-s s≤1

    body : (∃ λ D₃′ → ∃ λ U₀ → Rotation.D R ≡ D₁ ++ ed ∷ D₃′ × Rotation.U R ≡ U₀ ++ ed′ ∷ U₃) →
      ∃ λ (Q : Polygon) → ∃ λ c′ → ∃ λ d′ → edges Q ≡ c′ ++ d′ × dropZero (clipped X) ≡ d′ ++ c′
    finish : (∃ λ (Q : Polygon) → ∃ λ c′ → ∃ λ d′ → edges Q ≡ c′ ++ d′ × dropZero (D′ ++ sumV (run X) ∷ U′) ≡ d′ ++ c′) →
      ∃ λ (Q : Polygon) → ∃ λ c′ → ∃ λ d′ → edges Q ≡ c′ ++ d′ × dropZero (clipped X) ≡ d′ ++ c′
    finish (Q , c′ , d′ , e₁ , e₂) = Q , c′ , d′ , e₁ , trans (cong dropZero clipped≡) e₂

    body (D₃′ , U₀ , eqD , eqU) = finish (polygonize u D′ U′ (sumV (run X)) (cut-norm-pos X) fD′ rU′ (chord-perp X)
        (rotated-chord-side T X) sD′ oD′ sU′ oU′ dC Cu cl)
      where
      fallD : All (λ e → dot u e ≤ 0ℚ) (D₁ ++ ed ∷ D₃′)
      fallD = subst (All (λ e → dot u e ≤ 0ℚ)) eqD (Rotation.falling R)
      riseU : All (λ e → 0ℚ ≤ dot u e) (U₀ ++ ed′ ∷ U₃)
      riseU = subst (All (λ e → 0ℚ ≤ dot u e)) eqU (Rotation.rising R)
      fD₁ : All (λ e → dot u e ≤ 0ℚ) D₁
      fD₁ = All.++⁻ˡ D₁ fallD
      fed : dot u ed ≤ 0ℚ
      fed = proj₁ (head≤′ {u} {ed} {D₃′} (All.++⁻ʳ D₁ fallD))
      red′ : 0ℚ ≤ dot u ed′ × All (λ e → 0ℚ ≤ dot u e) U₃
      red′ = head≥′ {u} {ed′} {U₃} (All.++⁻ʳ U₀ riseU)

      fD′ : All (λ e → dot u e ≤ 0ℚ) D′
      fD′ = All.++⁺ fD₁ (fall-scale {u} {ed} {t} t≥0 fed ∷ [])
      rU′ : All (λ e → 0ℚ ≤ dot u e) U′
      rU′ = rise-scale {u} {ed′} {1ℚ - s} 0≤1-s′ (proj₁ red′) ∷ proj₂ red′

      sD : AllPairs Sorted (D₁ ++ ed ∷ D₃′)
      sD = subst (AllPairs Sorted) eqD (SortedRotation.D-sorted S)
      sDp = ap-cat {R = Sorted} D₁ (ed ∷ D₃′) sD
      sD′ : AllPairs Sorted D′
      sD′ = AP.++⁺ (proj₁ sDp) ([] ∷ [])
        (All.map (λ {x} h → sorted-scale-r {t} x ed t≥0 (head-all {Sorted} {x} {ed} {D₃′} h) ∷ []) (proj₂ (proj₂ sDp)))

      oD : AllPairs (DOrd u) (D₁ ++ ed ∷ D₃′)
      oD = subst (AllPairs (DOrd u)) eqD (ZeroOrder.D-zero Z)
      oDp = ap-cat {R = DOrd u} D₁ (ed ∷ D₃′) oD
      oD′ : AllPairs (DOrd u) D′
      oD′ = AP.++⁺ (proj₁ oDp) ([] ∷ [])
        (All.map (λ {x} h → dord-scale {u} {x} {ed} {t} t≥0 (head-all {DOrd u} {x} {ed} {D₃′} h) ∷ []) (proj₂ (proj₂ oDp)))

      sUp = ap-cat {R = Sorted} U₀ (ed′ ∷ U₃) (subst (AllPairs Sorted) eqU (SortedRotation.U-sorted S))
      sU′ : AllPairs Sorted U′
      sU′ = All.map (λ {y} h → sorted-scale-l {1ℚ - s} ed′ y 0≤1-s′ h) (proj₁ (head-pairs {Sorted} {ed′} {U₃} (proj₁ (proj₂ sUp)))) ∷ proj₂ (head-pairs {Sorted} {ed′} {U₃} (proj₁ (proj₂ sUp)))

      oUp = ap-cat {R = UOrd u} U₀ (ed′ ∷ U₃) (subst (AllPairs (UOrd u)) eqU (ZeroOrder.U-zero Z))
      oU′ : AllPairs (UOrd u) U′
      oU′ = All.map (λ {y} h → uord-scale {u} {ed′} {y} {1ℚ - s} 0≤1-s′ h) (proj₁ (head-pairs {UOrd u} {ed′} {U₃} (proj₁ (proj₂ oUp)))) ∷ proj₂ (head-pairs {UOrd u} {ed′} {U₃} (proj₁ (proj₂ oUp)))

      dC : All (λ x → Sorted x (sumV (run X))) D′
      dC = All.map (λ {x} g → proj₁ (rotated-chord-position T X) x g) fD′
      Cu : All (Sorted (sumV (run X))) U′
      Cu = All.map (λ {y} g → proj₂ (rotated-chord-position T X) y g) rU′

      cl : sumV (D′ ++ sumV (run X) ∷ U′) ≡ (0ℚ , 0ℚ)
      cl = trans (sym (cong sumV clipped≡)) (trans (clipped-sum X) (closed-rot R))

  -- Theorem. A polygon Q with the edges of the clipped walk (up to zero edges)
  -- and the same vertex hull.
  clipped-polygon-hull : ∀ {c p₀} (X : Cut u c p₀ (Rotation.D R) (Rotation.U R)) →
    ∃ λ (Q : Polygon) → ∃ λ (q : Vec) → edges Q ↭ dropZero (clipped X) ×
      (∀ {x} → Conv (∈L (vertices p₀ (clipped X))) x → Conv (∈L (vertices q (edges Q))) x) ×
      (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (∈L (vertices p₀ (clipped X))) x)
  clipped-polygon-hull {p₀ = p₀} X = finish (clipped-polygon X)
    where
    cl : sumV (clipped X) ≡ (0ℚ , 0ℚ)
    cl = trans (clipped-sum X) (closed-rot R)
    finish : (∃ λ (Q : Polygon) → ∃ λ c′ → ∃ λ d′ → edges Q ≡ c′ ++ d′ × dropZero (clipped X) ≡ d′ ++ c′) →
      ∃ λ (Q : Polygon) → ∃ λ (q : Vec) → edges Q ↭ dropZero (clipped X) ×
        (∀ {x} → Conv (∈L (vertices p₀ (clipped X))) x → Conv (∈L (vertices q (edges Q))) x) ×
        (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (∈L (vertices p₀ (clipped X))) x)
    finish (Q , c′ , d′ , e₁ , e₂) =
      Q , (proj₁ p₀ + proj₁ (sumV d′) , proj₂ p₀ + proj₂ (sumV d′)) ,
      Perm.trans (↭-reflexive e₁) (Perm.trans (++-comm c′ d′) (↭-reflexive (sym e₂))) ,
      conv-mono (λ {x} m → normalise-hull p₀ (clipped X) d′ c′ Q cl e₂ (sym e₁) m) ,
      conv-mono (λ {x} m → normalise-hull⁻ p₀ (clipped X) d′ c′ Q cl e₂ (sym e₁) m)
