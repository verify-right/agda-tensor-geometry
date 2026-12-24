{-# OPTIONS --safe --without-K #-}
-- A non-degenerate inhabitant of Arithmetic.CircleIntegral.CircleIntegral
-- built from a length function ℓ and the zonal kernel property.
--
-- An integrand is a function f on directions together with a weighted edge
-- list z whose zonal function W z u = Σ qᵢ |⟨eᵢ,u⟩| is the even part of f:
-- f u + f(-u) = 2 W z u. The integral is ∮ f = 4 ⊙ Σ qᵢ ⊙ ℓ(eᵢ) over z.
-- It is well defined on functions because the zonal kernel property
-- (W z = W w pointwise implies L z = L w) holds.
module Arithmetic.CircleIntegralRad where

open import Arithmetic.ChainSpread using (absSum)
open import Arithmetic.CircleIntegral
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonWidthIdentity using (h; ½; width-identity)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; dot; neg)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; map; _++_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base as R using (ℚ; ∣_∣)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as Q
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- Weighted edge lists and their zonal function.
Zon : Set
Zon = List (ℚ × Vec)

W : Zon → Vec → ℚ
W []            u = R.0ℚ
W ((q , e) ∷ z) u = q R.* ∣ dot u e ∣ R.+ W z u

scaleZ : ℚ → Zon → Zon
scaleZ a []            = []
scaleZ a ((q , e) ∷ z) = (a R.* q , e) ∷ scaleZ a z

W-++ : ∀ z w u → W (z ++ w) u ≡ W z u R.+ W w u
W-++ []            w u = sym (Q.+-identityˡ (W w u))
W-++ ((q , e) ∷ z) w u = trans (cong (q R.* ∣ dot u e ∣ R.+_) (W-++ z w u))
  (sym (Q.+-assoc (q R.* ∣ dot u e ∣) (W z u) (W w u)))

W-scaleZ : ∀ a z u → W (scaleZ a z) u ≡ a R.* W z u
W-scaleZ a []            u = sym (Q.*-zeroʳ a)
W-scaleZ a ((q , e) ∷ z) u = trans (cong₂ R._+_ (Q.*-assoc a q ∣ dot u e ∣) (W-scaleZ a z u))
  (sym (Q.*-distribˡ-+ a (q R.* ∣ dot u e ∣) (W z u)))

-- The zonal kernel property for a length function ℓ.
module _ (G : OrderedAbelianGroup lzero lzero) (S : Scaling G)
         (ℓ : Vec → OrderedAbelianGroup.Carrier G) where
  open OrderedAbelianGroup G renaming (_+_ to _⊹_)
  open Scaling S

  L : Zon → Carrier
  L []            = 0#
  L ((q , e) ∷ z) = (q ⊙ ℓ e) ⊹ L z

  ZonalKernel : Set
  ZonalKernel = ∀ z w → (∀ u → W z u ≡ W w u) → L z ≡ L w

  module Build (D : DistribOverSum G S) (M : ScaleMul G S) (kernel : ZonalKernel) where

    idem⇒0 : ∀ {x} → x ⊹ x ≡ x → x ≡ 0#
    idem⇒0 {x} eq = sym (trans (sym (+-inverseʳ x))
      (trans (cong (_⊹ - x) (sym eq))
        (trans (+-assoc x x (- x)) (trans (cong (x ⊹_) (+-inverseʳ x)) (+-identityʳ x)))))

    ⊙-zero : ∀ a → a ⊙ 0# ≡ 0#
    ⊙-zero a = idem⇒0 (trans (sym (D a 0# 0#)) (cong (a ⊙_) (+-identityˡ 0#)))

    L-++ : ∀ z w → L (z ++ w) ≡ L z ⊹ L w
    L-++ []            w = sym (+-identityˡ (L w))
    L-++ ((q , e) ∷ z) w = trans (cong ((q ⊙ ℓ e) ⊹_) (L-++ z w))
      (sym (+-assoc (q ⊙ ℓ e) (L z) (L w)))

    L-scaleZ : ∀ a z → L (scaleZ a z) ≡ a ⊙ L z
    L-scaleZ a []            = sym (⊙-zero a)
    L-scaleZ a ((q , e) ∷ z) = trans (cong₂ _⊹_ (sym (M a q (ℓ e))) (L-scaleZ a z))
      (sym (D a (q ⊙ ℓ e) (L z)))

    ¼ : ℚ
    ¼ = ½ R.* ½

    two : ℚ
    two = R.1ℚ R.+ R.1ℚ

    half-y : ∀ y → ½ R.* (two R.* y) ≡ y
    half-y = solve-∀

    half-cancel : ∀ x y → two R.* x ≡ two R.* y → x ≡ y
    half-cancel x y eq = trans (sym (half-y x)) (trans (cong (½ R.*_) eq) (half-y y))

    -- Integrands: a function with a weighted edge list for its even part.
    record Ig : Set where
      field
        fun  : Vec → ℚ
        zon  : Zon
        even : ∀ u → fun u R.+ fun (neg u) ≡ two R.* W zon u
    open Ig

    neg-neg : ∀ u → neg (neg u) ≡ u
    neg-neg (a , b) = cong₂ _,_ (nn a) (nn b)
      where
      nn : ∀ x → R.- (R.- x) ≡ x
      nn = solve-∀

    dot-neg : ∀ u e → dot (neg u) e ≡ R.- dot u e
    dot-neg (u₁ , u₂) (e₁ , e₂) = go u₁ u₂ e₁ e₂
      where
      go : ∀ u₁ u₂ e₁ e₂ → (R.- u₁) R.* e₁ R.+ (R.- u₂) R.* e₂ ≡ R.- (u₁ R.* e₁ R.+ u₂ R.* e₂)
      go = solve-∀

    dot-neg-lin : ∀ u c → dot u c R.+ dot (neg u) c ≡ R.0ℚ
    dot-neg-lin u c = trans (cong (dot u c R.+_) (dot-neg u c)) (Q.+-inverseʳ (dot u c))

    -- Even part of a sum, a multiple and of the zero function.
    sum4 : ∀ a b c d → (a R.+ b) R.+ (c R.+ d) ≡ (a R.+ c) R.+ (b R.+ d)
    sum4 = solve-∀

    comm2 : ∀ a x → a R.* (two R.* x) ≡ two R.* (a R.* x)
    comm2 = solve-∀

    dist2 : ∀ a b → two R.* a R.+ two R.* b ≡ two R.* (a R.+ b)
    dist2 = solve-∀

    mulDist : ∀ a x y → a R.* (x R.+ y) ≡ a R.* x R.+ a R.* y
    mulDist = Q.*-distribˡ-+

    𝟎ᵢ : Ig
    𝟎ᵢ = record { fun = λ _ → R.0ℚ ; zon = []
                ; even = λ _ → trans (Q.+-identityˡ R.0ℚ) (sym (Q.*-zeroʳ two)) }

    _⊕ᵢ_ : Ig → Ig → Ig
    f ⊕ᵢ g = record
      { fun = λ u → fun f u R.+ fun g u
      ; zon = zon f ++ zon g
      ; even = λ u → trans (sum4 (fun f u) (fun g u) (fun f (neg u)) (fun g (neg u)))
          (trans (cong₂ R._+_ (even f u) (even g u))
            (trans (dist2 (W (zon f) u) (W (zon g) u)) (cong (two R.*_) (sym (W-++ (zon f) (zon g) u))))) }

    _•ᵢ_ : ℚ → Ig → Ig
    a •ᵢ f = record
      { fun = λ u → a R.* fun f u
      ; zon = scaleZ a (zon f)
      ; even = λ u → trans (sym (mulDist a (fun f u) (fun f (neg u))))
          (trans (cong (a R.*_) (even f u))
            (trans (comm2 a (W (zon f) u)) (cong (two R.*_) (sym (W-scaleZ a (zon f) u))))) }

    flipᵢ : Ig → Ig
    flipᵢ f = record
      { fun = λ u → fun f (neg u)
      ; zon = zon f
      ; even = λ u → trans (cong (fun f (neg u) R.+_) (cong (fun f) (neg-neg u)))
          (trans (Q.+-comm (fun f (neg u)) (fun f u))
            (trans (cong (fun f u R.+_) (cong (fun f) (sym refl))) (even f u))) }

    absd-neg : ∀ u e → ∣ dot (neg u) e ∣ ≡ ∣ dot u e ∣
    absd-neg u e = trans (cong ∣_∣ (dot-neg u e)) (Q.∣-p∣≡∣p∣ (dot u e))

    absdᵢ : Vec → Ig
    absdᵢ e = record
      { fun = λ u → ∣ dot u e ∣
      ; zon = (R.1ℚ , e) ∷ []
      ; even = λ u → trans (cong (∣ dot u e ∣ R.+_) (absd-neg u e)) (twice ∣ dot u e ∣ (W ((R.1ℚ , e) ∷ []) u) (W-1 u e)) }
      where
      twice : ∀ x y → y ≡ x → x R.+ x ≡ two R.* y
      twice x y eq = trans (solve x) (cong (two R.*_) (sym eq))
        where
        solve : ∀ x → x R.+ x ≡ two R.* x
        solve = solve-∀
      W-1 : ∀ u e → W ((R.1ℚ , e) ∷ []) u ≡ ∣ dot u e ∣
      W-1 u e = trans (cong₂ R._+_ (Q.*-identityˡ ∣ dot u e ∣) refl) (Q.+-identityʳ ∣ dot u e ∣)

    linᵢ : Vec → Ig
    linᵢ c = record
      { fun = λ u → dot u c ; zon = []
      ; even = λ u → trans (dot-neg-lin u c) (sym (Q.*-zeroʳ two)) }

    W-map : ∀ es u → two R.* W (map (λ e → (¼ , e)) es) u ≡ ½ R.* absSum (map (dot u) es)
    W-map [] u = trans (Q.*-zeroʳ two) (sym (Q.*-zeroʳ ½))
    W-map (e ∷ es) u = trans (Q.*-distribˡ-+ two (¼ R.* ∣ dot u e ∣) (W (map (λ e → (¼ , e)) es) u))
      (trans (cong₂ R._+_ (c1 ∣ dot u e ∣) (W-map es u))
        (sym (Q.*-distribˡ-+ ½ ∣ dot u e ∣ (absSum (map (dot u) es)))))
      where
      c1 : ∀ x → two R.* (¼ R.* x) ≡ ½ R.* x
      c1 = solve-∀

    suppᵢ : Polygon → Vec → Ig
    suppᵢ P p = record
      { fun = h P p
      ; zon = map (λ e → (¼ , e)) (edges P)
      ; even = λ u → trans (width-identity P p u) (sym (W-map (edges P) u)) }

    open Interface G S ℓ

    ∮ᵢ : Ig → Carrier
    ∮ᵢ f = four ⊙ L (zon f)

    zeq : ∀ f g → (∀ u → fun f u ≡ fun g u) → ∀ u → W (zon f) u ≡ W (zon g) u
    zeq f g h u = half-cancel _ _
      (trans (sym (even f u)) (trans (cong₂ R._+_ (h u) (h (neg u))) (even g u)))

    Rad-CI : CircleIntegral
    Rad-CI = record
      { Integrand = Ig ; ev = fun ; 𝟎 = 𝟎ᵢ ; _⊕_ = _⊕ᵢ_ ; _•_ = _•ᵢ_ ; flip = flipᵢ
      ; absd = absdᵢ ; lin = linᵢ ; supp = suppᵢ
      ; ev-𝟎 = λ _ → refl ; ev-⊕ = λ _ _ _ → refl ; ev-• = λ _ _ _ → refl
      ; ev-flip = λ _ _ → refl ; ev-absd = λ _ _ → refl ; ev-lin = λ _ _ → refl
      ; ev-supp = λ _ _ _ → refl
      ; ∮ = ∮ᵢ
      ; ∮-ext = λ {f} {g} h → cong (four ⊙_) (kernel (zon f) (zon g) (zeq f g h))
      ; ∮-add = λ f g → trans (cong (four ⊙_) (L-++ (zon f) (zon g))) (D four (L (zon f)) (L (zon g)))
      ; ∮-scale = λ a f → trans (cong (four ⊙_) (L-scaleZ a (zon f)))
          (trans (M four a (L (zon f)))
            (trans (cong (_⊙ L (zon f)) (Q.*-comm four a)) (sym (M a four (L (zon f))))))
      ; ∮-flip = λ _ → refl
      ; ∮-absd = λ e → cong (four ⊙_) (trans (cong (_⊹ 0#) (⊙-one (ℓ e))) (+-identityʳ (ℓ e)))
      }
