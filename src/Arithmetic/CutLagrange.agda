{-# OPTIONS --safe --without-K #-}
-- One-parameter Lagrange multipliers over ℚ.
--
-- A finite list of pairs (a, p) ∈ ℚ × ℚ stands for the values (f v, π v) of
-- an affine cut form f and a projection π at finitely many points v.
-- Suppose lo is a lower bound for p on the pairs with a ≥ 0 (the retained
-- generators) and for the crossing values
--
--     (a·p′ − a′·p) / (a − a′)      with a > 0 > a′
--
-- (the value of π at the point where the segment between two generators
-- meets the line f = 0). Then some λ ≥ 0 satisfies
--
--     lo ≤ p − λ·a     for every pair.
--
-- This is strong duality for the one-constraint linear program
-- "minimize π over conv V ∩ {f ≥ 0}", proved as a one-dimensional Helly
-- statement: the constraints on λ are lower bounds L (from a < 0), upper
-- bounds U (from a > 0) and vacuous ones (a = 0), and the hypothesis says
-- L ≤ U for each pair, so the interval is nonempty (`interval`). Weak duality is
-- Arithmetic.CutGeometryDual.dual-lower. See Boyd and Vandenberghe,
-- Convex Optimization, §5.2 and §5.4 (Lagrange duality):
-- https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf
module Arithmetic.CutLagrange where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; _⊔_; _⊓_; 1/_; positive; nonNegative; NonZero; Positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym; subst)

-- A constraint on λ.
data Con : Set where
  free : Con
  lower upper : ℚ → Con

Sat : Con → ℚ → Set
Sat free      λ′ = ⊤
Sat (lower L) λ′ = L ≤ λ′
Sat (upper U) λ′ = λ′ ≤ U

Ok : Con → Set
Ok free      = ⊤
Ok (lower L) = ⊤
Ok (upper U) = 0ℚ ≤ U

Compat : Con → Con → Set
Compat (lower L) (upper U) = L ≤ U
Compat (upper U) (lower L) = L ≤ U
Compat _         _         = ⊤

-- Pairwise compatible constraints, each admitting 0 from above, have a
-- common solution λ ≥ 0.
interval : ∀ cs → (∀ {c} → c ∈ cs → Ok c) →
  (∀ {c d} → c ∈ cs → d ∈ cs → Compat c d) →
  ∃ λ λ′ → 0ℚ ≤ λ′ × (∀ {c} → c ∈ cs → Sat c λ′)
interval [] ok cp = 0ℚ , Q.≤-refl , λ ()
interval (free ∷ cs) ok cp with interval cs (λ c → ok (there c)) (λ c d → cp (there c) (there d))
... | λ′ , 0≤ , sat = λ′ , 0≤ , λ { (here refl) → tt ; (there d) → sat d }
interval (lower L ∷ cs) ok cp with interval cs (λ c → ok (there c)) (λ c d → cp (there c) (there d))
... | λ′ , 0≤ , sat = λ′ ⊔ L , Q.≤-trans 0≤ (Q.p≤p⊔q λ′ L) , go
  where
  go : ∀ {c} → c ∈ (lower L ∷ cs) → Sat c (λ′ ⊔ L)
  go (here refl) = Q.p≤q⊔p λ′ L
  go {c} (there d) = by c d
    where
    by : ∀ c → c ∈ cs → Sat c (λ′ ⊔ L)
    by free _ = tt
    by (lower L′) d = Q.≤-trans (sat d) (Q.p≤p⊔q λ′ L)
    by (upper U) d = Q.⊔-lub (sat d) (cp (here refl) (there d))
interval (upper U ∷ cs) ok cp with interval cs (λ c → ok (there c)) (λ c d → cp (there c) (there d))
... | λ′ , 0≤ , sat = λ′ ⊓ U , Q.⊓-glb 0≤ (ok (here refl)) , go
  where
  go : ∀ {c} → c ∈ (upper U ∷ cs) → Sat c (λ′ ⊓ U)
  go (here refl) = Q.p⊓q≤q λ′ U
  go {c} (there d) = by c d
    where
    by : ∀ c → c ∈ cs → Sat c (λ′ ⊓ U)
    by free _ = tt
    by (lower L) d = Q.⊓-glb (sat d) (cp (here refl) (there d))
    by (upper U′) d = Q.≤-trans (Q.p⊓q≤p λ′ U) (sat d)

------------------------------------------------------------------------
-- Feasibility of a multiplier for a finite list of (a, p) pairs

open import Data.List.Base using (map)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻; ∈-map⁺)
open import Data.Product.Base using (proj₁; proj₂)
open import Function.Base using (case_of_)

private
  inv : ∀ α → 0ℚ < α → ℚ
  inv α α>0 = (1/ α) {{Q.pos⇒nonZero α {{positive α>0}}}}

  inv-α : ∀ α (α>0 : 0ℚ < α) → inv α α>0 * α ≡ 1ℚ
  inv-α α α>0 = Q.*-inverseˡ α {{Q.pos⇒nonZero α {{positive α>0}}}}

  -- r·α = 1 gives α·(x·r) = x.
  unscale : ∀ α r x → r * α ≡ 1ℚ → α * (x * r) ≡ x
  unscale α r x h = trans (swap α r x) (trans (cong (x *_) h) (Q.*-identityʳ x))
    where
    swap : ∀ α r x → α * (x * r) ≡ x * (r * α)
    swap = solve-∀

  neg-pos : ∀ {a} → a < 0ℚ → 0ℚ < - a
  neg-pos = Q.neg-antimono-<

  sub-≤ : ∀ x p w → x - p ≤ w → x ≤ w + p
  sub-≤ x p w h = Q.≤-trans (Q.≤-reflexive (restore x p))
    (Q.+-monoˡ-≤ p h)
    where
    restore : ∀ x p → x ≡ (x - p) + p
    restore = solve-∀

  inv-nn : ∀ α (α>0 : 0ℚ < α) → 0ℚ ≤ inv α α>0
  inv-nn α α>0 = Q.nonNegative⁻¹ (inv α α>0)
    {{Q.pos⇒nonNeg (inv α α>0) {{Q.1/pos⇒pos α {{positive α>0}}}}}}

  -- The constraint on λ of a pair (a, p), given the order of a and 0.
  κ′ : ℚ → (a : ℚ) → ℚ → Tri (a < 0ℚ) (a ≡ 0ℚ) (0ℚ < a) → Con
  κ′ lo a p (tri< a<0 _ _) = lower ((lo - p) * inv (- a) (neg-pos a<0))
  κ′ lo a p (tri≈ _ _ _)   = free
  κ′ lo a p (tri> _ _ 0<a) = upper ((p - lo) * inv a 0<a)

  κ : ℚ → ℚ × ℚ → Con
  κ lo (a , p) = κ′ lo a p (Q.<-cmp a 0ℚ)

  keeps : ∀ lo a p λ′ t → (0ℚ ≤ a → lo ≤ p) → Sat (κ′ lo a p t) λ′ → lo ≤ p - λ′ * a
  keeps lo a p λ′ (tri< a<0 _ _) R sat = Q.≤-trans (sub-≤ lo p (α * λ′) bound)
    (Q.≤-reflexive (fix a λ′ p))
    where
    α = - a
    α>0 = neg-pos a<0
    r = inv α α>0
    instance α-nn = nonNegative (Q.<⇒≤ α>0)
    bound : lo - p ≤ α * λ′
    bound = Q.≤-trans (Q.≤-reflexive (sym (unscale α r (lo - p) (inv-α α α>0))))
      (Q.*-monoˡ-≤-nonNeg α sat)
    fix : ∀ a λ′ p → (- a) * λ′ + p ≡ p - λ′ * a
    fix = solve-∀
  keeps lo a p λ′ (tri≈ _ a≡0 _) R sat = Q.≤-trans (R (Q.≤-reflexive (sym a≡0)))
    (Q.≤-reflexive (sym (trans (cong (λ z → p - λ′ * z) a≡0) (trans (cong (λ z → p - z) (Q.*-zeroʳ λ′)) (zero p)))))
    where
    zero : ∀ p → p - 0ℚ ≡ p
    zero = solve-∀
  keeps lo a p λ′ (tri> _ _ 0<a) R sat = Q.≤-trans (Q.≤-reflexive (restore lo p))
    (Q.≤-trans (Q.+-monoʳ-≤ p (Q.neg-antimono-≤ bound)) (Q.≤-reflexive (fix a λ′ p)))
    where
    r = inv a 0<a
    instance a-nn = nonNegative (Q.<⇒≤ 0<a)
    bound : a * λ′ ≤ p - lo
    bound = Q.≤-trans (Q.*-monoˡ-≤-nonNeg a sat)
      (Q.≤-reflexive (unscale a r (p - lo) (inv-α a 0<a)))
    restore : ∀ lo p → lo ≡ p + (- (p - lo))
    restore = solve-∀
    fix : ∀ a λ′ p → p + (- (a * λ′)) ≡ p - λ′ * a
    fix = solve-∀

  okay : ∀ lo a p t → (0ℚ ≤ a → lo ≤ p) → Ok (κ′ lo a p t)
  okay lo a p (tri< _ _ _) R = tt
  okay lo a p (tri≈ _ _ _) R = tt
  okay lo a p (tri> _ _ 0<a) R = Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroˡ (inv a 0<a))))
    (Q.*-monoʳ-≤-nonNeg (inv a 0<a) {{nonNegative (inv-nn a 0<a)}}
       (Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ lo))) (Q.+-monoˡ-≤ (- lo) (R (Q.<⇒≤ 0<a)))))

  lower≤upper : ∀ lo a p a′ p′ (a>0 : 0ℚ < a) (a′<0 : a′ < 0ℚ) →
    lo * (a - a′) ≤ a * p′ - a′ * p →
    (lo - p′) * inv (- a′) (neg-pos a′<0) ≤ (p - lo) * inv a a>0
  lower≤upper lo a p a′ p′ a>0 a′<0 X =
    Q.*-cancelˡ-≤-pos ((- a′) * a) {{Q.pos*pos⇒pos (- a′) {{positive α′>0}} a {{positive a>0}}}}
      (Q.≤-trans (Q.≤-reflexive left) (Q.≤-trans cross (Q.≤-reflexive (sym right))))
    where
    α′ = - a′
    α′>0 = neg-pos a′<0
    r′ = inv α′ α′>0
    r = inv a a>0
    L = (lo - p′) * r′
    U = (p - lo) * r
    regroupL : ∀ α a L → (α * a) * L ≡ a * (α * L)
    regroupL = solve-∀
    regroupU : ∀ α a U → (α * a) * U ≡ α * (a * U)
    regroupU = solve-∀
    left : (α′ * a) * L ≡ a * (lo - p′)
    left = trans (regroupL α′ a L) (cong (a *_) (unscale α′ r′ (lo - p′) (inv-α α′ α′>0)))
    right : (α′ * a) * U ≡ α′ * (p - lo)
    right = trans (regroupU α′ a U) (cong (α′ *_) (unscale a r (p - lo) (inv-α a a>0)))
    cross : a * (lo - p′) ≤ α′ * (p - lo)
    K = a′ * lo - a * p′
    e1 : ∀ lo a a′ p′ → a * (lo - p′) ≡ lo * (a - a′) + (a′ * lo - a * p′)
    e1 = solve-∀
    e2 : ∀ lo a′ a p p′ → (a * p′ - a′ * p) + (a′ * lo - a * p′) ≡ (- a′) * (p - lo)
    e2 = solve-∀
    cross = Q.≤-trans (Q.≤-reflexive (e1 lo a a′ p′))
      (Q.≤-trans (Q.+-monoˡ-≤ K X) (Q.≤-reflexive (e2 lo a′ a p p′)))

-- Multiplier existence for a finite list of pairs.
module _ (lo : ℚ) (xs : List (ℚ × ℚ))
  (R : ∀ {a p} → (a , p) ∈ xs → 0ℚ ≤ a → lo ≤ p)
  (X : ∀ {a p a′ p′} → (a , p) ∈ xs → (a′ , p′) ∈ xs → 0ℚ < a → a′ < 0ℚ →
       lo * (a - a′) ≤ a * p′ - a′ * p)
  where
  private
    compat′ : ∀ {a p a′ p′} → (a , p) ∈ xs → (a′ , p′) ∈ xs → ∀ ta tb →
      Compat (κ′ lo a p ta) (κ′ lo a′ p′ tb)
    compat′ m m′ (tri< _ _ _) (tri< _ _ _) = tt
    compat′ m m′ (tri< _ _ _) (tri≈ _ _ _) = tt
    compat′ {a} {p} {a′} {p′} m m′ (tri< a<0 _ _) (tri> _ _ 0<a′) =
      lower≤upper lo a′ p′ a p 0<a′ a<0 (X m′ m 0<a′ a<0)
    compat′ m m′ (tri≈ _ _ _) tb = tt
    compat′ {a} {p} {a′} {p′} m m′ (tri> _ _ 0<a) (tri< a′<0 _ _) =
      lower≤upper lo a p a′ p′ 0<a a′<0 (X m m′ 0<a a′<0)
    compat′ m m′ (tri> _ _ _) (tri≈ _ _ _) = tt
    compat′ m m′ (tri> _ _ _) (tri> _ _ _) = tt

    ofMap : ∀ {c} → c ∈ map (κ lo) xs → ∃ λ x → x ∈ xs × c ≡ κ lo x
    ofMap = ∈-map⁻ (κ lo)

  multiplier : ∃ λ λ′ → 0ℚ ≤ λ′ × (∀ {a p} → (a , p) ∈ xs → lo ≤ p - λ′ * a)
  multiplier with interval (map (κ lo) xs)
      (λ {c} m → case ofMap m of λ { ((a , p) , m′ , refl) → okay lo a p (Q.<-cmp a 0ℚ) (R m′) } )
      (λ {c} {d} m n → case ofMap m of λ { ((a , p) , m′ , refl) →
        case ofMap n of λ { ((a′ , p′) , n′ , refl) →
          compat′ m′ n′ (Q.<-cmp a 0ℚ) (Q.<-cmp a′ 0ℚ) } })
  ... | λ′ , 0≤ , sat = λ′ , 0≤ , λ {a} {p} m →
    keeps lo a p λ′ (Q.<-cmp a 0ℚ) (R m) (sat (∈-map⁺ (κ lo) m))
