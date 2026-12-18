{-# OPTIONS --safe --without-K #-}
-- Convex payoffs: comparison of A's guarantees across meets and joins (witnessed form).
--
-- A payoff μ on a lattice is convex if μ(x∧y, x) ≤ μ(y, x∨y) whenever x ≰ y. On the interval [lo, hi], A's
-- guarantee `AU lo hi s` is a move y with lo ≤ y < hi such that μ(y, z) ≤ s for every z with y < z ≤ hi.
-- `AU-meet-join`: for convex μ, if ¬ x ≤ w and u ≤ x ∧ w, then  AU w (x∨w) s ⇒ AU u x s :
-- A's value on [u, x] is at most A's value on [w, x ∨ w]. (Chen–Jeannin, `IsConvexOn.A_le_A_sup`;
-- the Lean statement compares infima, this is the same inequality for witnessed guarantees.)
-- Proof: answer the move y of the right interval by x ∧ y; each reply z satisfies
-- μ(x∧y, z) = μ(z∧y, z) ≤ μ(y, z∨y) ≤ s, using z ≰ y and z∨y ≤ x∨w.
open import Relation.Binary.Lattice.Bundles using (Lattice)
open import Relation.Binary.Bundles using (TotalOrder)
module HN.ConvexGame {c ℓ₁ ℓ₂ c′ ℓ₁′ ℓ₂′} (L : Lattice c ℓ₁ ℓ₂) (S : TotalOrder c′ ℓ₁′ ℓ₂′)
  (μ : Lattice.Carrier L → Lattice.Carrier L → TotalOrder.Carrier S) where

open Lattice L renaming (Carrier to A)
open TotalOrder S using () renaming (Carrier to V; _≤_ to _≤ˢ_; trans to transˢ; reflexive to reflexiveˢ; _≈_ to _≈ˢ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Level using (_⊔_)

infix 4 _<ᴸ_
_<ᴸ_ : A → A → Set ℓ₂
a <ᴸ b = a ≤ b × ¬ (b ≤ a)

AU : A → A → V → Set (c ⊔ ℓ₂ ⊔ ℓ₂′)
AU lo hi s = Σ A λ y → lo ≤ y × y <ᴸ hi × (∀ z → y <ᴸ z → z ≤ hi → μ y z ≤ˢ s)

Convex : Set (c ⊔ ℓ₂ ⊔ ℓ₂′)
Convex = ∀ x y → ¬ (x ≤ y) → μ (x ∧ y) x ≤ˢ μ y (x ∨ y)

-- μ is insensitive to replacing the left endpoint by an equal element
Cong : Set (c ⊔ ℓ₁ ⊔ ℓ₁′)
Cong = ∀ {a b z} → a ≈ b → μ a z ≈ˢ μ b z

AU-meet-join : Convex → Cong → ∀ {x w u s} → ¬ (x ≤ w) → u ≤ (x ∧ w) → AU w (x ∨ w) s → AU u x s
AU-meet-join cvx cong {x} {w} {u} {s} x≰w u≤xw (y , w≤y , (y≤xw , xw≰y) , all) =
  (x ∧ y) , u≤xy , (x∧y≤x x y , x≰x∧y) , reply
  where
  u≤x = trans u≤xw (x∧y≤x x w)
  u≤xy : u ≤ (x ∧ y)
  u≤xy = ∧-greatest u≤x (trans (trans u≤xw (x∧y≤y x w)) w≤y)
  x≰x∧y : ¬ (x ≤ (x ∧ y))
  x≰x∧y x≤xy = xw≰y (∨-least (trans x≤xy (x∧y≤y x y)) w≤y)
  reply : ∀ z → (x ∧ y) <ᴸ z → z ≤ x → μ (x ∧ y) z ≤ˢ s
  reply z (xy≤z , z≰xy) z≤x = transˢ (reflexiveˢ (cong (Eq.sym eq))) (transˢ (cvx z y z≰y) step)
    where
    z≰y : ¬ (z ≤ y)
    z≰y z≤y = z≰xy (∧-greatest z≤x z≤y)
    eq : (z ∧ y) ≈ (x ∧ y)
    eq = antisym (∧-greatest (trans (x∧y≤x z y) z≤x) (x∧y≤y z y)) (∧-greatest xy≤z (x∧y≤y x y))
    y≤zy : y ≤ (z ∨ y)
    y≤zy = y≤x∨y z y
    zy≰y : ¬ ((z ∨ y) ≤ y)
    zy≰y h = z≰y (trans (x≤x∨y z y) h)
    zy≤xw : (z ∨ y) ≤ (x ∨ w)
    zy≤xw = ∨-least (trans z≤x (x≤x∨y x w)) y≤xw
    step : μ y (z ∨ y) ≤ˢ s
    step = all (z ∨ y) (y≤zy , zy≰y) zy≤xw

------------------------------------------------------------------------
-- A's lower guarantees: A-value on [lo, hi] is ≥ s (every move a has a reply u with s ≤ μ a u).
-- Gluing (Chen–Jeannin `IsConvexOn.inf_le_A`) and the value equality `A_eq_of_ge`.

open import Relation.Nullary using (Dec; yes; no)

AL : A → A → V → Set (c ⊔ ℓ₂ ⊔ ℓ₂′)
AL lo hi s = ∀ a → lo ≤ a → a <ᴸ hi → Σ A λ u → a <ᴸ u × u ≤ hi × s ≤ˢ μ a u

-- If A's value is ≥ s on [x,y] and on [y,z], it is ≥ s on [x,z].
AL-glue : Convex → Cong → (∀ a b → Dec (a ≤ b)) → ∀ {x y z s} → x ≤ y → y ≤ z → AL x y s → AL y z s → AL x z s
AL-glue cvx cong dec {x} {y} {z} {s} x≤y y≤z left right a x≤a (a≤z , z≰a) with dec y a
... | yes y≤a = right a y≤a (a≤z , z≰a)
... | no y≰a with left (y ∧ a) (∧-greatest x≤y x≤a) (x∧y≤x y a , λ y≤ya → y≰a (trans y≤ya (x∧y≤y y a)))
...   | b , (ya≤b , b≰ya) , b≤y , sb =
  (b ∨ a) , (y≤x∨y b a , ba≰a) , ∨-least (trans b≤y y≤z) a≤z ,
  transˢ sb (transˢ (reflexiveˢ (cong (Eq.sym eq))) (cvx b a b≰a))
  where
  b≰a : ¬ (b ≤ a)
  b≰a b≤a = b≰ya (∧-greatest b≤y b≤a)
  ba≰a : ¬ ((b ∨ a) ≤ a)
  ba≰a h = b≰a (trans (x≤x∨y b a) h)
  eq : (b ∧ a) ≈ (y ∧ a)
  eq = antisym (∧-greatest (trans (x∧y≤x b a) b≤y) (x∧y≤y b a)) (∧-greatest ya≤b (x∧y≤y y a))

-- Restricting the left endpoint can only raise A's value: [x,z] ⊇ [y,z] for x ≤ y.
AL-anti-left : ∀ {x y z s} → x ≤ y → AL x z s → AL y z s
AL-anti-left x≤y al a y≤a a<z = al a (trans x≤y y≤a) a<z

-- A_eq_of_ge, witnessed: if every lower guarantee of [y,z] is one of [x,y], then
-- [y,z] and [x,z] have the same lower guarantees.
AL-eq-of-ge : Convex → Cong → (∀ a b → Dec (a ≤ b)) → ∀ {x y z} → x ≤ y → y ≤ z →
              (∀ {s} → AL y z s → AL x y s) → ∀ s → (AL y z s → AL x z s) × (AL x z s → AL y z s)
AL-eq-of-ge cvx cong dec x≤y y≤z h s = (λ r → AL-glue cvx cong dec x≤y y≤z (h r) r) , AL-anti-left x≤y

------------------------------------------------------------------------
-- Breakpoints (greatest maximal-value initial segment) and `IsBreakpoint.A_eq_A_of_lt`, witnessed.
-- `Breakpoint a b x`: a < x ≤ b; A's value on [a,y] is ≤ that on [a,x] for all y ∈ (a,b]
-- (every lower guarantee of [a,y] holds on [a,x]); and a point y with the same value lies below x.

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)

record Breakpoint (a b x : A) : Set (c ⊔ c′ ⊔ ℓ₂ ⊔ ℓ₂′) where
  field
    a<x : a <ᴸ x
    x≤b : x ≤ b
    not-lt : ∀ y → a <ᴸ y → y ≤ b → ∀ {t} → AL a y t → AL a x t
    le-of-eq : ∀ y → a <ᴸ y → y ≤ b → (∀ {t} → AL a x t → AL a y t) → (∀ {t} → AL a y t → AL a x t) → y ≤ x

module _ (totalˢ : ∀ s t → s ≤ˢ t ⊎ t ≤ˢ s) where

  AL-mono : ∀ {lo hi s t} → s ≤ˢ t → AL lo hi t → AL lo hi s
  AL-mono s≤t al a lo≤a a<hi with al a lo≤a a<hi
  ... | u , au , u≤hi , tu = u , au , u≤hi , transˢ s≤t tu

  -- If A's value on [x,y] is not below that on [a,x] (witnessed), then A on [a,x] ≤ A on [x,y].
  value-total : ∀ {a x y t} → AL x y t → (¬ AL a x t) → ∀ {t′} → AL a x t′ → AL x y t′
  value-total {t = t} alxy ¬alax {t′} alax′ with totalˢ t t′
  ... | inj₁ t≤t′ = ⊥-elim (¬alax (AL-mono t≤t′ alax′))
  ... | inj₂ t′≤t = AL-mono t′≤t alxy

  A-eq-A-of-lt : Convex → Cong → (∀ a b → Dec (a ≤ b)) → ∀ {a b x y} → Breakpoint a b x →
                 (∀ t → Dec (AL a x t)) → x <ᴸ y → y ≤ b →
                 ∀ {t} → (AL a y t → AL x y t) × (AL x y t → AL a y t)
  A-eq-A-of-lt cvx cong dec {a} {b} {x} {y} bp decAx x<y y≤b {t} =
    AL-anti-left (proj₁ (Breakpoint.a<x bp)) , back
    where
    open Breakpoint bp
    a≤x = proj₁ a<x
    back : AL x y t → AL a y t
    back alxy with decAx t
    ... | yes alax = AL-glue cvx cong dec a≤x (proj₁ x<y) alax alxy
    ... | no ¬alax = ⊥-elim (proj₂ x<y (le-of-eq y a<y y≤b h₁ (not-lt y a<y y≤b)))
      where
      a<y : a <ᴸ y
      a<y = trans a≤x (proj₁ x<y) , λ y≤a → proj₂ a<x (trans (proj₁ x<y) y≤a)
      h₁ : ∀ {t′} → AL a x t′ → AL a y t′
      h₁ alax′ = AL-glue cvx cong dec a≤x (proj₁ x<y) alax′ (value-total {a} alxy ¬alax alax′)
