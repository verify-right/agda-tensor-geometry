{-# OPTIONS --safe --without-K #-}
-- Refining a mesh preserves midpoint areas of piecewise affine functions.
--
-- Barycentre identity: for an affine f(u) = α + β u and a ≤ q ≤ b,
--     (q − a) f(mid a q) + (b − q) f(mid q b) = (b − a) f(mid a b).
-- Hence if f is affine on every cell of a mesh t, inserting any extra
-- point leaves `area t f` unchanged (`refine`), and so does inserting a
-- whole list of points (`refine-list`). This is the step that lets two
-- queries be compared on the union of their crossing lists: on each cell
-- between consecutive crossings the order of the projected legs is fixed
-- and every gap is affine in u, so its weighted midpoint sum does not
-- depend on the further subdivision. No limit is taken.
module Arithmetic.CrossingRefinement where

open import Arithmetic.CrossingMesh
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Rational.Base using (ℚ; ½; _+_; _-_; _*_; _≤_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as Q
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)

affine : ℚ → ℚ → ℚ → ℚ
affine α β u = α + β * u

-- f agrees with an affine function on the closed interval [a, b].
AffineOn : ℚ → ℚ → (ℚ → ℚ) → Set
AffineOn a b f = Σ ℚ λ α → Σ ℚ λ β → ∀ u → a ≤ u → u ≤ b → f u ≡ affine α β u

-- f is affine on each cell of the mesh.
Affine : ∀ {a b} → Mesh a b → (ℚ → ℚ) → Set
Affine {a} {b} (cell _) f = AffineOn a b f
Affine (join t u) f = Affine t f × Affine u f

private
  barycentre : ∀ a q b α β →
    (q - a) * (α + β * (½ * (a + q))) + (b - q) * (α + β * (½ * (q + b))) ≡
    (b - a) * (α + β * (½ * (a + b)))
  barycentre = solve-∀

  restrict : ∀ {a b c d f} → a ≤ c → d ≤ b → AffineOn a b f → AffineOn c d f
  restrict ac db (α , β , h) = α , β , λ u cu ud → h u (Q.≤-trans ac cu) (Q.≤-trans ud db)

  mid-in : ∀ {a b c d} → a ≤ c → c ≤ d → d ≤ b → (a ≤ mid c d) × (mid c d ≤ b)
  mid-in ac cd db with midpoint cd
  ... | l , r = Q.≤-trans ac l , Q.≤-trans r db

-- An affine function on [a, b] has the single-cell area on every mesh.
area-affine : ∀ {a b} (t : Mesh a b) α β →
  area t (affine α β) ≡ (b - a) * affine α β (mid a b)
area-affine (cell _) α β = refl
area-affine (join {a} {b} {c} t u) α β =
  trans (cong₂ _+_ (area-affine t α β) (area-affine u α β)) (barycentre a b c α β)

-- The same for a function that is affine only on [a, b].
area-affine-on : ∀ {a b} (t : Mesh a b) {f} → AffineOn a b f →
  area t f ≡ (b - a) * f (mid a b)
area-affine-on {a} {b} t {f} (α , β , h) =
  trans (along t Q.≤-refl Q.≤-refl)
    (trans (area-affine t α β)
      (cong ((b - a) *_) (sym (h (mid a b) (proj₁ (midpoint (ordered t))) (proj₂ (midpoint (ordered t)))))))
  where
  along : ∀ {c d} (s : Mesh c d) → a ≤ c → d ≤ b → area s f ≡ area s (affine α β)
  along {c} {d} (cell cd) ac db with mid-in ac cd db
  ... | l , r = cong ((d - c) *_) (h (mid c d) l r)
  along (join s s′) ac db =
    cong₂ _+_ (along s ac (Q.≤-trans (ordered s′) db)) (along s′ (Q.≤-trans ac (ordered s)) db)

-- Inserting a point keeps f affine on every cell.
affine-insert : ∀ {a b} q (t : Mesh a b) {f} → Affine t f → Affine (insert q t) f
affine-insert {a} {b} q (cell h) A with q Q.≤? a
... | yes _ = A
... | no aq with b Q.≤? q
...   | yes _ = A
...   | no qb = restrict Q.≤-refl (Q.<⇒≤ (Q.≰⇒> qb)) A , restrict (Q.<⇒≤ (Q.≰⇒> aq)) Q.≤-refl A
affine-insert q (join {b = c} t u) (At , Au) with Q.≤-total q c
... | inj₁ _ = affine-insert q t At , Au
... | inj₂ _ = At , affine-insert q u Au

-- Theorem: refinement at one point preserves the area.
refine : ∀ {a b} q (t : Mesh a b) {f} → Affine t f → area (insert q t) f ≡ area t f
refine {a} {b} q (cell h) {f} A with q Q.≤? a
... | yes _ = refl
... | no aq with b Q.≤? q
...   | yes _ = refl
...   | no qb = area-affine-on (join (cell aq′) (cell qb′)) A
  where
  aq′ = Q.<⇒≤ (Q.≰⇒> aq)
  qb′ = Q.<⇒≤ (Q.≰⇒> qb)
refine q (join {b = c} t u) {f} (At , Au) with Q.≤-total q c
... | inj₁ _ = cong (_+ area u f) (refine q t At)
... | inj₂ _ = cong (area t f +_) (refine q u Au)

-- Theorem: adding the crossings of another query preserves the area.
refine-list : ∀ {a b} (h : a ≤ b) qs rs {f} → Affine (partition h rs) f →
  area (partition h (qs ++ rs)) f ≡ area (partition h rs) f
refine-list h [] rs A = refl
refine-list h (q ∷ qs) rs {f} A =
  trans (refine q (partition h (qs ++ rs)) (affine-list qs)) (refine-list h qs rs A)
  where
  affine-list : ∀ ps → Affine (partition h (ps ++ rs)) f
  affine-list [] = A
  affine-list (p ∷ ps) = affine-insert p (partition h (ps ++ rs)) (affine-list ps)
