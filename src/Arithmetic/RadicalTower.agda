{-# OPTIONS --safe --without-K #-}
-- The radical tower ℚ[√d₁]…[√dₙ]: iterated quadratic extensions of ℚ.
--
-- `Tower ds` is a commutative ring (Arithmetic.QuadraticDouble), so + , -, ·
-- and every ring law are available, and ℚ embeds by `inj`. The element
-- `rt d` squares to d, and for a positive integer n the element
-- `√ n = root n · rt (sf n)` squares to n (Arithmetic.Squarefree), which is
-- the rewrite √d √d = d and √(k² m) = k √m used for length computations.
--
-- Equality is componentwise equality of rational coordinates (`≋`). This is
-- the equality of the formal tower. That it agrees with equality of real
-- numbers requires the linear independence of the square roots of
-- squarefree integers over ℚ; it is not proved here.
module Arithmetic.RadicalTower where

open import Algebra.Bundles using (CommutativeRing)
import Arithmetic.QuadraticDouble as QD
open import Arithmetic.Squarefree using (sf; sf-factor; decompose; Decomp)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as Q
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong₂; sym; trans; cong)
open import Data.Rational.Tactic.RingSolver using (solve-∀)

ℚ-ring : CommutativeRing 0ℓ 0ℓ
ℚ-ring = Q.+-*-commutativeRing

ℕ→ℚ : ℕ → ℚ
ℕ→ℚ zero    = 0ℚ
ℕ→ℚ (suc n) = 1ℚ +ℚ ℕ→ℚ n

-- Tower of radicands: head is the outermost extension.
Tower : List ℕ → CommutativeRing 0ℓ 0ℓ

-- ℚ ⊂ Tower ds.
inj : ∀ ds → ℚ → CommutativeRing.Carrier (Tower ds)

Tower []       = ℚ-ring
Tower (d ∷ ds) = QD.quadraticRing (Tower ds) (inj ds (ℕ→ℚ d))

inj []       q = q
inj (d ∷ ds) q = QD.embed (Tower ds) (inj ds (ℕ→ℚ d)) (inj ds q)

ℕ→ℚ-+ : ∀ a b → ℕ→ℚ (a ℕ.+ b) ≡ ℕ→ℚ a +ℚ ℕ→ℚ b
ℕ→ℚ-+ zero b = sym (Q.+-identityˡ (ℕ→ℚ b))
ℕ→ℚ-+ (suc a) b = trans (cong (1ℚ +ℚ_) (ℕ→ℚ-+ a b)) (sym (Q.+-assoc 1ℚ (ℕ→ℚ a) (ℕ→ℚ b)))

ℕ→ℚ-* : ∀ a b → ℕ→ℚ (a ℕ.* b) ≡ ℕ→ℚ a *ℚ ℕ→ℚ b
ℕ→ℚ-* zero b = sym (Q.*-zeroˡ (ℕ→ℚ b))
ℕ→ℚ-* (suc a) b = trans (ℕ→ℚ-+ b (a ℕ.* b))
  (trans (cong (ℕ→ℚ b +ℚ_) (ℕ→ℚ-* a b)) (lem (ℕ→ℚ a) (ℕ→ℚ b)))
  where lem : ∀ x y → y +ℚ x *ℚ y ≡ (1ℚ +ℚ x) *ℚ y
        lem = solve-∀

private module T (ds : List ℕ) = CommutativeRing (Tower ds)

-- ℚ embeds as a ring.
inj-+ : ∀ ds p q → T._≈_ ds (inj ds (p +ℚ q)) (T._+_ ds (inj ds p) (inj ds q))
inj-+ []       p q = refl
inj-+ (d ∷ ds) p q = inj-+ ds p q , T.sym ds (T.+-identityˡ ds (T.0# ds))

inj-* : ∀ ds p q → T._≈_ ds (inj ds (p *ℚ q)) (T._*_ ds (inj ds p) (inj ds q))
private
  import Ring.IntegerSolver as IS
  module S (ds : List ℕ) = IS (Tower ds)

inj-* []       p q = refl
inj-* (d ∷ ds) p q =
  T.trans ds (inj-* ds p q) (T.sym ds (S.solve ds 3
    (λ D a b → a :* b :+ D :* (con (+ 0) :* con (+ 0)) := a :* b) (T.refl ds) (inj ds (ℕ→ℚ d)) (inj ds p) (inj ds q)))
  , T.sym ds (S.solve ds 2
    (λ a b → a :* con (+ 0) :+ con (+ 0) :* b := con (+ 0)) (T.refl ds) (inj ds p) (inj ds q))
  where open S ds using (_:*_; _:+_; _:=_; con)

-- √d: the adjoined root, with √d · √d = d.
rt : ∀ ds d → CommutativeRing.Carrier (Tower (d ∷ ds))
rt ds d = QD._+√_ (T.0# ds) (T.1# ds)

rt-sq : ∀ ds d → T._≈_ (d ∷ ds) (T._*_ (d ∷ ds) (rt ds d) (rt ds d)) (inj (d ∷ ds) (ℕ→ℚ d))
rt-sq ds d =
  S.solve ds 1 (λ D → con (+ 0) :* con (+ 0) :+ D :* (con (+ 1) :* con (+ 1)) := D) (T.refl ds) (inj ds (ℕ→ℚ d))
  , S.solve ds 0 (con (+ 0) :* con (+ 1) :+ con (+ 1) :* con (+ 0) := con (+ 0)) (T.refl ds)
  where open S ds using (_:*_; _:+_; _:=_; con)

-- √n = root n · √(sf n) for n > 0, where n = (root n)² · sf n.
module _ (ds : List ℕ) (n : ℕ) (p : n ≢ 0) where
  private
    D = decompose n p
    r = Decomp.root D
    f = sf n p
    ts = f ∷ ds
    module U = CommutativeRing (Tower ts)

  √ : U.Carrier
  √ = inj ts (ℕ→ℚ r) U.* rt ds f

  √-sq : √ U.* √ U.≈ inj ts (ℕ→ℚ n)
  √-sq = U.trans (S.solve ts 2 (λ a b → (a :* b) :* (a :* b) := (a :* a) :* (b :* b)) U.refl (inj ts (ℕ→ℚ r)) (rt ds f))
    (U.trans (U.*-cong (U.sym (inj-* ts (ℕ→ℚ r) (ℕ→ℚ r))) (rt-sq ds f))
      (U.trans (U.sym (inj-* ts (ℕ→ℚ r *ℚ ℕ→ℚ r) (ℕ→ℚ f)))
        (U.reflexive (cong (inj ts) (trans (sym (cong₂ _*ℚ_ (ℕ→ℚ-* r r) refl)) (trans (sym (ℕ→ℚ-* (r ℕ.* r) f)) (cong ℕ→ℚ (sym (sf-factor n p)))))))))
    where open S ts using (_:*_; _:=_)
