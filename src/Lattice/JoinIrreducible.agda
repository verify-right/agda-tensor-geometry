{-# OPTIONS --safe --without-K #-}
-- Join-irreducibles of a finite lattice and Birkhoff spanning.
--
-- L is a lattice with bottom ⊥, decidable order and a finite enumeration `elem : Fin N → A` of all elements.
-- `⋁[ P ]` is the join of the enumerated elements satisfying a decidable predicate (⊥ if none). The lower part
-- X⁻ = ⋁{Y | Y < X} (`lower`) and X is join-irreducible (`JI`) when X ≰ X⁻ (so ⊥ is not join-irreducible).
-- `span`: every X is below the join of the join-irreducibles below it, X ≤ ⋁{J ∈ JI | J ≤ X} (the reverse holds
-- trivially), by induction on a strict valuation (`Lattice.Valued`). No distributivity is needed here.
-- Reference: B. A. Davey, H. A. Priestley, Introduction to Lattices and Order, 2nd ed., Cambridge University Press,
-- 2002, Lemma 2.45 (every element of a finite lattice is a join of join-irreducibles).
open import Relation.Binary.Lattice.Bundles using (Lattice)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
module Lattice.JoinIrreducible {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂)
  (⊥ : Lattice.Carrier L) (⊥-min : ∀ x → Lattice._≤_ L ⊥ x)
  (_≤?_ : ∀ x y → Dec (Lattice._≤_ L x y))
  (N : ℕ) (elem : Fin N → Lattice.Carrier L) (complete : ∀ x → Σ[ k ∈ Fin N ] Lattice._≈_ L (elem k) x) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (zero; suc) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using () renaming (zero to f0; suc to fs)


open import Data.Empty using (⊥-elim)
open import Lattice.Valued L using (Valuation; Strict)

-- Strict order.
_<L_ : A → A → Set ℓ₂
x <L y = x ≤ y × ¬ (y ≤ x)

_<?_ : ∀ x y → Dec (x <L y)
x <? y with x ≤? y | y ≤? x
... | no n | _ = no (λ (l , _) → n l)
... | yes l | yes g = no (λ (_ , ng) → ng g)
... | yes l | no ng = yes (l , ng)

-- Finite joins over decidable predicates.
join : ∀ n → (Fin n → A) → ∀ {q} {Q : Fin n → Set q} → (∀ k → Dec (Q k)) → A
join zero f Q? = ⊥
join (suc n) f Q? with Q? f0
... | yes _ = f f0 ∨ join n (λ k → f (fs k)) (λ k → Q? (fs k))
... | no _ = join n (λ k → f (fs k)) (λ k → Q? (fs k))

join-upper : ∀ n (f : Fin n → A) {q} {Q : Fin n → Set q} (Q? : ∀ k → Dec (Q k)) k → Q k → f k ≤ join n f Q?
join-upper (suc n) f Q? f0 qk with Q? f0
... | yes _ = x≤x∨y _ _
... | no nq = ⊥-elim (nq qk)
join-upper (suc n) f Q? (fs k) qk with Q? f0
... | yes _ = trans (join-upper n (λ k → f (fs k)) (λ k → Q? (fs k)) k qk) (y≤x∨y _ _)
... | no _ = join-upper n (λ k → f (fs k)) (λ k → Q? (fs k)) k qk

join-least : ∀ n (f : Fin n → A) {q} {Q : Fin n → Set q} (Q? : ∀ k → Dec (Q k)) z → (∀ k → Q k → f k ≤ z) → join n f Q? ≤ z
join-least zero f Q? z ub = ⊥-min z
join-least (suc n) f Q? z ub with Q? f0
... | yes q = ∨-least (ub f0 q) (join-least n (λ k → f (fs k)) (λ k → Q? (fs k)) z (λ k → ub (fs k)))
... | no _ = join-least n (λ k → f (fs k)) (λ k → Q? (fs k)) z (λ k → ub (fs k))

⋁[_] : ∀ {q} {Q : Fin N → Set q} → (∀ k → Dec (Q k)) → A
⋁[ Q? ] = join N elem Q?

-- Lower part and join-irreducibility.
lower : A → A
lower x = ⋁[ (λ k → elem k <? x) ]

JI : A → Set ℓ₂
JI x = ¬ (x ≤ lower x)

JI? : ∀ x → Dec (JI x)
JI? x with x ≤? lower x
... | yes l = no (λ n → n l)
... | no n = yes n

-- The join of the join-irreducibles below x.
jiBelow : A → A
jiBelow x = ⋁[ (λ k → JI? (elem k) ×? (elem k ≤? x)) ]
  where open import Relation.Nullary.Decidable.Core using (_×?_)

-- Monotonicity of the lower part and of jiBelow.
lower-mono : ∀ {x y} → x ≤ y → lower x ≤ lower y
lower-mono {x} {y} x≤y = join-least N elem _ (lower y) (λ k (k≤x , x≰k) →
  join-upper N elem (λ k → elem k <? y) k (trans k≤x x≤y , λ y≤k → x≰k (trans x≤y y≤k)))

JI-resp : ∀ {x y} → x ≈ y → JI x → JI y
JI-resp {x} {y} e jx y≤ly = jx (trans (reflexive e) (trans y≤ly (lower-mono (reflexive (Eq.sym e)))))

jiBelow-mono : ∀ {x y} → x ≤ y → jiBelow x ≤ jiBelow y
jiBelow-mono {x} {y} x≤y = join-least N elem _ (jiBelow y) (λ k (j , k≤x) → join-upper N elem _ k (j , trans k≤x x≤y))

module Span (V : Valuation) (strict : Strict V) where
  open Valuation V

  val-< : ∀ {x y} → x <L y → val x <ₙ val y
  val-< {x} {y} (x≤y , y≰x) = ℕP.≤∧≢⇒< (val-mono x≤y) (λ e → y≰x (reflexive (Eq.sym (strict x≤y e))))

  decide : ∀ x → ¬ JI x → x ≤ lower x
  decide x n with x ≤? lower x
  ... | yes l = l
  ... | no nl = ⊥-elim (n nl)

  span′ : ∀ n x → val x ≤ₙ n → x ≤ jiBelow x
  below : ∀ n x → val x ≤ₙ n → ∀ k → elem k <L x → elem k ≤ jiBelow x

  span′ n x bound with JI? x
  ... | yes jx = let (k , ek) = complete x in
      trans (reflexive (Eq.sym ek)) (join-upper N elem _ k (JI-resp (Eq.sym ek) jx , reflexive ek))
  ... | no njx = trans (decide x njx) (join-least N elem _ (jiBelow x) (below n x bound))

  below zero x bound k k<x = ⊥-elim (ℕP.n≮0 (ℕP.<-≤-trans (val-< k<x) bound))
  below (suc n) x bound k k<x =
    trans (span′ n (elem k) (ℕP.≤-pred (ℕP.<-≤-trans (val-< k<x) bound))) (jiBelow-mono (proj₁ k<x))

  span : ∀ x → x ≤ jiBelow x
  span x = span′ (val x) x ℕP.≤-refl

-- Induction over finite joins: a property of ⊥ closed under ∨ holds for every finite join of elements having it.
join-ind : ∀ {p} (G : A → Set p) → G ⊥ → (∀ a b → G a → G b → G (a ∨ b)) →
  ∀ n (f : Fin n → A) {q} {Q : Fin n → Set q} (Q? : ∀ k → Dec (Q k)) → (∀ k → Q k → G (f k)) → G (join n f Q?)
join-ind G g⊥ g∨ zero f Q? gf = g⊥
join-ind G g⊥ g∨ (suc n) f Q? gf with Q? f0
... | yes q = g∨ _ _ (gf f0 q) (join-ind G g⊥ g∨ n (λ k → f (fs k)) (λ k → Q? (fs k)) (λ k → gf (fs k)))
... | no _ = join-ind G g⊥ g∨ n (λ k → f (fs k)) (λ k → Q? (fs k)) (λ k → gf (fs k))

-- The same for the lower part x⁻, stated with `lower` so that instances need not unfold it.
lower-ind : ∀ {p} (G : A → Set p) → G ⊥ → (∀ a b → G a → G b → G (a ∨ b)) →
  ∀ x → (∀ k → elem k <L x → G (elem k)) → G (lower x)
lower-ind G g⊥ g∨ x gk = join-ind G g⊥ g∨ N elem (λ k → elem k <? x) gk
