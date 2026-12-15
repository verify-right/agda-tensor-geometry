{-# OPTIONS --safe --without-K #-}
-- Difunctional relations are equality-of-class relations.
--
-- A finite relation R ⊆ Fin a × Fin b (given by a Boolean table) is *difunctional* if
--     R x y ∧ R x′ y ∧ R x′ y′ ⇒ R x y′.
-- Then the supported rows and columns split into n classes and
--     R x y  ⇔  π x = ρ y = just k   for some k < n,
-- with π, ρ partial labels (`nothing` on isolated rows or columns) and explicit
-- representatives u k (a row) and v k (a column) of each class: π (u k) = just k = ρ (v k).
-- Construction: a row x is labelled by its first neighbour y; a column y by the label of its first
-- neighbour row (these agree: two rows sharing a column have equal supports by
-- difunctionality); labels are compressed to Fin n by `Finite.Enum`.
-- Used for the rank of relation indicators (Tensor.PartialEqualityRank in agda-linear-algebra).
module Relation.Difunctional where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Finite.First
open import Finite.Enum

module _ {a b : ℕ} (R : Fin a → Fin b → Bool) where

  Difunctional : Set
  Difunctional = ∀ {x x′ y y′} → R x y ≡ true → R x′ y ≡ true → R x′ y′ ≡ true → R x y′ ≡ true

  record Classes : Set where
    field
      n   : ℕ
      π   : Fin a → Maybe (Fin n)
      ρ   : Fin b → Maybe (Fin n)
      u   : Fin n → Fin a
      v   : Fin n → Fin b
      πu  : ∀ k → π (u k) ≡ just k
      ρv  : ∀ k → ρ (v k) ≡ just k
      iff⇒ : ∀ {x y} → R x y ≡ true → Σ (Fin n) (λ k → π x ≡ just k × ρ y ≡ just k)
      ⇐iff : ∀ {x y k} → π x ≡ just k → ρ y ≡ just k → R x y ≡ true

  private
    bindM : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
    bindM nothing  f = nothing
    bindM (just z) f = f z

    bind-just : ∀ {A B : Set} (m : Maybe A) (f : A → Maybe B) {k} → bindM m f ≡ just k →
      Σ A (λ z → m ≡ just z × f z ≡ just k)
    bind-just (just z) f eq = z , refl , eq

    isEq : Maybe (Fin b) → Fin b → Bool
    isEq nothing  _ = false
    isEq (just z) y = does (z ≟ y)

    isEq-sound : ∀ m {y} → isEq m y ≡ true → m ≡ just y
    isEq-sound (just z) {y} h with z ≟ y
    ... | yes refl = refl

    isEq-complete : ∀ m {y} → m ≡ just y → isEq m y ≡ true
    isEq-complete .(just y) {y} refl with y ≟ y
    ... | yes _ = refl
    ... | no ¬p with () ← ¬p refl

    iff⇒≡ : ∀ {p q : Bool} → (p ≡ true → q ≡ true) → (q ≡ true → p ≡ true) → p ≡ q
    iff⇒≡ {true}  {true}  _ _ = refl
    iff⇒≡ {true}  {false} f _ with () ← f refl
    iff⇒≡ {false} {true}  _ g with () ← g refl
    iff⇒≡ {false} {false} _ _ = refl

  module _ (D : Difunctional) where

    ln : Fin a → Maybe (Fin b)
    ln x = first (R x)

    col : Fin b → Maybe (Fin a)
    col y = first (λ x → R x y)

    -- Two rows sharing a column have equal first neighbours.
    ln-eq : ∀ {x x₀ y} → R x y ≡ true → R x₀ y ≡ true → ln x ≡ ln x₀
    ln-eq {x} {x₀} {y} h h₀ = first-cong λ y′ →
      iff⇒≡ (λ r → D h₀ h r) (λ r → D h h₀ r)

    Occ : Fin b → Bool
    Occ y1 with col y1
    ... | nothing = false
    ... | just x₀ = isEq (ln x₀) y1

    Occ-sound : ∀ {y1} → Occ y1 ≡ true → Σ (Fin a) (λ x₀ → col y1 ≡ just x₀ × ln x₀ ≡ just y1)
    Occ-sound {y1} h with col y1 in c
    ... | just x₀ = x₀ , refl , isEq-sound (ln x₀) h

    Occ-complete : ∀ {y1 x₀} → col y1 ≡ just x₀ → ln x₀ ≡ just y1 → Occ y1 ≡ true
    Occ-complete {y1} {x₀} c l with col y1 | c
    ... | just .x₀ | refl = isEq-complete (ln x₀) l

    E : Enumeration Occ
    E = enum Occ
    open Enumeration E using (n; elt; in-S; inj; index)

    lift1′ : ∀ y1 (bo : Bool) → Occ y1 ≡ bo → Maybe (Fin n)
    lift1′ y1 true  eq = just (proj₁ (index y1 eq))
    lift1′ y1 false _  = nothing

    lift1 : Fin b → Maybe (Fin n)
    lift1 y1 = lift1′ y1 (Occ y1) refl

    lift1-elt : ∀ {y1 k} → lift1 y1 ≡ just k → elt k ≡ y1
    lift1-elt {y1} {k} = go (Occ y1) refl
      where
      go : ∀ bo (p : Occ y1 ≡ bo) → lift1′ y1 bo p ≡ just k → elt k ≡ y1
      go true p eq with refl ← eq = proj₂ (index y1 p)
      go false p ()

    lift1-occ : ∀ {y1} → Occ y1 ≡ true → Σ (Fin n) (λ k → lift1 y1 ≡ just k)
    lift1-occ {y1} = go (Occ y1) refl
      where
      go : ∀ bo (p : Occ y1 ≡ bo) → bo ≡ true → Σ (Fin n) (λ k → lift1′ y1 bo p ≡ just k)
      go true p _ = _ , refl
      go false _ ()

    π : Fin a → Maybe (Fin n)
    π x = bindM (ln x) lift1

    ρ : Fin b → Maybe (Fin n)
    ρ y = bindM (bindM (col y) ln) lift1

    -- The class data of an edge.
    edge : ∀ {x y} → R x y ≡ true →
      Σ (Fin b) λ y1 → Σ (Fin a) λ x₀ →
        ln x ≡ just y1 × col y ≡ just x₀ × ln x₀ ≡ just y1 × Occ y1 ≡ true
    edge {x} {y} h with first-complete (R x) h | first-complete (λ x′ → R x′ y) h
    ... | y1 , lx | x₀ , cy =
      y1 , x₀ , lx , cy , lx₀ , Occ-complete cx1 (trans (sym (ln-eq Rxy1 R1y1)) lx)
      where
      Rx₀y : R x₀ y ≡ true
      Rx₀y = first-sound (λ x′ → R x′ y) cy
      lx₀ : ln x₀ ≡ just y1
      lx₀ = trans (sym (ln-eq h Rx₀y)) lx
      Rxy1 : R x y1 ≡ true
      Rxy1 = first-sound (R x) lx
      x1p = first-complete (λ x′ → R x′ y1) Rxy1
      x1 = proj₁ x1p
      cx1 : col y1 ≡ just x1
      cx1 = proj₂ x1p
      R1y1 : R x1 y1 ≡ true
      R1y1 = first-sound (λ x′ → R x′ y1) cx1

    to-classes : ∀ {x y} → R x y ≡ true → Σ (Fin n) (λ k → π x ≡ just k × ρ y ≡ just k)
    to-classes {x} {y} h with edge h
    ... | y1 , x₀ , lx , cy , lx₀ , occ with lift1-occ occ
    ...   | k , lk = k , trans (cong (λ m → bindM m lift1) lx) lk
                        , trans (cong (λ m → bindM (bindM m ln) lift1) cy) (trans (cong (λ m → bindM m lift1) lx₀) lk)

    from-classes : ∀ {x y k} → π x ≡ just k → ρ y ≡ just k → R x y ≡ true
    from-classes {x} {y} {k} px py with bind-just (ln x) lift1 px | bind-just (bindM (col y) ln) lift1 py
    ... | y1 , lx , l1 | y2 , ry , l2 with bind-just (col y) ln ry
    ...   | x₀ , cy , lx₀ = D Rxy1 Rx₀y1 Rx₀y
      where
      y1≡y2 : y1 ≡ y2
      y1≡y2 = trans (sym (lift1-elt l1)) (lift1-elt l2)
      Rxy1 : R x y1 ≡ true
      Rxy1 = first-sound (R x) lx
      Rx₀y2 : R x₀ y2 ≡ true
      Rx₀y2 = first-sound (R x₀) lx₀
      Rx₀y1 : R x₀ y1 ≡ true
      Rx₀y1 = subst (λ z → R x₀ z ≡ true) (sym y1≡y2) Rx₀y2
      Rx₀y : R x₀ y ≡ true
      Rx₀y = first-sound (λ x′ → R x′ y) cy

    rep-row : Fin n → Fin a
    rep-row k = proj₁ (Occ-sound (in-S k))

    rep-lift : ∀ k → lift1 (elt k) ≡ just k
    rep-lift k with lift1-occ (in-S k)
    ... | k′ , lk′ = trans lk′ (cong just (inj (lift1-elt lk′)))

    classes : Classes
    classes = record
      { n = n ; π = π ; ρ = ρ ; u = rep-row ; v = elt
      ; πu = λ k → let _ , l = proj₂ (Occ-sound (in-S k)) in trans (cong (λ m → bindM m lift1) l) (rep-lift k)
      ; ρv = λ k → let c , l = proj₂ (Occ-sound (in-S k)) in
               trans (cong (λ m → bindM (bindM m ln) lift1) c) (trans (cong (λ m → bindM m lift1) l) (rep-lift k))
      ; iff⇒ = to-classes
      ; ⇐iff = from-classes
      }
