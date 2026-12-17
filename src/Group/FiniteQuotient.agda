{-# OPTIONS --safe --without-K #-}
-- A finite list that covers a decidable setoid can be compressed to
-- one representative per class. Apply this to cosets of a finite image.
module Group.FiniteQuotient where

open import Algebra.Bundles using (Group; AbelianGroup)
open import Algebra.Morphism.Bundles using (GroupHomomorphism)
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (_≟_; any?; combine-remQuot; remQuot-combine)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂; uncurry)
open import Data.Bool.Base using (Bool; true)
open import Data.Maybe.Properties using (just-injective)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; cong; cong₂)
open import Relation.Difunctional using (Difunctional; classes; module Classes)
open import Group.ExactIndex using (Order; order; order-unique)
import Group.ImageQuotient
import Algebra.Properties.Group

private
  sound : ∀ {ℓ} {P : Set ℓ} (d : Dec P) → does d ≡ true → P
  sound (yes p) _ = p

  complete : ∀ {ℓ} {P : Set ℓ} (d : Dec P) → P → does d ≡ true
  complete (yes _) _ = refl
  complete (no ¬p) p = ⊥-elim (¬p p)

module _ {a ℓ} {G : Group a ℓ} where
  private module G = Group G

  decide : ∀ {n} → Order G n → ∀ x y → Dec (x G.≈ y)
  decide (order f cover uniq) x y with proj₁ (cover x) ≟ proj₁ (cover y)
  ... | yes e = yes (G.trans (proj₂ (cover x))
    (G.trans (G.reflexive (cong f e)) (G.sym (proj₂ (cover y)))))
  ... | no bad = no λ e → bad (uniq _ _ (G.trans (G.sym (proj₂ (cover x))) (G.trans e (proj₂ (cover y)))))

  compress : ∀ {n} (f : Fin n → G.Carrier) → (∀ x → ∃ λ i → x G.≈ f i) →
    (∀ x y → Dec (x G.≈ y)) → ∃ λ k → Order G k
  compress {n} f cover dec = C.n , order (λ i → f (C.u i)) hit unique
    where
    R : Fin n → Fin n → Bool
    R i j = does (dec (f i) (f j))

    read : ∀ i j → R i j ≡ true → f i G.≈ f j
    read i j = sound (dec (f i) (f j))

    write : ∀ i j → f i G.≈ f j → R i j ≡ true
    write i j = complete (dec (f i) (f j))

    dif : Difunctional R
    dif {i} {j} {u} {v} a b c = write i v
      (G.trans (read i u a) (G.trans (G.sym (read j u b)) (read j v c)))

    module C = Classes (classes R dif)

    hit : ∀ x → ∃ λ i → x G.≈ f (C.u i)
    hit x = let i , e = cover x
                j , _ , r = C.iff⇒ {i} {i} (write i i G.refl)
            in j , G.trans e (G.sym (read (C.u j) i (C.⇐iff (C.πu j) r)))

    unique : ∀ i j → f (C.u i) G.≈ f (C.u j) → i ≡ j
    unique i j e = let a , p , r = C.iff⇒ {C.u i} {C.u j} (write _ _ e)
                       b , q , s = C.iff⇒ {C.u j} {C.u j} (write _ _ G.refl)
                   in just-injective (E.trans (E.sym (C.πu i))
                        (E.trans p (E.trans (E.trans (E.sym r) s) (E.trans (E.sym q) (C.πu j)))))

module Cosets {a b α β} (G : Group a α) (H : AbelianGroup b β)
  (φ : GroupHomomorphism (Group.rawGroup G) (AbelianGroup.rawGroup H))
  {m n} (ambient : Order (AbelianGroup.group H) m)
  (u : Fin n → Group.Carrier G)
  (cover : ∀ x → ∃ λ i → AbelianGroup._≈_ H (GroupHomomorphism.⟦_⟧ φ x) (GroupHomomorphism.⟦_⟧ φ (u i)))
  (unique : ∀ i j → AbelianGroup._≈_ H (GroupHomomorphism.⟦_⟧ φ (u i))
    (GroupHomomorphism.⟦_⟧ φ (u j)) → i ≡ j) where
  private
    module H = AbelianGroup H
    module P = GroupHomomorphism φ
    module Q = Group.ImageQuotient G H φ
    module L = Group Q.quotient
    module A = Order ambient
    module HP = Algebra.Properties.Group H.group
    f = P.⟦_⟧

    test : ∀ x y → Dec (x Q.∼ y)
    test x y with any? (λ i → decide ambient x (f (u i) H.∙ y))
    ... | yes (i , e) = yes (u i , e)
    ... | no bad = no λ { (z , e) → bad (proj₁ (cover z) , H.trans e (H.∙-congʳ (proj₂ (cover z)))) }

    enumerate : ∃ λ k → Order Q.quotient k
    enumerate = compress {G = Q.quotient} A.rep
      (λ x → proj₁ (A.covers x) , Q.embed (proj₂ (A.covers x))) test

  size : ℕ
  size = proj₁ enumerate

  quotient-order : Order Q.quotient size
  quotient-order = proj₂ enumerate

  -- A representative of the image and a representative of its coset
  -- determine a unique ambient class.
  product-for : ∀ {k} → Order Q.quotient k → n * k ≡ m
  product-for {k′} reps = order-unique (order g hit separate) ambient
    where
    module C = Order reps

    pair : Fin n → Fin k′ → H.Carrier
    pair i j = f (u i) H.∙ C.rep j

    g : Fin (n * k′) → H.Carrier
    g k = uncurry pair (remQuot {n} k′ k)

    hit : ∀ x → ∃ λ k → x H.≈ g k
    hit x = let j , z , e = C.covers x
                i , d = cover z
            in combine i j , H.trans e (H.trans (H.∙-congʳ d)
              (H.reflexive (cong (uncurry pair) (E.sym (remQuot-combine i j)))))

    inject : ∀ i j s t → pair i j H.≈ pair s t → combine i j ≡ combine s t
    inject i j s t e with C.unique j t (L.trans (L.sym (u i , H.refl)) (L.trans (Q.embed e) (u s , H.refl)))
    ... | refl = cong₂ combine (unique i s (HP.∙-cancelʳ _ _ _ e)) refl

    separate : ∀ i j → g i H.≈ g j → i ≡ j
    separate i j e = E.trans (E.sym (combine-remQuot {n} k′ i))
      (E.trans (uncurry (λ a b → uncurry (inject a b) (remQuot {n} k′ j))
        (remQuot {n} k′ i) e) (combine-remQuot {n} k′ j))

  product : n * size ≡ m
  product = product-for quotient-order
