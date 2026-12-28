{-# OPTIONS --safe --without-K #-}
-- The torsion subgroup of an abelian group G: the elements x with (k+1)·x = 0 for some k.
--
--   `torsion`        the subgroup, with the equality of G;
--   `order-iso`      a bijection of setoids G → H carries exactly h classes to exactly h classes;
--   `inverse`        the inverse of an isomorphism;
--   `torsion-order`  an isomorphism G ≅ H gives |Tor G| = |Tor H|.
--
-- Reference: S. Lang, Algebra, Ch. I §8.
module Group.Torsion where

open import Level using (Level; _⊔_)
open import Algebra.Bundles using (AbelianGroup)
open import Algebra.Morphism.Bundles using (GroupHomomorphism)
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl)
open import Group.ExactIndex using (Order; order)
import Algebra.Properties.Monoid.Mult as Mult
import Algebra.Properties.CommutativeMonoid.Mult as CMult
import Algebra.Properties.AbelianGroup as AG

private
  variable a b α β : Level

module _ (G : AbelianGroup a α) where
  open AbelianGroup G renaming (refl to ≈-refl; sym to ≈-sym; trans to ≈-trans)
  open Mult monoid using (_×_; ×-congʳ; ×-assocˡ; ×-congˡ)
  open CMult commutativeMonoid using (×-distrib-+)
  open import Data.Nat.Properties using (*-comm)

  Torsion : Carrier → Set α
  Torsion x = ∃ λ k → suc k × x ≈ ε

  private
    ×-ε : ∀ n → n × ε ≈ ε
    ×-ε zero = ≈-refl
    ×-ε (suc n) = ≈-trans (identityˡ _) (×-ε n)

    kill : ∀ n k x → k × x ≈ ε → (n N.* k) × x ≈ ε
    kill n k x e = ≈-trans (≈-sym (×-assocˡ x n k)) (≈-trans (×-congʳ n e) (×-ε n))

    add : ∀ x y → Torsion x → Torsion y → Torsion (x ∙ y)
    add x y (k , e) (l , f) = l N.+ k N.* suc l ,
      ≈-trans (×-distrib-+ x y (suc k N.* suc l))
        (≈-trans (∙-cong (≈-trans (×-congˡ {x} (*-comm (suc k) (suc l))) (kill (suc l) (suc k) x e))
                         (kill (suc k) (suc l) y f))
          (identityˡ ε))

    ×-⁻¹ : ∀ n x → n × (x ⁻¹) ≈ (n × x) ⁻¹
    ×-⁻¹ zero x = ≈-sym (AG.ε⁻¹≈ε G)
    ×-⁻¹ (suc n) x = ≈-trans (∙-congˡ (×-⁻¹ n x)) (AG.⁻¹-∙-comm G x (n × x))

    neg : ∀ x → Torsion x → Torsion (x ⁻¹)
    neg x (k , e) = k , ≈-trans (×-⁻¹ (suc k) x) (≈-trans (⁻¹-cong e) (AG.ε⁻¹≈ε G))

  torsion : AbelianGroup (a ⊔ α) α
  torsion = record
    { Carrier = ∃ Torsion
    ; _≈_ = λ x y → proj₁ x ≈ proj₁ y
    ; _∙_ = λ x y → proj₁ x ∙ proj₁ y , add (proj₁ x) (proj₁ y) (proj₂ x) (proj₂ y)
    ; ε = ε , 0 , identityʳ ε
    ; _⁻¹ = λ x → proj₁ x ⁻¹ , neg (proj₁ x) (proj₂ x)
    ; isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans }
              ; ∙-cong = ∙-cong }
            ; assoc = λ x y z → assoc (proj₁ x) (proj₁ y) (proj₁ z) }
          ; identity = (λ x → identityˡ (proj₁ x)) , (λ x → identityʳ (proj₁ x)) }
        ; inverse = (λ x → inverseˡ (proj₁ x)) , (λ x → inverseʳ (proj₁ x))
        ; ⁻¹-cong = ⁻¹-cong }
      ; comm = λ x y → comm (proj₁ x) (proj₁ y) }
    }

TorsionOrder : AbelianGroup a α → ℕ → Set (a ⊔ α)
TorsionOrder G h = Order (AbelianGroup.group (torsion G)) h

-- A homomorphism that reflects equality and reaches every class.
record Iso (G : AbelianGroup a α) (H : AbelianGroup b β) : Set (a ⊔ b ⊔ α ⊔ β) where
  private
    module G = AbelianGroup G
    module H = AbelianGroup H
  field
    hom : GroupHomomorphism G.rawGroup H.rawGroup
  open GroupHomomorphism hom public using (⟦_⟧; ⟦⟧-cong; homo; ε-homo)
  field
    reflect : ∀ {x y} → ⟦ x ⟧ H.≈ ⟦ y ⟧ → x G.≈ y
    onto : ∀ y → ∃ λ x → y H.≈ ⟦ x ⟧

inverse : {G : AbelianGroup a α} {H : AbelianGroup b β} → Iso G H → Iso H G
inverse {G = G} {H = H} i = record
  { hom = record
    { ⟦_⟧ = back
    ; isGroupHomomorphism = record
      { isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record
            { cong = λ {y} {z} e → reflect (H.trans (H.sym (hit y)) (H.trans e (hit z))) }
          ; homo = λ y z → reflect (H.trans (H.sym (hit (y H.∙ z)))
              (H.trans (H.∙-cong (hit y) (hit z)) (H.sym (homo (back y) (back z))))) }
        ; ε-homo = reflect (H.trans (H.sym (hit H.ε)) (H.sym ε-homo)) }
      ; ⁻¹-homo = λ y → reflect (H.trans (H.sym (hit (y H.⁻¹)))
          (H.trans (H.⁻¹-cong (hit y)) (H.sym (GroupHomomorphism.⁻¹-homo hom (back y))))) } }
  ; reflect = λ {y} {z} e → H.trans (hit y) (H.trans (⟦⟧-cong e) (H.sym (hit z)))
  ; onto = λ x → ⟦ x ⟧ , reflect (hit ⟦ x ⟧)
  }
  where
  module G = AbelianGroup G
  module H = AbelianGroup H
  open Iso i
  back : H.Carrier → G.Carrier
  back y = proj₁ (onto y)
  hit : ∀ y → y H.≈ ⟦ back y ⟧
  hit y = proj₂ (onto y)

module _ {G : AbelianGroup a α} {H : AbelianGroup b β} (i : Iso G H) where
  private
    module G = AbelianGroup G
    module H = AbelianGroup H
    module MG = Mult G.monoid
    module MH = Mult H.monoid
  open Iso i

  order-iso : ∀ {h} → Order G.group h → Order H.group h
  order-iso (order rep covers unique) = order (λ j → ⟦ rep j ⟧)
    (λ y → let x , e = onto y ; j , f = covers x in j , H.trans e (⟦⟧-cong f))
    (λ j k e → unique j k (reflect e))

  private
    ×-homo : ∀ n x → ⟦ n MG.× x ⟧ H.≈ n MH.× ⟦ x ⟧
    ×-homo zero x = ε-homo
    ×-homo (suc n) x = H.trans (homo x (n MG.× x)) (H.∙-congˡ (×-homo n x))

    push : ∀ x → Torsion G x → Torsion H ⟦ x ⟧
    push x (k , e) = k , H.trans (H.sym (×-homo (suc k) x)) (H.trans (⟦⟧-cong e) ε-homo)

    pull : ∀ x → Torsion H ⟦ x ⟧ → Torsion G x
    pull x (k , e) = k , reflect (H.trans (×-homo (suc k) x) (H.trans e (H.sym ε-homo)))

  torsion-order : ∀ {h} → TorsionOrder G h → TorsionOrder H h
  torsion-order (order rep covers unique) = order
    (λ j → ⟦ proj₁ (rep j) ⟧ , push (proj₁ (rep j)) (proj₂ (rep j)))
    (λ y → let x , e = onto (proj₁ y)
               j , f = covers (x , pull x (transport e (proj₂ y)))
           in j , H.trans e (⟦⟧-cong f))
    (λ j k e → unique j k (reflect e))
    where
    transport : ∀ {y z} → y H.≈ z → Torsion H y → Torsion H z
    transport e (k , t) = k , H.trans (MH.×-congʳ (suc k) (H.sym e)) t
