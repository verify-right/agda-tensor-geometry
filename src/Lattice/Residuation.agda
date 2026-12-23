{-# OPTIONS --safe --without-K #-}
-- Residuation along a join-preserving map of finite lattices.
--
-- Let α : L → M be monotone, with α(x ∨ y) ≤ α x ∨ α y and α ⊥ the least element
-- of M. For F ∈ L and B ∈ M put
--     transfer F B = ⋁ { x ≤ F | α x ≤ B },
-- the join taken over an enumeration of L. Then for every enumerated x,
--     x ≤ transfer F B  ⇔  x ≤ F ∧ α x ≤ B.                      (`residuation`)
-- So α is the left adjoint of the partial map B ↦ transfer F B on the
-- interval below F: the right adjoint of a join-preserving map exists
-- because the join of the finitely many admissible x is admissible
-- (`admissible-join`). The empty join is ⊥, which is why α ⊥ must be least.
-- Reference: G. Birkhoff, Lattice Theory, 3rd ed., AMS Colloquium Publ. 25,
--   1967, Ch. IV §5 (residuated maps; adjoint of a join-preserving map on a
--   complete lattice); constructive counterpart for an enumerated lattice.
-- `HN.MeetJoinAdjunction` treats the specific adjunctions y ↦ y ∧ b ⊣ incl and
-- incl ⊣ y ↦ y ∨ b of a fixed element, not residuation along a general map.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.Residuation {c ℓ₁ ℓ₂ c′ ℓ₁′ ℓ₂′}
  (L : Lattice c ℓ₁ ℓ₂) (M : Lattice c′ ℓ₁′ ℓ₂′) where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (_×-dec_)
open import Relation.Binary.Definitions using (Decidable)
private
  module A = Lattice L
  module B = Lattice M

module _
  (_≤?_ : Decidable A._≤_) (_≤?′_ : Decidable B._≤_)
  (⊥ : A.Carrier) (⊥-least : ∀ x → ⊥ A.≤ x)
  (α : A.Carrier → B.Carrier)
  (α-mono : ∀ {x y} → x A.≤ y → α x B.≤ α y)
  (α-∨ : ∀ x y → α (x A.∨ y) B.≤ α x B.∨ α y)
  (α-⊥ : ∀ b → α ⊥ B.≤ b)
  where

  joinList : List A.Carrier → A.Carrier
  joinList [] = ⊥
  joinList (x ∷ xs) = x A.∨ joinList xs

  ≤-joinList : ∀ {y xs} → Any (y A.≈_) xs → y A.≤ joinList xs
  ≤-joinList {y} {x ∷ xs} (here y≈x) = A.trans (A.reflexive y≈x) (A.x≤x∨y x (joinList xs))
  ≤-joinList {y} {x ∷ xs} (there h) = A.trans (≤-joinList h) (A.y≤x∨y x (joinList xs))

  joinList-least : ∀ {F xs} → All (A._≤ F) xs → joinList xs A.≤ F
  joinList-least [] = ⊥-least _
  joinList-least (p ∷ ps) = A.∨-least p (joinList-least ps)

  -- α sends the join of admissible elements below B.
  α-joinList : ∀ {b xs} → All (λ y → α y B.≤ b) xs → α (joinList xs) B.≤ b
  α-joinList [] = α-⊥ _
  α-joinList (p ∷ ps) = B.trans (α-∨ _ _) (B.∨-least p (α-joinList ps))

  module _ (F : A.Carrier) (b : B.Carrier) where

    Adm : A.Carrier → Set _
    Adm y = y A.≤ F × α y B.≤ b

    adm? : ∀ y → Dec (Adm y)
    adm? y = (y ≤? F) ×-dec (α y ≤?′ b)

    admissible : List A.Carrier → List A.Carrier
    admissible [] = []
    admissible (y ∷ ys) with adm? y
    ... | yes _ = y ∷ admissible ys
    ... | no _ = admissible ys

    admissible-all : ∀ ys → All Adm (admissible ys)
    admissible-all [] = []
    admissible-all (y ∷ ys) with adm? y
    ... | yes p = p ∷ admissible-all ys
    ... | no _ = admissible-all ys

    adm-resp : ∀ {x y} → x A.≈ y → Adm x → Adm y
    adm-resp x≈y (xF , αxb) = A.trans (A.reflexive (A.Eq.sym x≈y)) xF , B.trans (α-mono (A.reflexive (A.Eq.sym x≈y))) αxb

    admissible-complete : ∀ {x ys} → Adm x → Any (x A.≈_) ys → Any (x A.≈_) (admissible ys)
    admissible-complete {x} {y ∷ ys} ax (here x≈y) with adm? y
    ... | yes _ = here x≈y
    ... | no ¬ay = ⊥-elim (¬ay (adm-resp x≈y ax))
    admissible-complete {x} {y ∷ ys} ax (there h) with adm? y
    ... | yes _ = there (admissible-complete ax h)
    ... | no _ = admissible-complete ax h

    -- The transfer of F along α relative to B, over an enumeration of L.
    transfer : List A.Carrier → A.Carrier
    transfer elems = joinList (admissible elems)

    -- x ≤ transfer F b  ⇒  x ≤ F and α x ≤ b.
    transfer-sound : ∀ {x} elems → x A.≤ transfer elems → Adm x
    transfer-sound {x} elems x≤t = A.trans x≤t (joinList-least (All.map proj₁ adm)) , B.trans (α-mono x≤t) (α-joinList (All.map proj₂ adm))
      where
      adm = admissible-all elems

    -- Every enumerated admissible x lies below the transfer.
    transfer-complete : ∀ {x elems} → Any (x A.≈_) elems → Adm x → x A.≤ transfer elems
    transfer-complete h ax = ≤-joinList (admissible-complete ax h)
