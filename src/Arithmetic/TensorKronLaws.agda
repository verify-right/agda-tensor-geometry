{-# OPTIONS --safe --without-K #-}
-- The legwise Kronecker product of tensors with n legs, up to restriction: monotonicity,
-- commutativity, associativity and the unit, each with an explicit witness.
--
-- Shapes are vectors of n dimensions, and K v w X Y is the legwise product of Tensor.Legwise on the
-- canonical zip, with shape (v₁·w₁, …, vₙ·wₙ).  Commutativity, associativity and the unit hold
-- only up to a relabelling of the coordinates d·e ≅ e·d, (d·e)·f ≅ d·(e·f), d·1 ≅ d.  Each
-- relabelling gives a restriction in both directions (Tensor.Reindex).
-- Monotonicity in both factors is `Arithmetic.KroneckerMaps.restricts-kron`.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TensorKronLaws {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_*_ to _×ₙ_)
open import Data.Vec.Base using (Vec; []; _∷_; toList; zipWith; replicate)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong; cong₂)
open import Tensor.Legwise using (unpair; module Ops)
open Ops R using (kron)
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.Zero R using (act-zero)
open import Arithmetic.KroneckerMaps R using (restricts-kron)
open import Tensor.Reindex R using (Legs; []; _∷_; at; restricts-along)
open import Arithmetic.LegZip

private variable n : ℕ

Sh× : ∀ {n} → Vec ℕ n → Vec ℕ n → Vec ℕ n
Sh× = zipWith _×ₙ_

-- The legwise product and the two projections of a product index.
K : ∀ {n} (v w : Vec ℕ n) → Tensor (toList v) → Tensor (toList w) → Tensor (toList (zipWith _×ₙ_ v w))
K v w = kron (zipV _×ₙ_ v w)

π₁ : ∀ {n} (v w : Vec ℕ n) → Index (toList (zipWith _×ₙ_ v w)) → Index (toList v)
π₁ v w j = proj₁ (unpair (zipV _×ₙ_ v w) j)

π₂ : ∀ {n} (v w : Vec ℕ n) → Index (toList (zipWith _×ₙ_ v w)) → Index (toList w)
π₂ v w j = proj₂ (unpair (zipV _×ₙ_ v w) j)

------------------------------------------------------------------------
-- Monotonicity in both factors

restricts-K : ∀ {n} {v v′ w w′ : Vec ℕ n} {X : Tensor (toList v)} {X′ : Tensor (toList v′)}
  {Y : Tensor (toList w)} {Y′ : Tensor (toList w′)} →
  Restricts X X′ → Restricts Y Y′ → Restricts (K v w X Y) (K v′ w′ X′ Y′)
restricts-K {v = v} {v′} {w} {w′} = restricts-kron (zipV _×ₙ_ v w) (zipV _×ₙ_ v′ w′)

------------------------------------------------------------------------
-- Commutativity

private
  swF : ∀ d e → Fin (e ×ₙ d) → Fin (d ×ₙ e)
  swF d e i = combine (proj₂ (remQuot {e} d i)) (proj₁ (remQuot {e} d i))

  swF-rq : ∀ d e i → remQuot {d} e (swF d e i) ≡ (proj₂ (remQuot {e} d i) , proj₁ (remQuot {e} d i))
  swF-rq d e i = remQuot-combine (proj₂ (remQuot {e} d i)) (proj₁ (remQuot {e} d i))

  swap-maps : ∀ {n} (v w : Vec ℕ n) → Legs (toList (zipWith _×ₙ_ w v)) (toList (zipWith _×ₙ_ v w))
  swap-maps [] [] = []
  swap-maps (d ∷ v) (e ∷ w) = swF d e ∷ swap-maps v w

  swap-π₁ : ∀ {n} (v w : Vec ℕ n) j → π₁ v w (at (swap-maps v w) j) ≡ π₂ w v j
  swap-π₁ [] [] tt = PE.refl
  swap-π₁ (d ∷ v) (e ∷ w) (i , is) = cong₂ _,_ (cong (λ x → proj₁ x) (swF-rq d e i)) (swap-π₁ v w is)

  swap-π₂ : ∀ {n} (v w : Vec ℕ n) j → π₂ v w (at (swap-maps v w) j) ≡ π₁ w v j
  swap-π₂ [] [] tt = PE.refl
  swap-π₂ (d ∷ v) (e ∷ w) (i , is) = cong₂ _,_ (cong (λ x → proj₂ x) (swF-rq d e i)) (swap-π₂ v w is)

-- X ⊗ Y ≥ Y ⊗ X
restricts-K-comm : ∀ {n} (v w : Vec ℕ n) (X : Tensor (toList v)) (Y : Tensor (toList w)) →
  Restricts (K v w X Y) (K w v Y X)
restricts-K-comm v w X Y = restricts-along (swap-maps v w) λ j →
  trans (*-cong (reflexive (cong X (swap-π₁ v w j))) (reflexive (cong Y (swap-π₂ v w j)))) (*-comm _ _)

------------------------------------------------------------------------
-- Associativity

private
  -- coordinates of Fin (d·(e·f)) and Fin ((d·e)·f)
  asF : ∀ d e f → Fin (d ×ₙ (e ×ₙ f)) → Fin ((d ×ₙ e) ×ₙ f)
  asF d e f i = combine (combine (proj₁ (remQuot {d} (e ×ₙ f) i)) (proj₁ (remQuot {e} f (proj₂ (remQuot {d} (e ×ₙ f) i)))))
                        (proj₂ (remQuot {e} f (proj₂ (remQuot {d} (e ×ₙ f) i))))

  asB : ∀ d e f → Fin ((d ×ₙ e) ×ₙ f) → Fin (d ×ₙ (e ×ₙ f))
  asB d e f i = combine (proj₁ (remQuot {d} e (proj₁ (remQuot {d ×ₙ e} f i))))
                        (combine (proj₂ (remQuot {d} e (proj₁ (remQuot {d ×ₙ e} f i)))) (proj₂ (remQuot {d ×ₙ e} f i)))

  asF-rq : ∀ d e f i → remQuot {d ×ₙ e} f (asF d e f i) ≡
    (combine (proj₁ (remQuot {d} (e ×ₙ f) i)) (proj₁ (remQuot {e} f (proj₂ (remQuot {d} (e ×ₙ f) i)))) ,
     proj₂ (remQuot {e} f (proj₂ (remQuot {d} (e ×ₙ f) i))))
  asF-rq d e f i = remQuot-combine _ _

  asF-rq′ : ∀ d e f i → remQuot {d} e (combine (proj₁ (remQuot {d} (e ×ₙ f) i)) (proj₁ (remQuot {e} f (proj₂ (remQuot {d} (e ×ₙ f) i))))) ≡
    (proj₁ (remQuot {d} (e ×ₙ f) i) , proj₁ (remQuot {e} f (proj₂ (remQuot {d} (e ×ₙ f) i))))
  asF-rq′ d e f i = remQuot-combine _ _

  asB-rq : ∀ d e f i → remQuot {d} (e ×ₙ f) (asB d e f i) ≡
    (proj₁ (remQuot {d} e (proj₁ (remQuot {d ×ₙ e} f i))) ,
     combine (proj₂ (remQuot {d} e (proj₁ (remQuot {d ×ₙ e} f i)))) (proj₂ (remQuot {d ×ₙ e} f i)))
  asB-rq d e f i = remQuot-combine _ _

  asB-rq′ : ∀ d e f i → remQuot {e} f (combine (proj₂ (remQuot {d} e (proj₁ (remQuot {d ×ₙ e} f i)))) (proj₂ (remQuot {d ×ₙ e} f i))) ≡
    (proj₂ (remQuot {d} e (proj₁ (remQuot {d ×ₙ e} f i))) , proj₂ (remQuot {d ×ₙ e} f i))
  asB-rq′ d e f i = remQuot-combine _ _

  asF-maps : ∀ {n} (u v w : Vec ℕ n) → Legs (toList (Sh× u (Sh× v w))) (toList (Sh× (Sh× u v) w))
  asF-maps [] [] [] = []
  asF-maps (d ∷ u) (e ∷ v) (f ∷ w) = asF d e f ∷ asF-maps u v w

  asB-maps : ∀ {n} (u v w : Vec ℕ n) → Legs (toList (Sh× (Sh× u v) w)) (toList (Sh× u (Sh× v w)))
  asB-maps [] [] [] = []
  asB-maps (d ∷ u) (e ∷ v) (f ∷ w) = asB d e f ∷ asB-maps u v w

  asF-1 : ∀ {n} (u v w : Vec ℕ n) j →
    π₁ u v (π₁ (Sh× u v) w (at (asF-maps u v w) j)) ≡ π₁ u (Sh× v w) j
  asF-1 [] [] [] tt = PE.refl
  asF-1 (d ∷ u) (e ∷ v) (f ∷ w) (i , is) = cong₂ _,_
    (PE.trans (cong (λ x → proj₁ (remQuot {d} e (proj₁ x))) (asF-rq d e f i)) (cong proj₁ (asF-rq′ d e f i)))
    (asF-1 u v w is)

  asF-2 : ∀ {n} (u v w : Vec ℕ n) j →
    π₂ u v (π₁ (Sh× u v) w (at (asF-maps u v w) j)) ≡ π₁ v w (π₂ u (Sh× v w) j)
  asF-2 [] [] [] tt = PE.refl
  asF-2 (d ∷ u) (e ∷ v) (f ∷ w) (i , is) = cong₂ _,_
    (PE.trans (cong (λ x → proj₂ (remQuot {d} e (proj₁ x))) (asF-rq d e f i)) (cong proj₂ (asF-rq′ d e f i)))
    (asF-2 u v w is)

  asF-3 : ∀ {n} (u v w : Vec ℕ n) j →
    π₂ (Sh× u v) w (at (asF-maps u v w) j) ≡ π₂ v w (π₂ u (Sh× v w) j)
  asF-3 [] [] [] tt = PE.refl
  asF-3 (d ∷ u) (e ∷ v) (f ∷ w) (i , is) = cong₂ _,_ (cong proj₂ (asF-rq d e f i)) (asF-3 u v w is)

  asB-1 : ∀ {n} (u v w : Vec ℕ n) j →
    π₁ u (Sh× v w) (at (asB-maps u v w) j) ≡ π₁ u v (π₁ (Sh× u v) w j)
  asB-1 [] [] [] tt = PE.refl
  asB-1 (d ∷ u) (e ∷ v) (f ∷ w) (i , is) = cong₂ _,_ (cong proj₁ (asB-rq d e f i)) (asB-1 u v w is)

  asB-2 : ∀ {n} (u v w : Vec ℕ n) j →
    π₁ v w (π₂ u (Sh× v w) (at (asB-maps u v w) j)) ≡ π₂ u v (π₁ (Sh× u v) w j)
  asB-2 [] [] [] tt = PE.refl
  asB-2 (d ∷ u) (e ∷ v) (f ∷ w) (i , is) = cong₂ _,_
    (PE.trans (cong (λ x → proj₁ (remQuot {e} f (proj₂ x))) (asB-rq d e f i)) (cong proj₁ (asB-rq′ d e f i)))
    (asB-2 u v w is)

  asB-3 : ∀ {n} (u v w : Vec ℕ n) j →
    π₂ v w (π₂ u (Sh× v w) (at (asB-maps u v w) j)) ≡ π₂ (Sh× u v) w j
  asB-3 [] [] [] tt = PE.refl
  asB-3 (d ∷ u) (e ∷ v) (f ∷ w) (i , is) = cong₂ _,_
    (PE.trans (cong (λ x → proj₂ (remQuot {e} f (proj₂ x))) (asB-rq d e f i)) (cong proj₂ (asB-rq′ d e f i)))
    (asB-3 u v w is)

-- (X ⊗ Y) ⊗ Z ≥ X ⊗ (Y ⊗ Z)
restricts-K-assoc : ∀ {n} (u v w : Vec ℕ n) (X : Tensor (toList u)) (Y : Tensor (toList v)) (Z : Tensor (toList w)) →
  Restricts (K (Sh× u v) w (K u v X Y) Z) (K u (Sh× v w) X (K v w Y Z))
restricts-K-assoc u v w X Y Z = restricts-along (asF-maps u v w) λ j →
  trans (*-assoc _ _ _)
        (*-cong (reflexive (cong X (asF-1 u v w j)))
                (*-cong (reflexive (cong Y (asF-2 u v w j))) (reflexive (cong Z (asF-3 u v w j)))))

-- X ⊗ (Y ⊗ Z) ≥ (X ⊗ Y) ⊗ Z
restricts-K-assoc′ : ∀ {n} (u v w : Vec ℕ n) (X : Tensor (toList u)) (Y : Tensor (toList v)) (Z : Tensor (toList w)) →
  Restricts (K u (Sh× v w) X (K v w Y Z)) (K (Sh× u v) w (K u v X Y) Z)
restricts-K-assoc′ u v w X Y Z = restricts-along (asB-maps u v w) λ j →
  trans (*-cong (reflexive (cong X (asB-1 u v w j)))
                (*-cong (reflexive (cong Y (asB-2 u v w j))) (reflexive (cong Z (asB-3 u v w j)))))
        (sym (*-assoc _ _ _))

------------------------------------------------------------------------
-- Unit: the one-site tensor with value 1 on the shape (1, …, 1)

𝟏 : ∀ n → Tensor (toList (replicate n 1))
𝟏 n _ = 1#

private
  onF : ∀ d → Fin (d ×ₙ 1) → Fin d
  onF d i = proj₁ (remQuot {d} 1 i)

  onB : ∀ d → Fin d → Fin (d ×ₙ 1)
  onB d a = combine a Fin.zero

  on-maps : ∀ {n} (v : Vec ℕ n) → Legs (toList (Sh× v (replicate n 1))) (toList v)
  on-maps [] = []
  on-maps (d ∷ v) = onF d ∷ on-maps v

  on-maps′ : ∀ {n} (v : Vec ℕ n) → Legs (toList v) (toList (Sh× v (replicate n 1)))
  on-maps′ [] = []
  on-maps′ (d ∷ v) = onB d ∷ on-maps′ v

  on-π : ∀ {n} (v : Vec ℕ n) j → at (on-maps v) j ≡ π₁ v (replicate n 1) j
  on-π [] tt = PE.refl
  on-π (d ∷ v) (i , is) = cong₂ _,_ PE.refl (on-π v is)

  on-π′ : ∀ {n} (v : Vec ℕ n) j → π₁ v (replicate n 1) (at (on-maps′ v) j) ≡ j
  on-π′ [] tt = PE.refl
  on-π′ (d ∷ v) (a , as) = cong₂ _,_ (cong proj₁ (remQuot-combine {d} {1} a Fin.zero)) (on-π′ v as)

-- X ⊗ 𝟏 ≥ X
restricts-K-unit : ∀ {n} (v : Vec ℕ n) (X : Tensor (toList v)) → Restricts (K v (replicate n 1) X (𝟏 n)) X
restricts-K-unit v X = restricts-along (on-maps′ v) λ j → trans (*-identityʳ _) (reflexive (cong X (on-π′ v j)))

-- X ≥ X ⊗ 𝟏
restricts-K-unit′ : ∀ {n} (v : Vec ℕ n) (X : Tensor (toList v)) → Restricts X (K v (replicate n 1) X (𝟏 n))
restricts-K-unit′ v X = restricts-along (on-maps v) λ j → trans (reflexive (cong X (on-π v j))) (sym (*-identityʳ _))

------------------------------------------------------------------------
-- Absorption: tensors with all entries zero restrict to each other

zeroMaps : ∀ {n} (v w : Vec ℕ n) → Maps (toList v) (toList w)
zeroMaps [] [] = []
zeroMaps (e ∷ v) (d ∷ w) = (λ _ _ → 0#) ∷ zeroMaps v w

-- Any tensor whose entries are all 0 restricts to any other.
restricts-zero : ∀ {n} {v w : Vec ℕ n} {S : Tensor (toList v)} {T : Tensor (toList w)} →
  (∀ i → S i ≈ 0#) → (∀ j → T j ≈ 0#) → Restricts S T
restricts-zero {v = v} {w} h g = restricts (zeroMaps w v) λ j →
  trans (act-cong {As = zeroMaps w v} ≋ᵐ-refl h j) (trans (act-zero (zeroMaps w v) j) (sym (g j)))

-- X ⊗ 0 and 0 are restriction-equivalent, for 0 on the shape (0, …, 0).
K-zero : ∀ {n} (v : Vec ℕ n) (X : Tensor (toList v)) j → K v (replicate n 0) X (λ _ → 0#) j ≈ 0#
K-zero v X j = zeroʳ _
