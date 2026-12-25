{-# OPTIONS --safe --without-K #-}
-- Partial-leg copy restriction: ⟨m⟩ ⊗ T restricts to a tensor that carries the
-- copy label on the spectator legs only.
--
-- Setting. T lives on the legs ds ++ es. The legs ds are "sites": their
-- alphabets are unchanged. The legs es are "spectators": ⟨m⟩ ⊗ U on es has
-- alphabets [m] × Y_v. For U : Index ds → Tensor es, `slices ds U` is the tensor
-- on ds ++ es with entry U x y.
--
-- Result. `partial-copy-restricts`: for T = slices ds U,
--   Restricts (⟨m⟩ ⊗ slices ds U) (slices ds (λ x → ⟨m⟩ ⊗ U x)).
-- (⟨m⟩ ⊗ slices ds U has copy labels on every leg of ds ++ es; the target has
-- them on es only.) No leg is required: for ds = [] this is reflexivity, and
-- for es = [] both sides are m·T.
--
-- Proof. `Arithmetic.CopyRestriction.copy-restricts` for a non-diagonal family
-- of matrices: A_{i,v} = identity on the site legs (independent of i) and the
-- label selector (x,y) ↦ [label x = i][letter x = y] on the spectator legs.
-- `select` below is the second part: act (selector i) U = eᵢ^{⊗es} ⊗ U, and
-- Σᵢ of these is ⟨m⟩ ⊗ U. `partial-copy-restricts-gen` is `copy-restricts` for
-- the family `constᶠ (idMaps ds) ++ᶠ G`; for ds = [] it is `copy-restricts G`.
--
-- Assumptions. R is a commutative semiring; no subtraction or decidability.
--
-- Source. T. Eto, arXiv:2612.04265v1, §4.2–4.3 (⟨m⟩ ⊗ T and (E1)), the regrouping
-- of sites used in Appendix A: https://arxiv.org/abs/2612.04265v1 . A direct
-- consequence of (E1) as formalized in `Arithmetic.CopyRestriction`.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.PartialCopy {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ)
open import Data.List.Base using ([]; _∷_; map; _++_)
open import Data.Fin.Base using (Fin; remQuot)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts; restricts-congʳ)
open import Tensor.Decomposition R using (value)
open import Tensor.Product R using (_++ᴹ_)
open import Tensor.Legwise using (Zip; end; leg; unpair)
open Tensor.Legwise.Ops R using (kron)
open import Arithmetic.CopyRestriction R
open import Arithmetic.CrossingRoute R using (slices; lift-maps)

------------------------------------------------------------------------
-- Families

infixr 5 _++ᶠ_
_++ᶠ_ : ∀ {m es ds es′ ds′} → Family m es ds → Family m es′ ds′ → Family m (es ++ es′) (ds ++ ds′)
[]      ++ᶠ G = G
(A ∷ F) ++ᶠ G = A ∷ (F ++ᶠ G)

-- The same maps for every copy label.
constᶠ : ∀ {m es ds} → Maps es ds → Family m es ds
constᶠ []       = []
constᶠ (A ∷ As) = (λ _ → A) ∷ constᶠ As

-- On leg d: (selector i)(x, y) = [label x = i][letter x = y].
selector : ∀ {m} ds → Family m (map (m N.*_) ds) ds
selector []            = []
selector {m} (d ∷ ds) =
  (λ i x y → I i (proj₁ (remQuot {m} d x)) * I (proj₂ (remQuot {m} d x)) y) ∷ selector ds

at-++ : ∀ {m es ds es′ ds′} (F : Family m es ds) (G : Family m es′ ds′) (i : Fin m) →
  at (F ++ᶠ G) i E.≡ at F i ++ᴹ at G i
at-++ []      G i = E.refl
at-++ (A ∷ F) G i = E.cong (A i ∷_) (at-++ F G i)

at-const : ∀ {m es ds} (As : Maps es ds) (i : Fin m) → at (constᶠ {m} As) i E.≡ As
at-const []       i = E.refl
at-const (A ∷ As) i = E.cong (A ∷_) (at-const As i)

------------------------------------------------------------------------
-- The selector reproduces eᵢ ⊗ U

select : ∀ {m} es (i : Fin m) (U : Tensor es) →
  act (at (selector {m} es) i) U ≈ᵗ kron (copies m es) (value (diagonal es i)) U
select []       i U tt = sym (*-identityˡ (U tt))
select {m} (d ∷ es) i U (x , xs) = begin
  sum {d} (λ y′ → (I i j * I y y′) * W y′)
    ≈⟨ sum-cong-≋ {d} (λ y′ → *-assoc (I i j) (I y y′) (W y′)) ⟩
  sum {d} (λ y′ → I i j * (I y y′ * W y′))
    ≈⟨ sym (*-distribˡ-sum {d} (I i j) (λ y′ → I y y′ * W y′)) ⟩
  I i j * sum {d} (λ y′ → I y y′ * W y′)
    ≈⟨ *-cong refl (delta-left y W) ⟩
  I i j * W y
    ≈⟨ *-cong refl (select es i (tail-at U y) xs) ⟩
  I i j * (value (diagonal es i) (proj₁ (unpair (copies m es) xs)) * U (y , proj₂ (unpair (copies m es) xs)))
    ≈⟨ sym (*-assoc _ _ _) ⟩
  (I i j * value (diagonal es i) (proj₁ (unpair (copies m es) xs))) * U (y , proj₂ (unpair (copies m es) xs)) ∎
  where
  j = proj₁ (remQuot {m} d x)
  y = proj₂ (remQuot {m} d x)
  W : Fin d → Carrier
  W y′ = act (at (selector {m} es) i) (tail-at U y′) xs

-- Σᵢ eᵢ^{⊗es} ⊗ U = ⟨m⟩ ⊗ U.
select-sum : ∀ {m} es (U : Tensor es) →
  (λ x → sum {m} (λ i → act (at (selector {m} es) i) U x)) ≈ᵗ ⟨ m ⟩⊗ U
select-sum {m} es U x = trans (sum-cong-≋ {m} (λ i → select es i U x))
  (sym (*-distribʳ-sum {m} _ (λ i → value (diagonal es i) (proj₁ (unpair (copies m es) x)))))

------------------------------------------------------------------------
-- Slices commute with sums over the label

slices-sum : ∀ {m es} ds (V : Fin m → Index ds → Tensor es) x →
  sum {m} (λ i → slices ds (V i) x) ≈ slices ds (λ y e → sum {m} (λ i → V i y e)) x
slices-sum []       V x        = refl
slices-sum (d ∷ ds) V (j , js) = slices-sum ds (λ i y → V i (j , y)) js

slices-cong : ∀ {es} ds {V W : Index ds → Tensor es} → (∀ y → V y ≈ᵗ W y) → slices ds V ≈ᵗ slices ds W
slices-cong []       e x        = e tt x
slices-cong (d ∷ ds) e (j , js) = slices-cong ds (λ y → e (j , y)) js

------------------------------------------------------------------------
-- Partial-leg copy restriction

-- General form: T on ds ++ es, copy label summed on the spectator legs es only
-- (the family G acts on es, constant identity on ds).
private
  at-split : ∀ {m es′ es} ds (G : Family m es′ es) (i : Fin m) →
    at (constᶠ {m} (idMaps ds) ++ᶠ G) i E.≡ idMaps ds ++ᴹ at G i
  at-split ds G i = E.trans (at-++ (constᶠ (idMaps ds)) G i) (E.cong (_++ᴹ at G i) (at-const (idMaps ds) i))

partial-copy-restricts-gen : ∀ {m es′ es} ds (G : Family m es′ es) (T : Tensor (ds ++ es)) →
  Restricts (⟨ m ⟩⊗ T) (λ x → sum {m} (λ i → act (idMaps ds ++ᴹ at G i) T x))
partial-copy-restricts-gen {m} ds G T = restricts (stack (constᶠ (idMaps ds) ++ᶠ G)) λ x →
  trans (copy-sum (constᶠ (idMaps ds) ++ᶠ G) T x)
        (sum-cong-≋ {m} λ i → reflexive (E.cong (λ Ms → act Ms T x) (at-split ds G i)))

-- Slices of ⟨m⟩ ⊗ U carry the label on the spectator legs only.
partial-copy-restricts : ∀ {m es} ds (U : Index ds → Tensor es) →
  Restricts (⟨ m ⟩⊗ slices ds U) (slices ds (λ x → ⟨ m ⟩⊗ U x))
partial-copy-restricts {m} {es} ds U =
  restricts-congʳ eqv (partial-copy-restricts-gen ds (selector {m} es) (slices ds U))
  where
  eqv : ∀ x → sum {m} (λ i → act (idMaps ds ++ᴹ at (selector {m} es) i) (slices ds U) x)
              ≈ slices ds (λ y → ⟨ m ⟩⊗ U y) x
  eqv x = trans (sum-cong-≋ {m} (λ i → lift-maps ds (at (selector {m} es) i) U
                                         (λ y → act (at (selector {m} es) i) (U y)) (λ y e → refl) x))
          (trans (slices-sum ds (λ i y → act (at (selector {m} es) i) (U y)) x)
                 (slices-cong ds (λ y → select-sum es (U y)) x))
