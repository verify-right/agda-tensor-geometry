{-# OPTIONS --safe --without-K #-}
-- Flattening ranks of the tensors of `Arithmetic.PreflatWorld.world` over ℚ.
--
-- `rankᵒ n X` is the rank of the flattening of X that separates leg n from the other legs
-- (`Arithmetic.TensorFlattening.rk` for the selection `selN n`).  For tensors of any arity:
--
--   rank-restrict-mono   X ≲ Y → rankᵒ n X ≤ rankᵒ n Y                  (law (mono))
--   rankᵒ-kron           rankᵒ n (X ⊗ Y) ≡ rankᵒ n X · rankᵒ n Y        (law (mul))
--   rank-unit-≤          rankᵒ n ⟨m⟩ ≤ m
--   rank-unit            rankᵒ n ⟨m⟩ ≡ m   (three legs, n = 0, 1, 2)
--
-- They are the cut-wise statements `Arithmetic.TensorFlatteningMono.rank-act` and
-- `Arithmetic.TensorFlatteningKron.rank-kron`, transported along the fact that the retargeting of a selection
-- along leg maps and along a zip preserves the position of the selected leg.
-- T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (laws (mono), (mul)),
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 .
open import Data.Nat.Base using (ℕ)
module Arithmetic.PreflatRank (k : ℕ) where

open import Data.Nat.Base using (zero; suc; _≤_) renaming (_*_ to _×ₙ_)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Unit.Base using (tt)
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Tensor.Index using (Shape)
open import Tensor.Legwise using (Zip; end; leg)
open import Arithmetic.TensorFlattening using (Sel; rk; rk-cert; Flat; QS)
open import Arithmetic.TensorFlatteningMono using (rank-act)
open import Arithmetic.TensorFlatteningKron using (zsel₂; zsel₃; rank-kron)
open import Arithmetic.TensorFlatteningPure using (rank-eval)
open import Arithmetic.RationalRankMono using (rank-cong)
open import Arithmetic.RationalRank using (unique)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-antisym)
import Tensor.Legwise
open Tensor.Legwise.Ops QS using (kron)
open import Arithmetic.TensorFlattening using (retarget)
open import Tensor.Finite QS using (Tensor; Maps; _∷_; []; act; I)
open import Tensor.Restriction QS using (Restricts; restricts)
open import Arithmetic.CopyRestriction QS using (unit; labels)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)

open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 k
open import Arithmetic.RankPriceWire using (rk-identity-block; I-sym)
open import Arithmetic.RankPriceDiagonal using (I-self; I-idem)
open import Arithmetic.CopyRestriction QS using (diagonal; unit-entry)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Rational.Base using (1ℚ; _*_)
import Data.Rational.Properties as Q

------------------------------------------------------------------------
-- The selection of leg n

off : ∀ ds → Sel ds
off []       = tt
off (d ∷ ds) = false , off ds

-- Only leg n is a row leg (no row leg when n is out of range).
selN : ℕ → ∀ ds → Sel ds
selN n       []       = tt
selN zero    (d ∷ ds) = true , off ds
selN (suc n) (d ∷ ds) = false , selN n ds

retarget-off : ∀ {es ds} (As : Maps es ds) → retarget As (off ds) ≡ off es
retarget-off []       = refl
retarget-off (A ∷ As) = cong (false ,_) (retarget-off As)

retarget-selN : ∀ {es ds} (As : Maps es ds) n → retarget As (selN n ds) ≡ selN n es
retarget-selN []       n       = refl
retarget-selN (A ∷ As) zero    = cong (true ,_) (retarget-off As)
retarget-selN (A ∷ As) (suc n) = cong (false ,_) (retarget-selN As n)

zsel₂-off : ∀ {op ds es fs} (z : Zip op ds es fs) → zsel₂ z (off ds) ≡ off es
zsel₂-off end     = refl
zsel₂-off (leg z) = cong (false ,_) (zsel₂-off z)

zsel₃-off : ∀ {op ds es fs} (z : Zip op ds es fs) → zsel₃ z (off ds) ≡ off fs
zsel₃-off end     = refl
zsel₃-off (leg z) = cong (false ,_) (zsel₃-off z)

zsel₂-selN : ∀ {op ds es fs} (z : Zip op ds es fs) n → zsel₂ z (selN n ds) ≡ selN n es
zsel₂-selN end     n       = refl
zsel₂-selN (leg z) zero    = cong (true ,_) (zsel₂-off z)
zsel₂-selN (leg z) (suc n) = cong (false ,_) (zsel₂-selN z n)

zsel₃-selN : ∀ {op ds es fs} (z : Zip op ds es fs) n → zsel₃ z (selN n ds) ≡ selN n fs
zsel₃-selN end     n       = refl
zsel₃-selN (leg z) zero    = cong (true ,_) (zsel₃-off z)
zsel₃-selN (leg z) (suc n) = cong (false ,_) (zsel₃-selN z n)

rk-sel : ∀ {ds} {a b : Sel ds} (T : Tensor ds) → a ≡ b → rk a T ≡ rk b T
rk-sel T e = cong (λ s → rk s T) e

------------------------------------------------------------------------
-- Tensor level

-- Pointwise equal tensors have the same flattening rank.
rk-cong : ∀ {ds} (bs : Sel ds) {S T : Tensor ds} → (∀ x → S x ≡ T x) → rk bs S ≡ rk bs T
rk-cong bs {S} {T} e = unique (rk-cert bs S) (rank-cong (λ i j → sym (e _)) (rk-cert bs T))

-- (mono) for a restriction witness: act As S ≈ T.
rank-restricts : ∀ {ds es} {S : Tensor ds} {T : Tensor es} n → Restricts S T →
  rk (selN n es) T ≤ rk (selN n ds) S
rank-restricts {ds} {es} {S} {T} n (restricts As e) =
  ≤-trans (≤-reflexive (sym (rk-cong (selN n es) e)))
  (≤-trans (≤-reflexive (sym (rk-sel (act As S) (retarget-selN As n)))) (rank-act As (selN n ds) S))

-- (mul) for a zip.
rank-kron-selN : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) n (S : Tensor ds) (T : Tensor es) →
  rk (selN n fs) (kron z S T) ≡ rk (selN n ds) S ×ₙ rk (selN n es) T
rank-kron-selN z n S T =
  trans (sym (rk-sel (kron z S T) (zsel₃-selN z n)))
        (trans (rank-kron z (selN n _) S T) (cong (rk (selN n _) S ×ₙ_) (rk-sel T (zsel₂-selN z n))))

------------------------------------------------------------------------
-- World level

open Obj using (shape; tensor)

rankᵒ : ℕ → Obj → ℕ
rankᵒ n X = rk (selN n (shape X)) (tensor X)

-- (mono): a restriction does not increase any flattening rank.
rank-restrict-mono : ∀ n {X Y : Obj} → X ≲ᵒ Y → rankᵒ n X ≤ rankᵒ n Y
rank-restrict-mono n {X} {Y} r = rank-restricts n r

-- (mul): flattening ranks are multiplicative on ⊗.
rankᵒ-kron : ∀ n (X Y : Obj) → rankᵒ n (X ⊗ᵒ Y) ≡ rankᵒ n X ×ₙ rankᵒ n Y
rankᵒ-kron n X Y = rank-kron-selN (zipP X Y) n (tensor X) (tensor Y)

-- ⟨m⟩ has rank at most m along every cut.
rank-unit-≤ : ∀ n m → rankᵒ n ⟨ m ⟩ᵒ ≤ m
rank-unit-≤ n m = rank-eval (selN n _) (diagonal shape₀)

-- Three legs (k = 2): the lower bound is the m × m identity block ⟨m⟩(x, y, y) = δ(x, y), as in
-- `Arithmetic.RankPriceDiagonal.rank-a`.
private
  I-two : ∀ {n} (x y : Fin n) → I x y * (I x y * 1ℚ) ≡ I x y
  I-two x y = trans (cong (I x y *_) (Q.*-identityʳ (I x y))) (I-idem x y)

  e₀ : ∀ {q} (x y : Fin q) → unit q (0 ∷ 0 ∷ 0 ∷ []) (x , y , y , tt) ≡ I x y
  e₀ x y = trans (unit-entry {_} {0} {0 ∷ 0 ∷ []} x (y , y , tt)) (I-two x y)

  e₁ : ∀ {q} (x y : Fin q) → unit q (0 ∷ 0 ∷ 0 ∷ []) (y , x , y , tt) ≡ I x y
  e₁ x y = trans (unit-entry {_} {0} {0 ∷ 0 ∷ []} y (x , y , tt))
    (trans (cong (λ t → I y x * (t * 1ℚ)) (I-self y)) (trans (Q.*-identityʳ _) (I-sym y x)))

  e₂ : ∀ {q} (x y : Fin q) → unit q (0 ∷ 0 ∷ 0 ∷ []) (y , y , x , tt) ≡ I x y
  e₂ x y = trans (unit-entry {_} {0} {0 ∷ 0 ∷ []} y (y , x , tt))
    (trans (cong (λ t → t * (I y x * 1ℚ)) (I-self y)) (trans (Q.*-identityˡ _) (trans (Q.*-identityʳ _) (I-sym y x))))

rank-unit : k ≡ 2 → ∀ (i : Fin 3) m → rankᵒ (toℕ i) ⟨ m ⟩ᵒ ≡ m
rank-unit refl fz m = ≤-antisym (rank-unit-≤ 0 m)
  (rk-identity-block _ (unit m (0 ∷ 0 ∷ 0 ∷ [])) m (λ x → x , tt) (λ y → y , y , tt) e₀)
rank-unit refl (fs fz) m = ≤-antisym (rank-unit-≤ 1 m)
  (rk-identity-block _ (unit m (0 ∷ 0 ∷ 0 ∷ [])) m (λ x → x , tt) (λ y → y , y , tt) e₁)
rank-unit refl (fs (fs fz)) m = ≤-antisym (rank-unit-≤ 2 m)
  (rk-identity-block _ (unit m (0 ∷ 0 ∷ 0 ∷ [])) m (λ x → x , tt) (λ y → y , y , tt) e₂)
