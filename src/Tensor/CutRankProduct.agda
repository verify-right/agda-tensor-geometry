{-# OPTIONS --safe --without-K #-}
-- Flattening-rank bound of a Kronecker product across an arbitrary cut.
--
-- Let S have shape ds ++ es and S′ have shape ds′ ++ es′.  Multiplying
-- the legs of ds with those of ds′ (zipper zl) and the legs of es with
-- those of es′ (zipper zr) gives the Kronecker product `kronCut zl zr S S′`
-- of shape fs ++ gs.  If S has a rank-r factorization across ds | es and
-- S′ a rank-s factorization across ds′ | es′, the product has a
-- rank-(r·s) factorization across fs | gs (`factor-kronCut`), because
--   (Σ_k L_k ⊗ R_k) ⊗ (Σ_l L′_l ⊗ R′_l) = Σ_{k,l} (L_k ⊗ L′_l) ⊗ (R_k ⊗ R′_l).
-- Over a commutative semiring; no field and no rank function are needed.
-- The converse inequality (rank of the product ≥ product of ranks) is not
-- proved here: it needs a field and a rank function.
-- Source: `PaperLib.TensorArray.flatteningRank_kroneckerMul`
--   (google-deepmind/formal-papers, PaperLib/LinearAlgebra/Tensor/TensorArray.lean),
--   upper-bound half; and `Restricts.kron_congr` as in `Tensor.Product`.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.CutRankProduct {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Product R using (⊗)
open import Tensor.CutRank R
open import Tensor.Legwise using (Zip; unpair)
import Tensor.Legwise
open Tensor.Legwise.Ops R using (kron)
open import Matrix.Kronecker R using (sum-product; sum-combine)

-- Concatenation and splitting of indices.
cat : ∀ {ds es} → Index ds → Index es → Index (ds ++ es)
cat {[]}     tt       j = j
cat {d ∷ ds} (i , is) j = i , cat is j

uncat : ∀ {ds es} → Index (ds ++ es) → Index ds × Index es
uncat {[]}     j       = tt , j
uncat {d ∷ ds} (i , is) = let a , b = uncat {ds} is in (i , a) , b

⊗-cat : ∀ {ds es} (L : Tensor ds) (Rt : Tensor es) i j →
  ⊗ L Rt (cat i j) ≈ L i * Rt j
⊗-cat {[]}     L Rt tt       j = refl
⊗-cat {d ∷ ds} L Rt (i , is) j = ⊗-cat (tail-at L i) Rt is j

⊗-uncat : ∀ {ds es} (L : Tensor ds) (Rt : Tensor es) x →
  ⊗ L Rt x ≈ L (proj₁ (uncat {ds} x)) * Rt (proj₂ (uncat {ds} x))
⊗-uncat {[]}     L Rt j        = refl
⊗-uncat {d ∷ ds} L Rt (i , is) = ⊗-uncat (tail-at L i) Rt is

kronCut : ∀ {ds es ds′ es′ fs gs} → Zip _×ₙ_ ds ds′ fs → Zip _×ₙ_ es es′ gs →
  Tensor (ds ++ es) → Tensor (ds′ ++ es′) → Tensor (fs ++ gs)
kronCut {fs = fs} zl zr S S′ x =
  let i , j = uncat {fs} x
      a , a′ = unpair zl i
      b , b′ = unpair zr j
  in S (cat a b) * S′ (cat a′ b′)

-- The product entry at a split index, in terms of the split.
kronCut-at : ∀ {ds es ds′ es′ fs gs} (zl : Zip _×ₙ_ ds ds′ fs) (zr : Zip _×ₙ_ es es′ gs)
  (S : Tensor (ds ++ es)) (S′ : Tensor (ds′ ++ es′)) (x : Index (fs ++ gs)) →
  kronCut zl zr S S′ x P.≡ S (cat (proj₁ (unpair zl (proj₁ (uncat {fs} x)))) (proj₁ (unpair zr (proj₂ (uncat {fs} x)))))
                        * S′ (cat (proj₂ (unpair zl (proj₁ (uncat {fs} x)))) (proj₂ (unpair zr (proj₂ (uncat {fs} x)))))
kronCut-at zl zr S S′ x = P.refl

private
  -- the entry of a factorization at a concatenated index
  entry : ∀ {ds es r} {S : Tensor (ds ++ es)} → (F : Factor {ds} {es} r S) → ∀ a b →
    S (cat a b) ≈ sum {r} (λ k → left F k a * right F k b)
  entry {ds} {es} {r} F a b = trans (equal F (cat a b))
    (sum-cong-≋ {r} (λ k → ⊗-cat {ds} {es} (left F k) (right F k) a b))

  swap4 : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
  swap4 a b c d = trans (*-assoc a b (c * d))
    (trans (*-cong refl (sym (*-assoc b c d)))
    (trans (*-cong refl (*-cong (*-comm b c) refl))
    (trans (*-cong refl (*-assoc c b d)) (sym (*-assoc a c (b * d))))))

-- A sum over Fin (r × s) splits into a double sum.
sum-split : ∀ {r s} (h : Fin r → Fin s → Carrier) →
  sum {r ×ₙ s} (λ m → h (proj₁ (remQuot {r} s m)) (proj₂ (remQuot {r} s m)))
  ≈ sum {r} (λ k → sum {s} (λ l → h k l))
sum-split {r} {s} h = trans (sum-combine r _)
  (sum-cong-≋ {r} (λ k → sum-cong-≋ {s} (λ l →
    reflexive (P.cong (λ p → h (proj₁ p) (proj₂ p)) (remQuot-combine k l)))))

factor-kronCut : ∀ {ds es ds′ es′ fs gs r s} (zl : Zip _×ₙ_ ds ds′ fs) (zr : Zip _×ₙ_ es es′ gs)
  {S : Tensor (ds ++ es)} {S′ : Tensor (ds′ ++ es′)} →
  Factor {ds} {es} r S → Factor {ds′} {es′} s S′ → Factor {fs} {gs} (r ×ₙ s) (kronCut zl zr S S′)
factor-kronCut {ds} {es} {ds′} {es′} {fs} {gs} {r} {s} zl zr {S} {S′} F G =
  factor (λ m → kron zl (left F (proj₁ (remQuot {r} s m))) (left G (proj₂ (remQuot {r} s m))))
         (λ m → kron zr (right F (proj₁ (remQuot {r} s m))) (right G (proj₂ (remQuot {r} s m))))
         eq
  where
  eq : ∀ x → kronCut zl zr S S′ x ≈ _
  eq x = trans body (trans split (sym (sum-cong-≋ {r ×ₙ s} (λ m → ⊗-uncat {fs} {gs} _ _ x))))
    where
    i = proj₁ (uncat {fs} x)
    j = proj₂ (uncat {fs} x)
    a = proj₁ (unpair zl i)
    a′ = proj₂ (unpair zl i)
    b = proj₁ (unpair zr j)
    b′ = proj₂ (unpair zr j)
    body : kronCut zl zr S S′ x ≈ sum {r} (λ k → sum {s} (λ l →
      (left F k a * right F k b) * (left G l a′ * right G l b′)))
    body = trans (*-cong (entry F a b) (entry G a′ b′))
      (trans (sum-product (λ k → left F k a * right F k b) (λ l → left G l a′ * right G l b′)) refl)
    split : sum {r} (λ k → sum {s} (λ l →
      (left F k a * right F k b) * (left G l a′ * right G l b′)))
      ≈ sum {r ×ₙ s} (λ m → _)
    split = trans (sum-cong-≋ {r} (λ k → sum-cong-≋ {s} (λ l →
              swap4 (left F k a) (right F k b) (left G l a′) (right G l b′))))
            (sym (sum-split {r} {s} (λ k l → (left F k a * left G l a′) * (right F k b * right G l b′))))

-- Transposition of the cut: exchanging the two sides preserves the rank bound.
swapCut : ∀ {ds es} → Tensor (ds ++ es) → Tensor (es ++ ds)
swapCut {ds} {es} S x = S (cat (proj₂ (uncat {es} x)) (proj₁ (uncat {es} x)))

factor-swapCut : ∀ {ds es r} {S : Tensor (ds ++ es)} →
  Factor {ds} {es} r S → Factor {es} {ds} r (swapCut {ds} {es} S)
factor-swapCut {ds} {es} {r} {S} F = factor (right F) (left F) eq
  where
  eq : ∀ x → swapCut {ds} {es} S x ≈ sum {r} (λ k → ⊗ {es} {ds} (right F k) (left F k) x)
  eq x = trans (entry F (proj₂ (uncat {es} x)) (proj₁ (uncat {es} x)))
    (sum-cong-≋ {r} (λ k → trans (*-comm _ _) (sym (⊗-uncat {es} {ds} (right F k) (left F k) x))))
