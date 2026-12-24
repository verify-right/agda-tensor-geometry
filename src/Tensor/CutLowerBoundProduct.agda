{-# OPTIONS --safe --without-K #-}
-- Flattening-rank lower bound of a Kronecker product across a cut.
--
-- If S has an r×r identity subblock across ds | es (`IdBlock r S`) and S′ has an
-- s×s identity subblock across ds′ | es′, then kronCut zl zr S S′ has an
-- (r·s)×(r·s) identity subblock across fs | gs, because
--   Id r ⊗ Id s = Id (r·s)  under  combine : Fin r → Fin s → Fin (r·s).
-- By `Tensor.CutLowerBound.lower-bound`, every factorization of the product
-- then has at least r·s terms (`kronCut-lower-bound`).  Together with
-- `Tensor.CutRankProduct.factor-kronCut` the bound is sharp when S and S′
-- have exact factorizations of size r and s.
-- Scope: the certificate is an identity subblock, as in `CutLowerBound`;
-- a full-rank flattening reduces to this case after invertible changes of
-- basis on each side, which is not formalized here.
-- Source: `PaperLib.TensorArray.flatteningRank_kroneckerMul`
--   (google-deepmind/formal-papers, PaperLib/LinearAlgebra/Tensor/TensorArray.lean:1423),
--   and `flattening_product_rank` (openai_math, TensorFlattening.lean:82), lower-bound halves.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutLowerBoundProduct {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_≤_) renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (combine; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine; combine-remQuot; combine-injective)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using ()
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
import Tensor.CutLowerBound isField inverse nontrivial as CLB
import Tensor.Legwise
open import Tensor.Legwise using (Zip; leg; end; unpair)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
open import Tensor.Finite (CommutativeRing.commutativeSemiring Fld) using (Tensor; Index)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Fld) using (Factor)
open import Tensor.CutRankProduct (CommutativeRing.commutativeSemiring Fld) using (kronCut; kronCut-at; uncat; cat)
open CommutativeRing Fld using (_*_; *-identityˡ; zeroˡ; zeroʳ; *-identityʳ)

-- Both libraries define `cat` by the same recursion.
cat-CLB : ∀ {ds es} (i : Index ds) (j : Index es) → CLB.cat i j ≡ cat i j
cat-CLB {[]} tt j = refl
cat-CLB {d ∷ ds} (i , is) j = cong (i ,_) (cat-CLB is j)

-- Inverse of `unpair`.
pairIx : ∀ {ds es fs} → Zip _×ₙ_ ds es fs → Index ds → Index es → Index fs
pairIx end tt tt = tt
pairIx (leg z) (j , js) (k , ks) = combine j k , pairIx z js ks

unpair-pairIx : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (a : Index ds) (b : Index es) →
  unpair z (pairIx z a b) ≡ (a , b)
unpair-pairIx end tt tt = refl
unpair-pairIx (leg {e = e} z) (j , js) (k , ks) =
  cong₂ (λ p t → (proj₁ p , proj₁ t) , (proj₂ p , proj₂ t))
    (remQuot-combine j k) (unpair-pairIx z js ks)

uncat-cat : ∀ {ds es} (i : Index ds) (j : Index es) → uncat {ds} {es} (cat i j) ≡ (i , j)
uncat-cat {[]} tt j = refl
uncat-cat {d ∷ ds} (i , is) j = cong (λ p → (i , proj₁ p) , proj₂ p) (uncat-cat {ds} is j)

-- Id r ⊗ Id s = Id (r·s)
Id-combine : ∀ {r s} (k k′ : Fin r) (l l′ : Fin s) →
  Id r k k′ * Id s l l′ ≡ Id (r ×ₙ s) (combine k l) (combine k′ l′)
Id-combine k k′ l l′ with k ≟ k′ | l ≟ l′ | combine k l ≟ combine k′ l′
... | yes refl | yes refl | yes _ = *-identityˡ _
... | yes refl | yes refl | no ne = ⊥-elim (ne refl)
... | yes _ | no ne | yes e = ⊥-elim (ne (proj₂ (combine-injective k l k′ l′ e)))
... | yes _ | no _ | no _ = zeroʳ _
... | no ne | _ | yes e = ⊥-elim (ne (proj₁ (combine-injective k l k′ l′ e)))
... | no _ | _ | no _ = zeroˡ _

-- The entry of the product at a paired index.
kron-pair : ∀ {ds es ds′ es′ fs gs} (zl : Zip _×ₙ_ ds ds′ fs) (zr : Zip _×ₙ_ es es′ gs)
  (S : Tensor (ds ++ es)) (S′ : Tensor (ds′ ++ es′))
  (a : Index ds) (b : Index es) (a′ : Index ds′) (b′ : Index es′) →
  kronCut zl zr S S′ (cat (pairIx zl a a′) (pairIx zr b b′)) ≡ S (cat a b) * S′ (cat a′ b′)
kron-pair {ds} {es} {ds′} {es′} {fs} {gs} zl zr S S′ a b a′ b′ =
  trans (kronCut-at zl zr S S′ X)
    (trans (cong entry (uncat-cat {fs} (pairIx zl a a′) (pairIx zr b b′)))
      (cong₂ (λ p t → S (cat (proj₁ p) (proj₁ t)) * S′ (cat (proj₂ p) (proj₂ t)))
             (unpair-pairIx zl a a′) (unpair-pairIx zr b b′)))
  where
  X : Index (fs ++ gs)
  X = cat (pairIx zl a a′) (pairIx zr b b′)
  entry : Index fs × Index gs → Fin q
  entry x = S (cat {ds} {es} (proj₁ (unpair zl (proj₁ x))) (proj₁ (unpair zr (proj₂ x)))) * S′ (cat {ds′} {es′} (proj₂ (unpair zl (proj₁ x))) (proj₂ (unpair zr (proj₂ x))))

-- Lower bound for the Kronecker product across a cut.
kronCut-lower-bound : ∀ {ds es ds′ es′ fs gs r s r′}
  (zl : Zip _×ₙ_ ds ds′ fs) (zr : Zip _×ₙ_ es es′ gs)
  (S : Tensor (ds ++ es)) (S′ : Tensor (ds′ ++ es′))
  (u : Fin r → Index ds) (v : Fin r → Index es)
  (u′ : Fin s → Index ds′) (v′ : Fin s → Index es′) →
  (∀ k l → S (cat (u k) (v l)) ≡ Id r k l) →
  (∀ k l → S′ (cat (u′ k) (v′ l)) ≡ Id s k l) →
  Factor {fs} {gs} r′ (kronCut zl zr S S′) → r ×ₙ s ≤ r′
kronCut-lower-bound {r = r} {s} zl zr S S′ u v u′ v′ b b′ F =
  CLB.lower-bound (kronCut zl zr S S′) U V (λ m n → trans (cong (kronCut zl zr S S′) (cat-CLB (U m) (V n))) (idb m n)) F
  where
  U = λ m → pairIx zl (u (proj₁ (remQuot {r} s m))) (u′ (proj₂ (remQuot {r} s m)))
  V = λ m → pairIx zr (v (proj₁ (remQuot {r} s m))) (v′ (proj₂ (remQuot {r} s m)))
  km = λ m → proj₁ (remQuot {r} s m)
  lm = λ m → proj₂ (remQuot {r} s m)
  idb : ∀ m n → kronCut zl zr S S′ (cat (U m) (V n)) ≡ Id (r ×ₙ s) m n
  idb m n = trans (kron-pair zl zr S S′ (u (km m)) (v (km n)) (u′ (lm m)) (v′ (lm n)))
    (trans (cong₂ _*_ (b (km m) (km n)) (b′ (lm m) (lm n)))
      (trans (Id-combine (km m) (km n) (lm m) (lm n))
        (cong₂ (Id (r ×ₙ s)) (combine-remQuot {r} s m) (combine-remQuot {r} s n))))
