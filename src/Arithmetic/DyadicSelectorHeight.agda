{-# OPTIONS --safe --without-K #-}
-- A row selector on the left or a column selector on the right
-- copies entries or inserts zeros. Neither operation increases height.
module Arithmetic.DyadicSelectorHeight where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Fin.Base using (Fin; combine; remQuot; splitAt)
import Data.Fin.Properties as F
import Data.Sum.Base
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (nothing; just)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Rational.Base as Q using (ℚ; 0ℚ)
import Data.Rational.Properties as R
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.HeightBoundedRestrictionEntry using (CS; Ht; Ht-0)
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (zipSuc)
open import Arithmetic.DyadicRestrictionCoc using (Sel; rowOf; SelMaps; []; _∷_; Sel-dsum)
open import Arithmetic.DyadicRestrictionCopies using (copiesMaps)
open import Arithmetic.RestrictionPower CS using (power-maps; product-maps)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; end; leg; power-step)
open import Tensor.Restriction CS using (Restricts; maps)
open import Matrix.DirectSum R.+-*-commutativeRing using (dsum)
open import Matrix.Kronecker CS using (I-combine)
import Matrix.Base (CommutativeSemiring.semiring CS) as M
open import Matrix.Identity (CommutativeSemiring.semiring CS) using (I-sym)

private variable
  ds es fs xs ys zs : Shape
  h m n k : ℕ

Col : Matrix m n → Set
Col A = Sel (λ j i → A i j)

data Columns : ∀ {es ds} → Maps es ds → Set where
  [] : Columns {[]} {[]} []
  _∷_ : ∀ {A : Matrix m n} {As : Maps es ds} → Col A → Columns As → Columns (A ∷ As)

ColRestricts : Tensor ds → Tensor es → Set
ColRestricts S T = Σ (Restricts S T) λ r → Columns (maps r)

private
  rows : {A : Matrix m k} {B : Matrix k n} → Sel A → HtMat h B → HtMat h (A · B)
  rows {k = k} {h = h} {A = A} {B} s b i j with s i
  ... | nothing , e = subst (Ht h) (sym (trans
    (M.sum-cong-≋ (λ l → trans (cong (Q._* B l j) (e l)) (R.*-zeroˡ (B l j)))) (M.sum-zero k))) (Ht-0 h)
  ... | just u , e = subst (Ht h) (sym (trans
    (M.sum-cong-≋ (λ l → cong (Q._* B l j) (e l))) (M.delta-left u (λ l → B l j)))) (b u j)

  cols : {A : Matrix m k} {B : Matrix k n} → HtMat h A → Col B → HtMat h (A · B)
  cols {k = k} {h = h} {A = A} {B} a s i j with s j
  ... | nothing , e = subst (Ht h) (sym (trans
    (M.sum-cong-≋ (λ l → trans (cong (A i l Q.*_) (e l)) (R.*-zeroʳ (A i l)))) (M.sum-zero k))) (Ht-0 h)
  ... | just u , e = subst (Ht h) (sym (trans
    (M.sum-cong-≋ (λ l → cong (A i l Q.*_) (trans (e l) (I-sym u l)))) (M.delta-right u (A i)))) (a i u)

select-rows : {As : Maps fs es} {Bs : Maps es ds} → SelMaps As → HtMaps h Bs → HtMaps h (As ⊙ Bs)
select-rows [] [] = []
select-rows (a ∷ as) (b ∷ bs) = rows a b ∷ select-rows as bs

select-columns : {As : Maps fs es} {Bs : Maps es ds} → HtMaps h As → Columns Bs → HtMaps h (As ⊙ Bs)
select-columns [] [] = []
select-columns (a ∷ as) (b ∷ bs) = cols a b ∷ select-columns as bs

private
  transpose-sum : ∀ {p q} (A : Matrix m n) (B : Matrix p q) i j →
    dsum A B i j ≡ dsum (λ j i → A i j) (λ j i → B i j) j i
  transpose-sum {m} {n} A B i j with splitAt m i in r | splitAt n j in s
  ... | Data.Sum.Base.inj₁ _ | Data.Sum.Base.inj₁ _ rewrite r | s = refl
  ... | Data.Sum.Base.inj₁ _ | Data.Sum.Base.inj₂ _ rewrite r | s = refl
  ... | Data.Sum.Base.inj₂ _ | Data.Sum.Base.inj₁ _ rewrite r | s = refl
  ... | Data.Sum.Base.inj₂ _ | Data.Sum.Base.inj₂ _ rewrite r | s = refl

  block : ∀ {p q} {A : Matrix m n} {B : Matrix p q} → Col A → Col B → Col (dsum A B)
  block {A = A} {B} a b j with Sel-dsum {A = λ j i → A i j} {B = λ j i → B i j} a b j
  ... | u , e = u , λ i → trans (transpose-sum A B i j) (e i)

  blocks : (z : Zip _+_ ds es fs) (w : Zip _+_ xs ys zs) {As : Maps xs ds} {Bs : Maps ys es} →
    Columns As → Columns Bs → Columns (dsumMaps z w As Bs)
  blocks end end [] [] = []
  blocks (leg z) (leg w) (a ∷ as) (b ∷ bs) = block a b ∷ blocks z w as bs

columns-copies : ∀ m {As : Maps es ds} → Columns As → Columns (copiesMaps m As)
columns-copies zero [] = []
columns-copies zero (a ∷ as) = (λ ()) ∷ columns-copies zero as
columns-copies {es} {ds} (suc m) as = blocks (zipSuc ds m) (zipSuc es m) as (columns-copies m as)

private
  pair : ∀ {p q} (A : Matrix m n) (B : Matrix p q) → Sel A → Sel B →
    Sel {m * p} {n * q} (λ i j →
      A (proj₁ (remQuot {m} p i)) (proj₁ (remQuot {n} q j)) Q.*
      B (proj₂ (remQuot {m} p i)) (proj₂ (remQuot {n} q j)))
  pair {m} {n} {p} {q} A B a b i with a (proj₁ (remQuot {m} p i)) | b (proj₂ (remQuot {m} p i))
  ... | nothing , f | o , g = nothing , λ j →
    trans (cong₂ Q._*_ (f _) (g _)) (R.*-zeroˡ (rowOf o (proj₂ (remQuot {n} q j))))
  ... | just u , f | nothing , g = nothing , λ j →
    trans (cong₂ Q._*_ (f _) (g _)) (R.*-zeroʳ (I u (proj₁ (remQuot {n} q j))))
  ... | just u , f | just v , g = just (combine u v) , λ j →
    trans (cong₂ Q._*_ (f _) (g _))
      (trans (sym (I-combine u (proj₁ (remQuot {n} q j)) v (proj₂ (remQuot {n} q j))))
             (cong (I (combine u v)) (F.combine-remQuot {n} q j)))

  product-rows : (z : Zip _*_ ds es fs) (w : Zip _*_ xs ys zs) {As : Maps xs ds} {Bs : Maps ys es} →
    SelMaps As → SelMaps Bs → SelMaps (product-maps z w As Bs)
  product-rows end end [] [] = []
  product-rows (leg z) (leg w) {A ∷ as} {B ∷ bs} (a ∷ s) (b ∷ t) =
    pair A B a b ∷ product-rows z w s t

  product-columns : (z : Zip _*_ ds es fs) (w : Zip _*_ xs ys zs) {As : Maps xs ds} {Bs : Maps ys es} →
    Columns As → Columns Bs → Columns (product-maps z w As Bs)
  product-columns end end [] [] = []
  product-columns (leg z) (leg w) {A ∷ as} {B ∷ bs} (a ∷ s) (b ∷ t) =
    pair (λ j i → A i j) (λ j i → B i j) a b ∷ product-columns z w s t

  unit-row : Sel {1} {1} (λ _ _ → Q.1ℚ)
  unit-row _ = just Data.Fin.Base.zero , λ { Data.Fin.Base.zero → refl }

rows-power : ∀ n {As : Maps es ds} → SelMaps As → SelMaps (power-maps As n)
rows-power zero [] = []
rows-power zero (a ∷ as) = unit-row ∷ rows-power zero as
rows-power {es} {ds} (suc n) a = product-rows (power-step ds n) (power-step es n) a (rows-power n a)

columns-power : ∀ n {As : Maps es ds} → Columns As → Columns (power-maps As n)
columns-power zero [] = []
columns-power zero (a ∷ as) = unit-row ∷ columns-power zero as
columns-power {es} {ds} (suc n) a = product-columns (power-step ds n) (power-step es n) a (columns-power n a)
