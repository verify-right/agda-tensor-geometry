{-# OPTIONS --safe --without-K #-}
-- Rectangular polytabloids are SL_a(ℤ)-invariant.
--
-- For a matrix g and the tensor-power action `act-power` on words:
--   * `act-power-product`: g acts on x ⊗ y by (g·x) ⊗ (g·y), on concatenated words;
--   * `column-covariance`, `polytabloid-covariance`: g·v_t = det(g)^k v_t for every tableau t of shape a × k;
--   * `det-unip`: det(I + t·E_ij) = 1 for i ≠ j;
--   * `span-fixed`: an integral combination of polytabloids is fixed by every integer matrix of determinant 1;
--   * `fixed⇒killed`: a tensor fixed by all I + t·E_ij with i ≠ j and t ∈ ℤ is killed by all e_ij with i ≠ j.
-- The condition i ≠ j matters: e_ii multiplies x(w) by the number of letters i in w, so the condition e_ii x = 0 removes
-- every word containing i.
-- Reference: W. Fulton, Young Tableaux, §8.1 (products of maximal minors as invariants).
-- Setting: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Tensor.PolytabloidInvariant where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; _<_)
open import Data.Fin.Properties using (_≟_; <-cmp; <-irrefl; <-asym)
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base using (Vec; []; _++_; map; take; drop)
open import Data.Vec.Properties using (map-++)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Integer.Base as ZB using (ℤ; +_; _+_)
import Data.Integer.Properties as Z
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Base R.semiring using (Matrix; I)
open import Matrix.Determinant Z.+-*-commutativeRing using (box; box-cong; box-scale; box-vanishes; term; det)
open import Matrix.Determinant.Triangular Z.+-*-commutativeRing using (unitriangular; lower; prod-one)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_)
open import Tensor.WordBasis using (Word; Perm; act; I-diag; I-off)
open import Tensor.DeterminantTensor using (act-power; covariance)
open import Tensor.DeterminantTensorPower using (powZ; box-++; take-++; drop-++; term-++; split)
open import Tensor.SpechtColumns using (size; column-vector)
open import Tensor.WordCovariance using (act-power-act)
open import Tensor.SLAction using (Tensor; act-cong)
open import Tensor.InvariantWeight using (E)
open import Tensor.InvariantKernel using (unip; unipotent-fixed⇒killed)
open import Tensor.InvariantLeadingWord using (box-+)
open import Arithmetic.BeltRelation Z.+-*-commutativeRing using (lc)
open import Arithmetic.SpechtVector using (rect; v)
open import Arithmetic.SpechtStandardBasis using (InSpan)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

------------------------------------------------------------------------
-- Covariance

act-power-product : ∀ {a} (g : Matrix a a) h {n} (x : Tensor a h) (y : Tensor a n) (u : Word a h) (w : Word a n) →
  act-power g (λ q → x (take h q) ⊗ y (drop h q)) (u ++ w) ≡ act-power g x u ⊗ act-power g y w
act-power-product {a} g h {n} x y u w =
  trans (box-++ h (λ q → (x (take h q) ⊗ y (drop h q)) ⊗ term (map g (u ++ w)) q))
  (trans (box-cong {d = h} (λ p → trans (box-cong {d = n} (λ q → point p q)) (box-scale {d = n} (x p ⊗ term (map g u) p) (λ q → y q ⊗ term (map g w) q))))
  (trans (box-cong {d = h} (λ p → Z.*-comm (x p ⊗ term (map g u) p) (act-power g y w)))
  (trans (box-scale {d = h} (act-power g y w) (λ p → x p ⊗ term (map g u) p))
    (Z.*-comm (act-power g y w) (act-power g x u)))))
  where
  point : ∀ p q → (x (take h (p ++ q)) ⊗ y (drop h (p ++ q))) ⊗ term (map g (u ++ w)) (p ++ q)
    ≡ (x p ⊗ term (map g u) p) ⊗ (y q ⊗ term (map g w) q)
  point p q = trans (cong₂ _⊗_ (cong₂ (λ r s → x r ⊗ y s) (take-++ h p q) (drop-++ h p q))
      (trans (cong (λ rs → term rs (p ++ q)) (map-++ g u w)) (term-++ (map g u) (map g w) p q)))
    (solve 4 (λ e f t s → (e :* f) :* (t :* s) := (e :* t) :* (f :* s)) refl (x p) (y q) (term (map g u) p) (term (map g w) q))

column-covariance : ∀ {a} (g : Matrix a a) k (w : Word a (size (rect a k))) →
  act-power g (column-vector a (rect a k)) w ≡ column-vector a (rect a k) w ⊗ powZ (det g) k
column-covariance g zero [] = refl
column-covariance {a} g (suc k) w =
  trans (cong (act-power g (column-vector a (rect a (suc k)))) (split a w))
  (trans (act-power-product g a ε (column-vector a (rect a k)) (take a w) (drop a w))
  (trans (cong₂ _⊗_ (covariance g (take a w)) (column-covariance g k (drop a w)))
    (solve 4 (λ e d f p → (e :* d) :* (f :* p) := (e :* f) :* (d :* p)) refl
      (ε (take a w)) (det g) (column-vector a (rect a k) (drop a w)) (powZ (det g) k))))

polytabloid-covariance : ∀ {a} (g : Matrix a a) k (t : Perm (size (rect a k))) (w : Word a (size (rect a k))) →
  act-power g (v a k t) w ≡ v a k t w ⊗ powZ (det g) k
polytabloid-covariance {a} g k t w = trans (act-power-act g t (column-vector a (rect a k)) w) (column-covariance g k (act t w))

powZ-one : ∀ k → powZ (+ 1) k ≡ + 1
powZ-one zero = refl
powZ-one (suc k) = trans (Z.*-identityˡ (powZ (+ 1) k)) (powZ-one k)

polytabloid-fixed : ∀ {a} (g : Matrix a a) → det g ≡ + 1 → ∀ k t w → act-power g (v a k t) w ≡ v a k t w
polytabloid-fixed {a} g one k t w = trans (polytabloid-covariance g k t w)
  (trans (cong (v a k t w ⊗_) (trans (cong (λ δ → powZ δ k) one) (powZ-one k))) (Z.*-identityʳ (v a k t w)))

------------------------------------------------------------------------
-- Integral combinations

act-power-lin : ∀ {a d} (g : Matrix a a) (s : ℤ) (x z : Tensor a d) (w : Word a d) →
  act-power g (λ q → s ⊗ x q + z q) w ≡ s ⊗ act-power g x w + act-power g z w
act-power-lin {d = d} g s x z w =
  trans (box-cong {d = d} (λ q → solve 4 (λ s x z t → (s :* x :+ z) :* t := s :* (x :* t) :+ z :* t) refl s (x q) (z q) (term (map g w) q)))
  (trans (box-+ {d = d} (λ q → s ⊗ (x q ⊗ term (map g w) q)) (λ q → z q ⊗ term (map g w) q))
    (cong (_+ act-power g z w) (box-scale {d = d} s (λ q → x q ⊗ term (map g w) q))))

lc-fixed : ∀ {A : Set} {a d} (g : Matrix a a) (f : A → Tensor a d) → (∀ t w → act-power g (f t) w ≡ f t w) →
  ∀ l w → act-power g (λ q → lc l (λ t → f t q)) w ≡ lc l (λ t → f t w)
lc-fixed {d = d} g f fixed [] w = box-vanishes {d = d} _ (λ q → Z.*-zeroˡ (term (map g w) q))
lc-fixed g f fixed ((c , t) ∷ l) w =
  trans (act-power-lin g c (f t) (λ q → lc l (λ s → f s q)) w) (cong₂ (λ p r → c ⊗ p + r) (fixed t w) (lc-fixed g f fixed l w))

span-fixed : ∀ {a k} {x : Tensor a (size (rect a k))} → InSpan a k x → ∀ g → det g ≡ + 1 → ∀ w → act-power g x w ≡ x w
span-fixed {a} {k} (l , e) g one w =
  trans (act-cong g e w) (trans (lc-fixed g (v a k) (polytabloid-fixed g one k) l w) (sym (e w)))

------------------------------------------------------------------------
-- Transvections

private
  -- I + t·E_ij agrees with I outside the entry (i, j).
  unip-away : ∀ {a} (i j : Fin a) t c b → ¬ (c ≡ i × j ≡ b) → unip i j t c b ≡ I c b
  unip-away i j t c b away = trans (cong (λ r → I c b + t ⊗ r) entry) (trans (cong (λ r → I c b + r) (Z.*-zeroʳ t)) (Z.+-identityʳ (I c b)))
    where
    entry : I c i ⊗ I j b ≡ + 0
    entry with c ≟ i | j ≟ b
    ... | yes p | yes q = ⊥-elim (away (p , q))
    ... | no p  | _     = trans (cong (_⊗ I j b) (I-off p)) (Z.*-zeroˡ (I j b))
    ... | yes _ | no q  = trans (cong (I c i ⊗_) (I-off q)) (Z.*-zeroʳ (I c i))

det-unip : ∀ {a} (i j : Fin a) → ¬ i ≡ j → ∀ t → det (unip i j t) ≡ + 1
det-unip i j ne t with <-cmp i j
... | tri≈ _ same _ = ⊥-elim (ne same)
... | tri< i<j _ _ = unitriangular (unip i j t)
  (λ c b b<c → trans (unip-away i j t c b (λ { (refl , refl) → <-asym i<j b<c })) (I-off (λ e → <-irrefl (sym e) b<c)))
  (λ c → trans (unip-away i j t c c (λ { (refl , e) → ne (sym e) })) (I-diag c))
... | tri> _ _ j<i = trans (lower (unip i j t)
  (λ c b c<b → trans (unip-away i j t c b (λ { (refl , refl) → <-asym j<i c<b })) (I-off (λ e → <-irrefl e c<b))))
  (prod-one (λ c → trans (unip-away i j t c c (λ { (refl , e) → ne (sym e) })) (I-diag c)))

------------------------------------------------------------------------
-- The invariant coefficient system

-- e_ij x = 0 for all i ≠ j: a finite homogeneous integral linear system in the coefficients of x.
Killed : ∀ {a d} → Tensor a d → Set
Killed {a} x = ∀ (i j : Fin a) → ¬ i ≡ j → ∀ w → E i j x w ≡ + 0

-- Fixed by the transvections I + t·E_ij, i ≠ j, t ∈ ℤ.
TransvectionFixed : ∀ {a d} → Tensor a d → Set
TransvectionFixed {a} x = ∀ (i j : Fin a) → ¬ i ≡ j → ∀ t w → act-power (unip i j t) x w ≡ x w

fixed⇒killed : ∀ {a d} {x : Tensor a d} → TransvectionFixed x → Killed x
fixed⇒killed {x = x} fixed i j ne = unipotent-fixed⇒killed i j x (fixed i j ne)

span⇒transvection-fixed : ∀ {a k} {x : Tensor a (size (rect a k))} → InSpan a k x → TransvectionFixed x
span⇒transvection-fixed {k = k} h i j ne t = span-fixed {k = k} h (unip i j t) (det-unip i j ne t)
