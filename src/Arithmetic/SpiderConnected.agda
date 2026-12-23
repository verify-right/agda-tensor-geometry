{-# OPTIONS --safe --without-K #-}
-- A connected network forces equal boundary labels.
--
-- A `Component m b` is a graph on the ports Fin (suc m) with b boundary ports in which every
-- port is reachable from a reference port along links (wires and the port pairs of generator
-- nodes).  For such a component and any commutative semiring, any q (q = 0 included),
--   eval G x ≈ agree x * closed x                                          (`component-eval`)
-- where agree x = Π_j δ(x₀, x_j) is 1# when all boundary labels are equal and 0# otherwise
-- (`agree-yes`, `agree-no`), and closed x is the dimension q if there are no boundary ports
-- and 1# otherwise.  Proof: a labelling is consistent on every link iff it is constant
-- (`Arithmetic.ConnectedSelector.recover`), so the sum over labellings reduces to the sum over
-- constant labellings (`Arithmetic.SelectorCount.count`), and Σ_c Π_j δ(c, x_j) is evaluated by
-- summing c against the first boundary letter.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SpiderConnected {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _*_; 0#; 1#; refl; sym; trans; *-cong; *-comm; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; semiring; +-monoid)
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_)
open import Algebra.Properties.Monoid.Sum +-monoid using (sum-replicate)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; replicate)
open import Data.Vec.Properties using (lookup-replicate)
open import Relation.Nullary using (yes; no; ¬_)
import Relation.Binary.PropositionalEquality as ≡
open ≡ using (_≡_; _≢_)
open import Matrix.Base semiring using (I; sum; sum-cong-≋; delta-right)
open import Arithmetic.SquareStar semiring using (I-diag; I-off)
open import Arithmetic.SelectorCount R using (svec; svec-cong; eq?; cst; accepted; count)
open import Arithmetic.ConnectedSelector using (Connected; recover)
open import Arithmetic.SpiderNetwork R

------------------------------------------------------------------------
-- Products of wire entries along a list of links

module _ {q n : ℕ} (a : Fin n → Fin q) where

  Consistent : List (Wire n) → Set
  Consistent = All (λ w → a (proj₁ w) ≡ a (proj₂ w))

  Prod-yes : ∀ L → Consistent L → Prod (wireW a) L ≈ 1#
  Prod-yes []             []       = refl
  Prod-yes ((p , p′) ∷ L) (e ∷ cs) = trans (*-cong (I≡ e) (Prod-yes L cs)) (*-identityˡ _)
    where I≡ : ∀ {x y : Fin q} → x ≡ y → I x y ≈ 1#
          I≡ {x} ≡.refl = I-diag x

  Prod-no : ∀ L → ¬ Consistent L → Prod (wireW a) L ≈ 0#
  Prod-no []             nc = ⊥-elim (nc [])
  Prod-no ((p , p′) ∷ L) nc with a p ≟ a p′
  ... | yes e = trans (*-cong refl (Prod-no L (λ cs → nc (e ∷ cs)))) (zeroʳ _)
  ... | no ne = trans (*-cong (I-off ne) refl) (zeroˡ _)

------------------------------------------------------------------------
-- The constant-assignment indicator

cst-yes : ∀ {q} m (x : Fin q) (t : Vec (Fin q) m) → (∀ i → lookup t i ≡ x) → cst m x t ≈ 1#
cst-yes zero    x []      all = refl
cst-yes (suc m) x (y ∷ t) all = trans (*-cong (eq-yes (all zero)) (cst-yes m x t (λ i → all (suc i)))) (*-identityˡ _)
  where eq-yes : ∀ {y x : Fin _} → y ≡ x → eq? y x ≈ 1#
        eq-yes {y} {x} e with y ≟ x
        ... | yes _ = refl
        ... | no ne = ⊥-elim (ne e)

cst-no : ∀ {q} m (x : Fin q) (t : Vec (Fin q) m) → ¬ (∀ i → lookup t i ≡ x) → cst m x t ≈ 0#
cst-no zero    x []      nc = ⊥-elim (nc (λ ()))
cst-no (suc m) x (y ∷ t) nc with y ≟ x
cst-no (suc m) x (y ∷ t) nc | yes e = trans (*-cong refl (cst-no m x t (λ h → nc (λ { zero → e ; (suc i) → h i })))) (zeroʳ _)
cst-no (suc m) x (y ∷ t) nc | no ne = zeroˡ _

------------------------------------------------------------------------
-- Boundary agreement

-- Π_j δ(x, x_j).
agreeWith : ∀ {q b} → Fin q → Vec (Fin q) b → Carrier
agreeWith x []       = 1#
agreeWith x (y ∷ ys) = I x y * agreeWith x ys

-- 1# when all the labels are equal, 0# otherwise; 1# for no labels.
agree : ∀ {q b} → Vec (Fin q) b → Carrier
agree []       = 1#
agree (y ∷ ys) = agreeWith y ys

agreeWith-yes : ∀ {q b} (x : Fin q) (xs : Vec (Fin q) b) → (∀ i → lookup xs i ≡ x) → agreeWith x xs ≈ 1#
agreeWith-yes x []       h = refl
agreeWith-yes x (y ∷ ys) h =
  trans (*-cong (I-diag′ (≡.sym (h zero))) (agreeWith-yes x ys (λ i → h (suc i)))) (*-identityˡ _)
  where I-diag′ : ∀ {u v : Fin _} → u ≡ v → I u v ≈ 1#
        I-diag′ {u} ≡.refl = I-diag u

agreeWith-no : ∀ {q b} (x : Fin q) (xs : Vec (Fin q) b) → ¬ (∀ i → lookup xs i ≡ x) → agreeWith x xs ≈ 0#
agreeWith-no x []       nc = ⊥-elim (nc (λ ()))
agreeWith-no x (y ∷ ys) nc with x ≟ y
... | yes e = trans (*-cong refl (agreeWith-no x ys (λ h → nc (λ { zero → ≡.sym e ; (suc i) → h i })))) (zeroʳ _)
... | no ne = trans (*-cong (I-off ne) refl) (zeroˡ _)

-- q^k, with q read in R.
Qpow : ∀ q → ℕ → Carrier
Qpow q zero    = 1#
Qpow q (suc k) = (q × 1#) * Qpow q k

-- A boundary-free component is closed and contributes one factor q.
closedCount : ∀ {q b} → Vec (Fin q) b → ℕ
closedCount []      = 1
closedCount (_ ∷ _) = 0

sum-agree : ∀ {q b} (xs : Vec (Fin q) b) → sum {q} (λ c → agreeWith c xs) ≈ agree xs * Qpow q (closedCount xs)
sum-agree {q} []       = trans (sum-replicate q {1#}) (sym (trans (*-identityˡ _) (*-identityʳ _)))
sum-agree {q} (y ∷ ys) =
  trans (trans (sum-cong-≋ {q} (λ c → *-comm (I c y) (agreeWith c ys))) (delta-right y (λ c → agreeWith c ys)))
        (sym (*-identityʳ _))

-- A labelling that is constant on the ports has bdryW = agreeWith.
bdryW-const : ∀ {q n b} (a : Fin n → Fin q) (x : Fin q) → (∀ p → a p ≡ x) →
  (ps : Vec (Fin n) b) (ys : Vec (Fin q) b) → bdryW a ps ys ≈ agreeWith x ys
bdryW-const a x h []       []       = refl
bdryW-const a x h (p ∷ ps) (y ∷ ys) = *-cong (I-congˡ (h p)) (bdryW-const a x h ps ys)
  where I-congˡ : ∀ {u v : Fin _} → u ≡ v → I u y ≈ I v y
        I-congˡ ≡.refl = refl

------------------------------------------------------------------------
-- Connected components

-- The port p is linked to p′.
Link : ∀ {n b} → Graph n b → Fin n → Fin n → Set
Link G p p′ = (p , p′) ∈ links G

record Component (m b : ℕ) : Set where
  field
    net   : Graph (suc m) b
    ref   : Fin (suc m)
    reach : Connected (Link net) ref

open Component public

-- A labelling is consistent on all links iff it is constant; the weight is the indicator.
weight-accepted : ∀ {q m b} (C : Component m b) (s : Vec (Fin q) (suc m)) →
  weight (lookup s) (net C) ≈ accepted m s
weight-accepted {q} {m} C (x ∷ t) with All.all? (λ w → lookup (x ∷ t) (proj₁ w) ≟ lookup (x ∷ t) (proj₂ w)) (links (net C))
... | yes cs = trans (trans (weight-links a G) (Prod-yes a (links G) cs))
                     (sym (cst-yes m x t (λ i → ≡.trans (rec (suc i)) (≡.sym (rec zero)))))
  where a = lookup (x ∷ t)
        G = net C
        rec : ∀ v → a v ≡ a (ref C)
        rec = recover (Link G) (reach C) a (λ l → All.lookup cs l)
... | no nc = trans (trans (weight-links a G) (Prod-no a (links G) nc))
                    (sym (cst-no m x t (λ h → nc (All.tabulate (λ {w} l → ≡.trans (const h (proj₁ w)) (≡.sym (const h (proj₂ w))))))))
  where a = lookup (x ∷ t)
        G = net C
        const : (∀ i → lookup t i ≡ x) → ∀ p → a p ≡ x
        const h zero    = ≡.refl
        const h (suc i) = h i

-- Evaluation of a connected component.
component-eval : ∀ {q m b} (C : Component m b) (xs : Vec (Fin q) b) →
  eval (net C) xs ≈ agree xs * Qpow q (closedCount xs)
component-eval {q} {m} C xs =
  trans (svec-cong {q} (suc m)
     {λ s → weight (lookup s) (net C) * bdryW (lookup s) (bdry (net C)) xs}
     {λ s → accepted m s * bdryW (lookup s) (bdry (net C)) xs}
     (λ s → *-cong (weight-accepted C s) refl))
  (trans (count m (λ s → bdryW (lookup s) (bdry (net C)) xs))
  (trans (sum-cong-≋ {q} (λ x → bdryW-const (lookup (x ∷ replicate m x)) x (const x) (bdry (net C)) xs))
         (sum-agree xs)))
  where const : ∀ x p → lookup (x ∷ replicate m x) p ≡ x
        const x zero    = ≡.refl
        const x (suc p) = lookup-replicate p x
