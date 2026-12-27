{-# OPTIONS --safe --without-K #-}

-- Conjugation carries the column group of t onto the column group of r·t.
--
-- For a permutation r of the entries, σ preserves the columns of t if and only if
-- r σ r⁻¹ preserves the columns of r·t, because the column of x in r·t is the column of
-- r⁻¹ x in t (Arithmetic.TableauPosBridge.cols-act).  Hence
--     map (conj r) (ColumnGroup t)  ↭  ColumnGroup (r·t),
-- by `bag⇒↭` (equal members, both lists duplicate-free).  Together with
-- Arithmetic.PolytabloidConjugation.act-polytabloid-column-group this gives
-- r·e_t = e_{rt} computed over the column group of r·t (James, LNM 682, §3).
-- The sign of r is not used: `conj r` keeps the sign of its argument.

module Arithmetic.ColumnGroupConjugation where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Permutation as FP
open import Data.List.Base using (map)
import Data.List.Membership.Setoid as Membership
import Data.List.Membership.Setoid.Properties as MemP
import Data.List.Relation.Binary.Permutation.Setoid as Perm
import Data.List.Relation.Unary.Unique.Setoid.Properties as UniqueSP
open import Data.Nat.Base using (ℕ) renaming (_<_ to _<ℕ_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality

open import Arithmetic.SignedPermutationAction using (SPerm; _∘ₚ_)
open SPerm
open import Arithmetic.SignedPermutationList using (_≈ₛ_; mk≈; SPermSetoid; Honest)
open _≈ₛ_
open import Arithmetic.PermutationSign using (sgnB; sgnB-∘; sgnB-cong)
open import Arithmetic.MonotonePermutation using (perm-inj)
open import Arithmetic.UniqueListPermutation using (bag⇒↭)
open import Arithmetic.GarnirTableau using (colOf; src; InColumnGroup)
open import Arithmetic.ColumnGroup
open import Arithmetic.PolytabloidConjugation using (conj; invₚ)
open import Arithmetic.ColumnReadOrder using (module Tableaux)
import Arithmetic.TableauPosBridge as TPB

private
  to : ∀ {m} → SPerm (Fin m) → Fin m → Fin m
  to p = Inverse.to (π p)

module _ {n : ℕ} where

  -- sgn (r σ r⁻¹) = sgn σ
  honest-conj : ∀ (r : SPerm (Fin n)) {c} → Honest c → Honest (conj r c)
  honest-conj r {c} hc = trans hc (sym (trans prod step))
    where
    inj : ∀ (p : SPerm (Fin n)) → ∀ u v → to p u ≡ to p v → u ≡ v
    inj p u v = perm-inj (π p)
    inner : sgnB (λ z → to c (Inverse.from (π r) z)) ≡ sgnB (to c) xor sgnB (Inverse.from (π r))
    inner = sgnB-∘ {g = to c} {h = Inverse.from (π r)} (inj c) (λ u v → perm-inj (π (invₚ r)))
    prod : sgnB (λ z → to r (to c (Inverse.from (π r) z))) ≡ sgnB (to r) xor (sgnB (to c) xor sgnB (Inverse.from (π r)))
    prod = trans (sgnB-∘ {g = to r} {h = λ z → to c (Inverse.from (π r) z)} (inj r) (λ u v e → perm-inj (π (invₚ r)) (inj c _ _ e)))
                 (cong (sgnB (to r) xor_) inner)
    xor-cancel3 : ∀ {a b : Bool} → a xor (b xor a) ≡ b
    xor-cancel3 {true} {true} = refl
    xor-cancel3 {true} {false} = refl
    xor-cancel3 {false} {true} = refl
    xor-cancel3 {false} {false} = refl
    step : sgnB (to r) xor (sgnB (to c) xor sgnB (Inverse.from (π r))) ≡ sgnB (to c)
    step = trans (cong (λ q → sgnB (to r) xor (sgnB (to c) xor q)) (sgnB-inverse r)) (xor-cancel3 {sgnB (to r)} {sgnB (to c)})

  conj-injective : ∀ (r : SPerm (Fin n)) {a b} → conj r a ≈ₛ conj r b → a ≈ₛ b
  conj-injective r {a} {b} e = mk≈ pt (sign≈ e)
    where
    pt : ∀ u → to a u ≡ to b u
    pt u = perm-inj (π r) (trans (cong (λ v → to r (to a v)) (sym (FP.inverseˡ (π r) {u})))
             (trans (fun≈ e (to r u)) (cong (λ v → to r (to b v)) (FP.inverseˡ (π r) {u}))))

  conj-cong : ∀ (r : SPerm (Fin n)) {a b} → a ≈ₛ b → conj r a ≈ₛ conj r b
  conj-cong r e = mk≈ (λ w → cong (to r) (fun≈ e _)) (sign≈ e)

module _ {n ℓ : ℕ} (cell : Fin n → ℕ × ℕ) (rowBound : ∀ i → proj₂ (cell i) <ℕ ℓ)
         (cell-inj : ∀ {i j} → cell i ≡ cell j → i ≡ j) where
  open Tableaux cell

  pos = TPB.pos cell rowBound cell-inj
  act = TPB.act cell rowBound cell-inj
  cols-act = TPB.cols-act cell rowBound cell-inj

  private
    S = SPermSetoid n
    open Membership S using (_∈_)

    CG : Tableau → _
    CG t = ColumnGroup _≟_ (pos t)

    fwd-cols : ∀ r t {c} → InColumnGroup (pos t) c → InColumnGroup (pos (act r t)) (conj r c)
    fwd-cols r t {c} hc x =
      trans (cols-act r t (src (pos (act r t)) (conj r c) x))
        (trans (cong (colOf (pos t)) (FP.inverseˡ (π r) {Inverse.from (π c) (Inverse.from (π r) x)}))
          (trans (hc (Inverse.from (π r) x)) (sym (cols-act r t x))))

    bwd-cols : ∀ r t {z} → InColumnGroup (pos (act r t)) z → InColumnGroup (pos t) (conj (invₚ r) z)
    bwd-cols r t {z} hz x =
      trans (sym (cols-act r t (Inverse.from (π z) (to r x))))
        (trans (hz (to r x))
          (trans (cols-act r t (to r x)) (cong (colOf (pos t)) (FP.inverseˡ (π r) {x}))))

    recover : ∀ r (z : SPerm (Fin n)) → z ≈ₛ conj r (conj (invₚ r) z)
    recover r z = mk≈ (λ w → sym (trans (FP.inverseʳ (π r)) (cong (to z) (FP.inverseʳ (π r))))) refl

  -- r σ r⁻¹ preserves the columns of r·t exactly when σ preserves those of t
  conj-ColumnGroup : ∀ (r : SPerm (Fin n)) t →
    Perm._↭_ S (map (conj r) (CG t)) (CG (act r t))
  conj-ColumnGroup r t = bag⇒↭ S
    (UniqueSP.map⁺ S S {f = conj r} (conj-injective r) (ColumnGroup-unique _≟_ (pos t)))
    (ColumnGroup-unique _≟_ (pos (act r t))) into onto
    where
    into : ∀ {z} → z ∈ map (conj r) (CG t) → z ∈ CG (act r t)
    into {z} m with MemP.∈-map⁻ S S m
    ... | x , x∈ , z≈ with ColumnGroup-∈ _≟_ (pos t) x∈
    ...   | hx , cx = MemP.∈-resp-≈ S (Setoid.sym S z≈)
            (∈-ColumnGroup _≟_ (pos (act r t)) {conj r x} (honest-conj r {x} hx , fwd-cols r t {x} cx))
      where open import Relation.Binary.Bundles using (Setoid)

    onto : ∀ {z} → z ∈ CG (act r t) → z ∈ map (conj r) (CG t)
    onto {z} m with ColumnGroup-∈ _≟_ (pos (act r t)) m
    ... | hz , cz = MemP.∈-resp-≈ S (Setoid.sym S (recover r z))
            (MemP.∈-map⁺ S S (conj-cong r)
              (∈-ColumnGroup _≟_ (pos t) {conj (invₚ r) z} (honest-conj (invₚ r) {z} hz , bwd-cols r t {z} cz)))
      where open import Relation.Binary.Bundles using (Setoid)
