{-# OPTIONS --safe --without-K #-}
-- Restriction of sums from the direct sum of m copies, and scalar absorption.
--
-- Setting. Tensors on a list of legs with local action `act` (one matrix per
-- leg) and witness-carrying restriction `Restricts S T` ("T is obtained from
-- S") come from agda-linear-algebra (`Tensor.Finite`, `Tensor.Restriction`).
-- The unit tensor ⟨m⟩ = Σ_{i<m} eᵢ ⊗ ⋯ ⊗ eᵢ is the pure decomposition `unit`;
-- ⟨m⟩ ⊗ T is its legwise Kronecker product with T (`Tensor.Legwise.Ops.kron`),
-- so leg v of ⟨m⟩ ⊗ T has alphabet [m] × Y_v, indexed by `combine i y`.
-- On at least one leg, (⟨m⟩ ⊗ T)((i₀,y₀),(i₁,y₁),…) is T(y) when all copy
-- labels iₖ agree and 0 otherwise: `unit-entry` reduces ⟨m⟩ to the term
-- selected by i₀, a product of identity-matrix entries I i₀ iₖ.
--
-- Results.
--   `act-copy`      for any maps M on the stacked alphabets and a pure label
--                   vector u = (u_v), act M (u ⊗ U) = act (contract M u) U,
--                   where (contract M u)_v(x,y) = Σᵢ u_v(i) M_v(x,(i,y));
--   `copy-sum`      (E1) for matrices A_{i,v}, i < m, the maps
--                   M_v(x,(i,y)) = A_{i,v}(x,y) satisfy
--                   act M (⟨m⟩ ⊗ T) ≈ Σᵢ act (A_{i,·}) T;
--   `copy-restricts` the same as a restriction witness;
--   `absorb`, `absorb-restricts`
--                   (E2) c · act (A ∷ As) T ≈ act ((c·A) ∷ As) T: a scalar in
--                   front of a restriction moves into the map on the first leg;
--   `weighted-copy-restricts`
--                   E1 and E2 together: Σᵢ cᵢ (⊗_v A_{i,v}) T is a restriction
--                   of ⟨m⟩ ⊗ T. This is the step "absorbing them at v₀ (E2) and
--                   collecting the terms (E1)" in Eto's proof of Theorem 4.3(a).
--
-- Proof of E1. ⟨m⟩ ⊗ T = Σᵢ (eᵢ ⊗ ⋯ ⊗ eᵢ) ⊗ T (linearity of `kron` in its
-- first argument), `act` is linear (`act-sum`), and contracting the copy
-- label of the stacked map with eᵢ selects the block A_{i,v} (`delta-left`).
-- E2 is distributivity of multiplication over the first sum in `act`.
--
-- Assumptions. R is a commutative semiring; no subtraction, division or
-- decidable equality is used. E2 needs a leg: on zero legs `act [] T = T`, so
-- c·T is a restriction of T only when c·T ≈ T
-- (`Arithmetic.CopyRestrictionExample.no-absorption-without-legs`). The legs
-- are encoded in the shape (e ∷ es), so the hypothesis V ≠ ∅ is a type.
-- E1 holds on every shape with the definition ⟨m⟩ = Σᵢ eᵢ^{⊗V}; on zero legs
-- this gives ⟨m⟩ = m, whereas the description "T(y) when all copy labels
-- agree" gives 1. Eto fixes V ≠ ∅ in §4.2, where the two descriptions agree.
--
-- Source. T. Eto, "The integers we thought we knew: Arithmetic tensor
-- geometry through the proofs of Alpöge and OpenAI", arXiv:2612.04265v1,
-- §4.2 (definition of ⟨m⟩ ⊗ T) and §4.3, facts (E1) and (E2) before the
-- proof of Theorem 4.3, https://arxiv.org/abs/2612.04265v1. Direct ports
-- of (E1) and (E2), with (E1) generalized from Eto's ℚ to any commutative
-- semiring. Both are elementary properties of Strassen's restriction
-- preorder (V. Strassen, The asymptotic spectrum of tensors, J. Reine Angew.
-- Math. 384 (1988), 102–152, https://doi.org/10.1515/crll.1988.384.102).
-- Tensor interface: agda-linear-algebra, pinned
-- commit e1633a8a3b0fa7303aada1072b2a004b98fa9303,
-- https://github.com/verify-right/agda-linear-algebra/tree/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.CopyRestriction {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ)
open import Data.List.Base using ([]; _∷_; map)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (const)
import Relation.Binary.PropositionalEquality as E
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.RestrictionCategory R using (restricts-map)
open import Tensor.Decomposition R using (Pure; []; _∷_; value; eval)
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops R using (kron)
open import Matrix.Kronecker R using (sum-combine)
open import Matrix.Base semiring using (delta-right)

------------------------------------------------------------------------
-- The unit tensor and the direct sum of m copies

-- Shape of ⟨m⟩ on the legs of a tensor of shape ds.
labels : ℕ → Shape → Shape
labels m = map (const m)

-- Each leg of ⟨m⟩ ⊗ T pairs a copy label with a letter of T.
copies : ∀ m ds → Zip N._*_ (labels m ds) ds (map (m N.*_) ds)
copies m []       = end
copies m (d ∷ ds) = leg (copies m ds)

-- eᵢ ⊗ ⋯ ⊗ eᵢ, with eᵢ the i-th row of the identity matrix.
diagonal : ∀ {m} ds → Fin m → Pure (labels m ds)
diagonal []       i = []
diagonal (d ∷ ds) i = I i ∷ diagonal ds i

-- ⟨m⟩ = Σ_{i<m} eᵢ ⊗ ⋯ ⊗ eᵢ.
unit : ∀ m ds → Tensor (labels m ds)
unit m ds = eval (diagonal ds)

-- ⟨m⟩ ⊗ T.
infixr 7 ⟨_⟩⊗_
⟨_⟩⊗_ : ∀ m {ds} → Tensor ds → Tensor (map (m N.*_) ds)
⟨ m ⟩⊗ T = kron (copies m _) (unit m _) T

-- On a nonempty shape the first copy label selects the diagonal term.
unit-entry : ∀ {m d ds} (i : Fin m) is → unit m (d ∷ ds) (i , is) ≈ value (diagonal ds i) is
unit-entry {m} {d} {ds} i is = begin
  sum {m} (λ k → I k i * value (diagonal ds k) is)
    ≈⟨ sum-cong-≋ {m} (λ k → *-comm (I k i) _) ⟩
  sum {m} (λ k → value (diagonal ds k) is * I k i)
    ≈⟨ delta-right i (λ k → value (diagonal ds k) is) ⟩
  value (diagonal ds i) is ∎

------------------------------------------------------------------------
-- Contracting the copy label

-- (contract M u)_v(x, y) = Σᵢ u_v(i) M_v(x, (i, y)).
contract : ∀ {m es ds} → Maps es (map (m N.*_) ds) → Pure (labels m ds) → Maps es ds
contract {ds = []}     []       []       = []
contract {m} {ds = d ∷ ds} (M ∷ Ms) (u ∷ us) =
  (λ x y → sum {m} (λ i → u i * M x (combine i y))) ∷ contract Ms us

-- Summing over a stacked alphabet: Σ_k f k (remQuot k) = Σᵢ Σ_y f (i,y) (i,y).
private
  sum-stacked : ∀ m {d} (h : Fin (m N.* d) → Fin m → Fin d → Carrier) →
    sum {m N.* d} (λ k → h k (proj₁ (remQuot {m} d k)) (proj₂ (remQuot {m} d k)))
      ≈ sum {m} (λ i → sum {d} (λ y → h (combine i y) i y))
  sum-stacked m {d} h = trans (sum-combine m {d} (λ k → h k (proj₁ (remQuot {m} d k)) (proj₂ (remQuot {m} d k))))
    (sum-cong-≋ {m} λ i → sum-cong-≋ {d} λ y → reflexive
      (E.cong (λ p → h (combine i y) (proj₁ p) (proj₂ p)) (remQuot-combine {k = d} i y)))

  -- a·(b·w) ≈ (b·a)·w
  rotate : ∀ a b w → a * (b * w) ≈ (b * a) * w
  rotate a b w = trans (sym (*-assoc a b w)) (*-cong (*-comm a b) refl)

-- Naturality of the action in the copy label: M (u ⊗ U) = (contract M u) U.
act-copy : ∀ {m es ds} (Ms : Maps es (map (m N.*_) ds)) (u : Pure (labels m ds)) (U : Tensor ds) →
  act Ms (kron (copies m ds) (value u) U) ≈ᵗ act (contract Ms u) U
act-copy {ds = []} [] [] U tt = *-identityˡ (U tt)
act-copy {m} {ds = d ∷ ds} (M ∷ Ms) (u ∷ us) U (x , xs) = begin
  sum {m N.* d} (λ k → M x k * act Ms (tail-at (kron (copies m (d ∷ ds)) (value (u ∷ us)) U) k) xs)
    ≈⟨ sum-cong-≋ {m N.* d} (λ k → *-cong refl (step (proj₁ (remQuot {m} d k)) (proj₂ (remQuot {m} d k)))) ⟩
  sum {m N.* d} (λ k → M x k * (u (proj₁ (remQuot {m} d k)) * W (proj₂ (remQuot {m} d k))))
    ≈⟨ sum-stacked m (λ k i y → M x k * (u i * W y)) ⟩
  sum {m} (λ i → sum {d} (λ y → M x (combine i y) * (u i * W y)))
    ≈⟨ ∑-comm {m} {d} (λ i y → M x (combine i y) * (u i * W y)) ⟩
  sum {d} (λ y → sum {m} (λ i → M x (combine i y) * (u i * W y)))
    ≈⟨ sum-cong-≋ {d} (λ y → trans (sum-cong-≋ {m} λ i → rotate (M x (combine i y)) (u i) (W y))
                                    (sym (*-distribʳ-sum (W y) (λ i → u i * M x (combine i y))))) ⟩
  sum {d} (λ y → sum {m} (λ i → u i * M x (combine i y)) * W y) ∎
  where
  W : Fin d → Carrier
  W y = act (contract Ms us) (tail-at U y) xs
  step : ∀ i y → act Ms (λ ks → (u i * value us (proj₁ (Tensor.Legwise.unpair (copies m ds) ks)))
                                  * U (y , proj₂ (Tensor.Legwise.unpair (copies m ds) ks))) xs
                 ≈ u i * W y
  step i y = begin
    act Ms (λ ks → (u i * value us _) * U (y , _)) xs
      ≈⟨ act-cong {As = Ms} ≋ᵐ-refl (λ ks → *-assoc (u i) _ _) xs ⟩
    act Ms (λ ks → u i * kron (copies m ds) (value us) (tail-at U y) ks) xs
      ≈⟨ act-scale Ms (u i) (kron (copies m ds) (value us) (tail-at U y)) xs ⟩
    u i * act Ms (kron (copies m ds) (value us) (tail-at U y)) xs
      ≈⟨ *-cong refl (act-copy Ms us (tail-at U y) xs) ⟩
    u i * W y ∎

------------------------------------------------------------------------
-- (E1) Restriction of sums from ⟨m⟩ ⊗ T

-- Matrices A_{i,v} for i < m, listed leg by leg.
data Family (m : ℕ) : Shape → Shape → Set c where
  []  : Family m [] []
  _∷_ : ∀ {e d es ds} → (Fin m → Matrix e d) → Family m es ds → Family m (e ∷ es) (d ∷ ds)

-- The i-th member (A_{i,v})_v.
at : ∀ {m es ds} → Family m es ds → Fin m → Maps es ds
at []       i = []
at (A ∷ F) i = A i ∷ at F i

-- M_v(x, (i, y)) = A_{i,v}(x, y).
stack : ∀ {m es ds} → Family m es ds → Maps es (map (m N.*_) ds)
stack []                  = []
stack {m} (_∷_ {d = d} A F) = (λ x k → A (proj₁ (remQuot {m} d k)) x (proj₂ (remQuot {m} d k))) ∷ stack F

-- Contracting the stacked maps with eᵢ gives the i-th member.
contract-stack : ∀ {m es ds} (F : Family m es ds) (i : Fin m) →
  contract (stack F) (diagonal ds i) ≋ᵐ at F i
contract-stack []                  i = []
contract-stack {m} (_∷_ {d = d} A F) i =
  (λ x y → trans (sum-cong-≋ {m} λ j → *-cong refl (reflexive
                    (E.cong (λ p → A (proj₁ p) x (proj₂ p)) (remQuot-combine {k = d} j y))))
                 (delta-left i (λ j → A j x y)))
  ∷ contract-stack F i

-- kron is linear in its first argument.
private
  kron-eval : ∀ {m ds r} (f : Fin r → Pure (labels m ds)) (T : Tensor ds) →
    kron (copies m ds) (eval f) T ≈ᵗ λ x → sum {r} (λ i → kron (copies m ds) (value (f i)) T x)
  kron-eval {r = r} f T x = *-distribʳ-sum {r} _ (λ i → value (f i) _)

copy-sum : ∀ {m es ds} (F : Family m es ds) (T : Tensor ds) →
  act (stack F) (⟨ m ⟩⊗ T) ≈ᵗ λ x → sum {m} (λ i → act (at F i) T x)
copy-sum {m} {ds = ds} F T x = begin
  act (stack F) (⟨ m ⟩⊗ T) x
    ≈⟨ act-cong {As = stack F} ≋ᵐ-refl (kron-eval (diagonal ds) T) x ⟩
  act (stack F) (λ z → sum {m} (λ i → kron (copies m ds) (value (diagonal ds i)) T z)) x
    ≈⟨ act-sum (stack F) (λ i → kron (copies m ds) (value (diagonal ds i)) T) x ⟩
  sum {m} (λ i → act (stack F) (kron (copies m ds) (value (diagonal ds i)) T) x)
    ≈⟨ sum-cong-≋ {m} (λ i → trans (act-copy (stack F) (diagonal ds i) T x)
                                   (act-cong (contract-stack F i) (λ _ → refl) x)) ⟩
  sum {m} (λ i → act (at F i) T x) ∎

copy-restricts : ∀ {m es ds} (F : Family m es ds) (T : Tensor ds) →
  Restricts (⟨ m ⟩⊗ T) (λ x → sum {m} (λ i → act (at F i) T x))
copy-restricts F T = restricts (stack F) (copy-sum F T)

------------------------------------------------------------------------
-- (E2) Scalar absorption at the first leg

scaleʰ : ∀ {e d es ds} → Carrier → Maps (e ∷ es) (d ∷ ds) → Maps (e ∷ es) (d ∷ ds)
scaleʰ a (A ∷ As) = (λ x y → a * A x y) ∷ As

absorb : ∀ {e d es ds} (a : Carrier) (As : Maps (e ∷ es) (d ∷ ds)) (T : Tensor (d ∷ ds)) →
  act (scaleʰ a As) T ≈ᵗ λ x → a * act As T x
absorb {d = d} a (A ∷ As) T (x , xs) =
  trans (sum-cong-≋ {d} λ y → *-assoc a (A x y) _) (sym (*-distribˡ-sum {d} a _))

absorb-restricts : ∀ {e d es ds} (a : Carrier) {S : Tensor (d ∷ ds)} {T : Tensor (e ∷ es)} →
  Restricts S T → Restricts S (λ x → a * T x)
absorb-restricts a = restricts-map (scaleʰ a) (λ S → S) (λ T x → a * T x) (λ e x → *-cong refl (e x)) (absorb a)

------------------------------------------------------------------------
-- E1 and E2 together: Σᵢ cᵢ (⊗_v A_{i,v}) T ≤ ⟨m⟩ ⊗ T.

weigh : ∀ {m e d es ds} → (Fin m → Carrier) → Family m (e ∷ es) (d ∷ ds) → Family m (e ∷ es) (d ∷ ds)
weigh w (A ∷ F) = (λ i x y → w i * A i x y) ∷ F

weighted-copy-restricts : ∀ {m e d es ds} (w : Fin m → Carrier) (F : Family m (e ∷ es) (d ∷ ds))
  (T : Tensor (d ∷ ds)) → Restricts (⟨ m ⟩⊗ T) (λ x → sum {m} (λ i → w i * act (at F i) T x))
weighted-copy-restricts {m} w (A ∷ F) T = restricts (stack (weigh w (A ∷ F))) λ x →
  trans (copy-sum (weigh w (A ∷ F)) T x) (sum-cong-≋ {m} λ i → absorb (w i) (A i ∷ at F i) T x)
