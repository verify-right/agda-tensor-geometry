{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Integer.Base as ℤ using (ℤ)

-- The `FermionPairedAssembly.Data` of the fermion crossing.
--
-- Fix n modes, energy bounds H (labels) and E (external states), a shift s : ℤ. Let
--   es : Fin size → State n         the nonempty states of energy ≤ H (`FermionStateBridge`),
--   α, β : Fin N → State n          the states of energy ≤ E (`enumℤ E`),
--   xsP = enumℤ (E+H+2s),  xsM = enumℤ (E+H−2s),
-- all indexed through `lookup`. The block of the second state j is the pair
--   tag j = (degree j, energy j) ∈ Fin (H+1) × Fin (H+1)   (b = (H+1)² blocks),
-- since the multiplier index L = order (energy i) (energy j) and the sign (−1)^(|i||j|) depend on j only
-- through this pair. With L = order (energy i) e, d = |j|, e = energy j, a ≤ H:
--   wP i (d,e) a = [|i| = d] · multiplier L a,        wM i (d,e) a = −wP i (d,e) a · (−1)^(|i| d),
--   YL i (d,e) a y k = blockMode i (−s−1−L+a) α_y xsP_k,   YR j a k z = blockMode j (s−a) xsP_k β_z,
--   ZL i (d,e) a z k = blockMode i (−s−1−L+a) xsM_k β_z,   ZR j a y k = blockMode j (s−a) α_y xsM_k,
-- transported along ℤ → R. The channel sizes are b·A·P and b·A·Q, A = H+1.
--
-- `paired-of` : the Lean `CoefficientIdentity pairing blockMode` (in the Fin-indexed form
-- `CoefficientIdentityLookup`) gives `Paired C plus minus`, C = the state pairing matrix of
-- `FermionStateBridge`.
--
-- Source: constructive counterpart of `Fermion.split`, `Fermion.split_entry` and `Fermion.tag` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionFactor.lean
-- Differences from the Lean: the guard `i.card = k.1.1` and the tag test `k.1 = tag j` are the two
-- Kronecker deltas of `FermionChannels.select` and the guard of `wP`; the Lean hypothesis `hzero`
-- (C i j = 0 for |i| ≠ |j|) is `blockwise-off`.
module Arithmetic.FermionPairedData {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (H E : ℕ) (s : ℤ) where

open import Data.Nat.Base as ℕ using (ℕ; suc; _<_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; -_; _-_; 1ℤ)
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Data.Vec.Properties using (≡-dec)
open import Data.Bool.Properties using () renaming (_≟_ to _≟B_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; cong; cong₂)

open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (energy; enumerate; sound)
open import Arithmetic.FermionModes using (ι; blockMode; signLength; indicator)
open import Arithmetic.FermionOrder using (order)
open import Arithmetic.FermionClear using (multiplier)
open import Arithmetic.FermionStateCount using (degree²≤energy; Unique-enumerate)
open import Arithmetic.FermionStateBridge R {n} H using (size; es; es-inv; C)
open import Arithmetic.FermionCoefficientIdentity n using (enumℤ; ε; pairing; δˢ; CoefficientIdentityLookup)
open import Arithmetic.FermionEnergyInverse using (blockwise-off)
import Arithmetic.FermionPascal as Pascal
import Arithmetic.LabelEnumeration as LE
import Matrix.Base as MB
open import Finite.BoundedSumFin ℤP.+-*-commutativeRing using (sumN-fin)
open import Polynomial.BoundedSum ℤP.+-*-commutativeRing using (sumN)

private module RR = CommutativeRing R
open RR using (Carrier; _≈_; 0#; 1#; sym; trans; refl; +-cong; *-cong; semiring; commutativeSemiring)
  renaming (_+_ to _⊕_; _*_ to _⊗_; -_ to ⊖_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Arithmetic.IntegerTransport R using (fromℤ; fromℤ-+; fromℤ-*; fromℤ-neg)
open import Arithmetic.CrossingBridge R using (fromℤ-sum; fromℤ-0; fromℤ-1; reflℤ)
open MB semiring using (Matrix; I; sum; sum-cong-≋; sum-zero)
open import Matrix.IdentityBlocks semiring using (I-same; I-off)
open import Arithmetic.FermionPairedAssembly commutativeSemiring using (Data; paired; plusCut; minusCut)
open import Arithmetic.FermionChannels commutativeSemiring using (module Assembly)
open import Arithmetic.CrossingInverse commutativeSemiring using (Paired)
open import Relation.Binary.Reasoning.Setoid RR.setoid

private module ZM = MB (CommutativeRing.semiring ℤP.+-*-commutativeRing)

------------------------------------------------------------------------
-- Index sets

αs xsP xsM : List (State n)
αs  = enumℤ (ι E)
xsP = enumℤ (ι E + ι H + (ι 2 * s))
xsM = enumℤ (ι E + ι H - (ι 2 * s))

N P Q A b : ℕ
N = length αs
P = length xsP
Q = length xsM
A = suc H
b = suc H ℕ.* suc H

energy≤H : ∀ j → energy (es j) ≤ H
energy≤H j = proj₂ (proj₂ (es-inv j))

degree≤H : ∀ j → degree (es j) ≤ H
degree≤H j = ℕP.≤-trans (d≤dd (degree (es j))) (ℕP.≤-trans (degree²≤energy (es j)) (energy≤H j))
  where d≤dd : ∀ d → d ≤ d ℕ.* d
        d≤dd ℕ.zero = ℕ.z≤n
        d≤dd (suc d) = ℕP.m≤m*n (suc d) (suc d)

-- The block of a second state: (degree, energy).
dFin eFin : Fin size → Fin (suc H)
dFin j = fromℕ< (ℕ.s≤s (degree≤H j))
eFin j = fromℕ< (ℕ.s≤s (energy≤H j))

tag : Fin size → Fin b
tag j = combine (dFin j) (eFin j)

dOf eOf : Fin b → ℕ
dOf u = toℕ (proj₁ (remQuot {suc H} (suc H) u))
eOf u = toℕ (proj₂ (remQuot {suc H} (suc H) u))

tag-d : ∀ j → dOf (tag j) ≡ degree (es j)
tag-d j = P.trans (cong (λ p → toℕ (proj₁ p)) (FP.remQuot-combine (dFin j) (eFin j))) (FP.toℕ-fromℕ< _)

tag-e : ∀ j → eOf (tag j) ≡ energy (es j)
tag-e j = P.trans (cong (λ p → toℕ (proj₂ p)) (FP.remQuot-combine (dFin j) (eFin j))) (FP.toℕ-fromℕ< _)

------------------------------------------------------------------------
-- The data

guard : ∀ {Pr : Set} → Dec Pr → Carrier → Carrier
guard (yes _) x = x
guard (no _)  x = 0#

Lx : Fin size → ℕ → ℕ
Lx i e = order (energy (es i)) e

-- Exponent −s−1−L+a of the first factor.
sh : Fin size → ℕ → ℕ → ℤ
sh i e a = - s - 1ℤ - ι (Lx i e) + ι a

wP₀ wM₀ : Fin size → ℕ → ℕ → ℕ → Carrier
wP₀ i d e a = guard (degree (es i) ℕP.≟ d) (fromℤ (multiplier (Lx i e) a))
wM₀ i d e a = ⊖ (wP₀ i d e a ⊗ fromℤ (signLength (degree (es i) ℕ.* d)))

-- The mode-matrix entries over ℤ.
bYL : Fin size → ℕ → ℕ → Fin N → Fin P → ℤ
bYL i e a y k = blockMode (es i) (sh i e a) (lookup αs y) (lookup xsP k)
bZL' : Fin size → ℕ → ℕ → Fin N → Fin Q → ℤ
bZL' i e a z k = blockMode (es i) (sh i e a) (lookup xsM k) (lookup αs z)
bYR : Fin size → ℕ → Fin P → Fin N → ℤ
bYR j a k z = blockMode (es j) (s - ι a) (lookup xsP k) (lookup αs z)
bZR : Fin size → ℕ → Fin N → Fin Q → ℤ
bZR j a y k = blockMode (es j) (s - ι a) (lookup αs y) (lookup xsM k)

YL₀ : Fin size → ℕ → ℕ → Fin N → Fin P → Carrier
YL₀ i e a y k = fromℤ (bYL i e a y k)
ZL₀ : Fin size → ℕ → ℕ → Fin N → Fin Q → Carrier
ZL₀ i e a z k = fromℤ (bZL' i e a z k)
YR₀ : Fin size → ℕ → Fin P → Fin N → Carrier
YR₀ j a k z = fromℤ (bYR j a k z)
ZR₀ : Fin size → ℕ → Fin N → Fin Q → Carrier
ZR₀ j a y k = fromℤ (bZR j a y k)

D : Data size N b A P Q
D = record
  { tag = tag
  ; wP = λ i u a → wP₀ i (dOf u) (eOf u) (toℕ a)
  ; wM = λ i u a → wM₀ i (dOf u) (eOf u) (toℕ a)
  ; YL = λ i u a y k → YL₀ i (eOf u) (toℕ a) y k
  ; YR = λ j a k z → YR₀ j (toℕ a) k z
  ; ZL = λ i u a z k → ZL₀ i (eOf u) (toℕ a) z k
  ; ZR = λ j a y k → ZR₀ j (toℕ a) y k
  }

-- The right-hand side of the weighted coefficient identity at block (d, e).
rhs : Fin size → Fin size → Fin N → Fin N → ℕ → ℕ → Carrier
rhs i j y z d e = sum {A} (λ a →
  wP₀ i d e (toℕ a) ⊗ sum {P} (λ k → YL₀ i e (toℕ a) y k ⊗ YR₀ j (toℕ a) k z)
  ⊕ wM₀ i d e (toℕ a) ⊗ sum {Q} (λ k → ZL₀ i e (toℕ a) z k ⊗ ZR₀ j (toℕ a) y k))

------------------------------------------------------------------------
-- The identity matrix of the external states

δ-aux : ∀ (y z : Fin N) (d : Dec (lookup αs y ≡ lookup αs z)) → fromℤ (indicator d) ≈ I y z
δ-aux y z (yes e) = P.subst (λ w → fromℤ 1ℤ ≈ I y w) (inj e) (trans fromℤ-1 (sym (I-same y)))
  where inj = LE.lookup-injective ℤP.+-*-commutativeRing (Unique-enumerate n E)
δ-aux y z (no ne) = trans fromℤ-0 (sym (I-off y z (λ yz → ne (cong (lookup αs) yz))))

δ-lookup : ∀ y z → fromℤ (δˢ (lookup αs y) (lookup αs z)) ≈ I y z
δ-lookup y z = δ-aux y z (≡-dec _≟B_ (lookup αs y) (lookup αs z))

------------------------------------------------------------------------
-- Different degrees: both sides vanish

private
  guard-no : ∀ {Pr : Set} (q : Dec Pr) → (Pr → ⊥) → ∀ x → guard q x ≈ 0#
  guard-no (yes p) np x = ⊥-elim (np p)
  guard-no (no _) np x = refl

  guard-yes : ∀ {Pr : Set} (q : Dec Pr) → Pr → ∀ x → guard q x ≈ x
  guard-yes (yes _) p x = refl
  guard-yes (no np) p x = ⊥-elim (np p)

  zero-term : ∀ (w x e y : Carrier) → w ≈ 0# → w ⊗ x ⊕ (⊖ (w ⊗ e)) ⊗ y ≈ 0#
  zero-term w x e y w0 = trans (+-cong (*-cong w0 refl) (*-cong (RR.-‿cong (*-cong w0 refl)) refl))
    (solve 3 (λ x e y → con (+ 0) :* x :+ (:- (con (+ 0) :* e)) :* y := con (+ 0)) refl x e y)

unequal-case : ∀ i j y z → degree (es i) ≢ degree (es j) → C i j ⊗ I y z ≈ rhs i j y z (degree (es j)) (energy (es j))
unequal-case i j y z ne = trans (trans (*-cong cij refl) (RR.zeroˡ _)) (sym (trans (sum-cong-≋ {A} (λ a → summand a)) (sum-zero A)))
  where
    cij : C i j ≈ 0#
    cij = reflℤ (cong fromℤ (blockwise-off (λ d → Pascal.pairing {n} {d}) (es i) (es j) ne))
    summand : ∀ a → wP₀ i (degree (es j)) (energy (es j)) (toℕ a) ⊗ sum {P} (λ k → YL₀ i (energy (es j)) (toℕ a) y k ⊗ YR₀ j (toℕ a) k z)
      ⊕ wM₀ i (degree (es j)) (energy (es j)) (toℕ a) ⊗ sum {Q} (λ k → ZL₀ i (energy (es j)) (toℕ a) z k ⊗ ZR₀ j (toℕ a) y k) ≈ 0#
    summand a = zero-term _ _ _ _ (guard-no (degree (es i) ℕP.≟ degree (es j)) ne _)

------------------------------------------------------------------------
-- Equal degrees: the coefficient identity, termwise

private
  alg : ∀ (m sp e sm : Carrier) → m ⊗ (sp ⊕ ⊖ (e ⊗ sm)) ≈ (m ⊗ sp) ⊕ (⊖ (m ⊗ e)) ⊗ sm
  alg = solve 4 (λ m sp e sm → m :* (sp :+ :- (e :* sm)) := (m :* sp) :+ (:- (m :* e)) :* sm) refl

  -- The ℤ-summand of the coefficient identity (a : ℕ).
  SP SM : Fin size → Fin size → Fin N → Fin N → ℕ → ℤ
  SP i j y z a = ZM.sum {P} (λ k → bYL i (energy (es j)) a y k * bYR j a k z)
  SM i j y z a = ZM.sum {Q} (λ k → bZR j a y k * bZL' i (energy (es j)) a z k)

  Fz : Fin size → Fin size → Fin N → Fin N → ℕ → ℤ
  Fz i j y z a = multiplier (order (energy (es i)) (energy (es j))) a *
    (SP i j y z a - ε (es i) (es j) * SM i j y z a)

  hP : ∀ i j y z a → fromℤ (SP i j y z a) ≈ sum {P} (λ k → YL₀ i (energy (es j)) a y k ⊗ YR₀ j a k z)
  hP i j y z a = trans (fromℤ-sum P (λ k → bYL i (energy (es j)) a y k * bYR j a k z))
    (sum-cong-≋ {P} (λ k → fromℤ-* (bYL i (energy (es j)) a y k) (bYR j a k z)))

  hM : ∀ i j y z a → fromℤ (SM i j y z a) ≈ sum {Q} (λ k → ZL₀ i (energy (es j)) a z k ⊗ ZR₀ j a y k)
  hM i j y z a = trans (fromℤ-sum Q (λ k → bZR j a y k * bZL' i (energy (es j)) a z k))
    (sum-cong-≋ {Q} (λ k → trans (fromℤ-* (bZR j a y k) (bZL' i (energy (es j)) a z k)) (RR.*-comm _ _)))

  term : ∀ i j y z a → degree (es i) ≡ degree (es j) → fromℤ (Fz i j y z a) ≈
    wP₀ i (degree (es j)) (energy (es j)) a ⊗ sum {P} (λ k → YL₀ i (energy (es j)) a y k ⊗ YR₀ j a k z)
    ⊕ wM₀ i (degree (es j)) (energy (es j)) a ⊗ sum {Q} (λ k → ZL₀ i (energy (es j)) a z k ⊗ ZR₀ j a y k)
  term i j y z a hd = begin
    fromℤ (Fz i j y z a)
      ≈⟨ fromℤ-* m (SP i j y z a - ε (es i) (es j) * SM i j y z a) ⟩
    fromℤ m ⊗ fromℤ (SP i j y z a - ε (es i) (es j) * SM i j y z a)
      ≈⟨ *-cong refl (fromℤ-+ (SP i j y z a) (- (ε (es i) (es j) * SM i j y z a))) ⟩
    fromℤ m ⊗ (fromℤ (SP i j y z a) ⊕ fromℤ (- (ε (es i) (es j) * SM i j y z a)))
      ≈⟨ *-cong refl (+-cong (hP i j y z a) (fromℤ-neg (ε (es i) (es j) * SM i j y z a))) ⟩
    fromℤ m ⊗ (sP ⊕ ⊖ fromℤ (ε (es i) (es j) * SM i j y z a))
      ≈⟨ *-cong refl (+-cong refl (RR.-‿cong (fromℤ-* (ε (es i) (es j)) (SM i j y z a)))) ⟩
    fromℤ m ⊗ (sP ⊕ ⊖ (fromℤ (ε (es i) (es j)) ⊗ fromℤ (SM i j y z a)))
      ≈⟨ *-cong refl (+-cong refl (RR.-‿cong (*-cong refl (hM i j y z a)))) ⟩
    fromℤ m ⊗ (sP ⊕ ⊖ (fromℤ (ε (es i) (es j)) ⊗ sM))
      ≈⟨ alg (fromℤ m) sP (fromℤ (ε (es i) (es j))) sM ⟩
    (fromℤ m ⊗ sP) ⊕ (⊖ (fromℤ m ⊗ fromℤ (ε (es i) (es j)))) ⊗ sM
      ≈⟨ +-cong (*-cong (sym wp) refl) (*-cong (RR.-‿cong (*-cong (sym wp) refl)) refl) ⟩
    wP₀ i (degree (es j)) (energy (es j)) a ⊗ sP ⊕ wM₀ i (degree (es j)) (energy (es j)) a ⊗ sM ∎
    where
      m = multiplier (order (energy (es i)) (energy (es j))) a
      sP = sum {P} (λ k → YL₀ i (energy (es j)) a y k ⊗ YR₀ j a k z)
      sM = sum {Q} (λ k → ZL₀ i (energy (es j)) a z k ⊗ ZR₀ j a y k)
      wp = guard-yes (degree (es i) ℕP.≟ degree (es j)) hd (fromℤ m)

equal-case : CoefficientIdentityLookup pairing blockMode → ∀ i j y z → degree (es i) ≡ degree (es j) →
  C i j ⊗ I y z ≈ rhs i j y z (degree (es j)) (energy (es j))
equal-case h i j y z hd = begin
  C i j ⊗ I y z
    ≈⟨ *-cong refl (sym (δ-lookup y z)) ⟩
  fromℤ (pairing (es i) (es j)) ⊗ fromℤ (δˢ α β)
    ≈⟨ sym (fromℤ-* (pairing (es i) (es j)) (δˢ α β)) ⟩
  fromℤ (pairing (es i) (es j) * δˢ α β)
    ≈⟨ reflℤ (cong fromℤ (h H E s (es i) (es j) α β (proj₁ (es-inv i)) hd (energy≤H i) (energy≤H j) hα hβ)) ⟩
  fromℤ (sumN (suc H) (Fz i j y z))
    ≈⟨ reflℤ (cong fromℤ (sumN-fin (suc H) (Fz i j y z))) ⟩
  fromℤ (ZM.sum {A} (λ a → Fz i j y z (toℕ a)))
    ≈⟨ fromℤ-sum A (λ a → Fz i j y z (toℕ a)) ⟩
  sum {A} (λ a → fromℤ (Fz i j y z (toℕ a)))
    ≈⟨ sum-cong-≋ {A} (λ a → term i j y z (toℕ a) hd) ⟩
  rhs i j y z (degree (es j)) (energy (es j)) ∎
  where
    α β : State n
    α = lookup αs y
    β = lookup αs z
    hα : energy α ≤ E
    hα = sound E α (∈-lookup {xs = αs} y)
    hβ : energy β ≤ E
    hβ = sound E β (∈-lookup {xs = αs} z)

------------------------------------------------------------------------
-- The weighted coefficient identity at every block

key : CoefficientIdentityLookup pairing blockMode → ∀ i j y z d e → d ≡ degree (es j) → e ≡ energy (es j) →
  C i j ⊗ I y z ≈ rhs i j y z d e
key h i j y z d e P.refl P.refl = go (degree (es i) ℕP.≟ degree (es j))
  where
    go : Dec (degree (es i) ≡ degree (es j)) → C i j ⊗ I y z ≈ rhs i j y z (degree (es j)) (energy (es j))
    go (yes hd) = equal-case h i j y z hd
    go (no ne)  = unequal-case i j y z ne

-- Lean `Fermion.split_entry`, for the paired data of the fermion crossing.
paired-of : CoefficientIdentityLookup pairing blockMode →
  Paired C (Assembly.plus (Data.tag D) (plusCut D) (minusCut D)) (Assembly.minus (Data.tag D) (plusCut D) (minusCut D))
paired-of h = paired D C (λ i j y z → key h i j y z (dOf (tag j)) (eOf (tag j)) (tag-d j) (tag-e j))
