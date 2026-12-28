{-# OPTIONS --safe --without-K #-}
-- The embedding of tensors with exactly k+1 legs into `Arithmetic.PreflatWorld.world`,
-- and the hypotheses of `Arithmetic.PreflatRegroup.Regroup` and
-- `Arithmetic.PreflatGrouping.Triangle` that it satisfies.
--
--   emb p X = obj _ p X                       (the arity proof p : length ds ≡ k+1)
--   emb-restr   Restricts X U → emb U ≲ emb X                   (definitional)
--   emb-kron    emb (kron z X Y) ≲ emb X ⊗ emb Y, any Zip witness z
--               (a Zip witness is the canonical one: `zip-canon`)
--   emb-unit    emb (unit m ds) ≲ ⟨m⟩ for |ds| = k+1 (relabel legs by the identity: `idFn`)
--   emb-nz      emb (triangle (w+1)) is nonzero for k = 2 (the entry at the all-zero letters is 1)
-- No preflat is constructed.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (0ℓ)
open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)

module Arithmetic.PreflatEmbedding (R : CommutativeSemiring 0ℓ 0ℓ)
  (let open CommutativeSemiring R hiding (zero))
  (_≟_ : Decidable _≈_)
  (inv : ∀ {x} → ¬ x ≈ 0# → ∃ λ y → x * y ≈ 1#)
  (1≉0 : ¬ 1# ≈ 0#)
  (k : ℕ) where

open import Data.Fin.Base using (Fin; zero; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.List.Base using (List; []; _∷_; map; length; zipWith)
open import Data.List.Properties using (length-map)
open import Data.Nat.Properties using (suc-injective)
open import Data.Unit.Base using (tt)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts-refl)
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops R using (kron)
open import Tensor.Decomposition R using (value)
open import Arithmetic.Preflat using (TensorWorld)
open import Arithmetic.CopyRestriction R using (unit; labels; diagonal)
open import Tensor.Reindex R using (Legs; []; _∷_; at; restricts-along)
open import Arithmetic.PreflatWorld R _≟_ inv 1≉0 k
open import Arithmetic.TriangleSelection R using (triangle; three)
open import Matrix.IdentityBlocks (CommutativeSemiring.semiring R) using (I-same)
open TensorWorld world using (_≲_; _⊗_; ⟨_⟩; IsZero)

emb : ∀ {ds} → length ds ≡ suc k → Tensor ds → Obj
emb p X = obj _ p X

emb-restr : ∀ {ds es} (p : length ds ≡ suc k) (q : length es ≡ suc k) {X : Tensor ds} {U : Tensor es} →
  Restricts X U → emb q U ≲ emb p X
emb-restr p q r = r

------------------------------------------------------------------------
-- Kronecker products do not depend on the Zip witness

zip-eq : ∀ {op ds es fs} → Zip op ds es fs → zipWith op ds es ≡ fs
zip-eq end     = E.refl
zip-eq (leg z) = E.cong (_ ∷_) (zip-eq z)

leg-subst : ∀ {op d e ds es fs gs} (q : fs ≡ gs) (z : Zip op ds es fs) →
  E.subst (Zip op (d ∷ ds) (e ∷ es)) (E.cong (op d e ∷_) q) (leg z) ≡ leg (E.subst (Zip op ds es) q z)
leg-subst E.refl z = E.refl

-- Every Zip witness is the canonical `zipOf`, transported along `zip-eq`.
zip-canon : ∀ {ds es fs} (z : Zip N._*_ ds es fs) (len : length ds ≡ length es) →
  E.subst (Zip N._*_ ds es) (zip-eq z) (zipOf ds es len) ≡ z
zip-canon end     len = E.refl
zip-canon (leg {ds = ds} {es = es} z) len =
  E.trans (leg-subst (zip-eq z) (zipOf ds es (suc-injective len))) (E.cong leg (zip-canon z (suc-injective len)))

private
  kron-subst : ∀ {ds es gs fs} (q : gs ≡ fs) (zg : Zip N._*_ ds es gs) (X : Tensor ds) (Y : Tensor es) →
    Restricts (kron zg X Y) (kron (E.subst (Zip N._*_ ds es) q zg) X Y)
  kron-subst E.refl zg X Y = restricts-refl _

  kron-zip : ∀ {ds es fs} (z : Zip N._*_ ds es fs) (len : length ds ≡ length es) (X : Tensor ds) (Y : Tensor es) →
    Restricts (kron (zipOf ds es len) X Y) (kron z X Y)
  kron-zip {ds} {es} z len X Y =
    E.subst (λ w → Restricts (kron (zipOf ds es len) X Y) (kron w X Y)) (zip-canon z len)
            (kron-subst (zip-eq z) (zipOf ds es len) X Y)

emb-kron : ∀ {ds es fs} (p : length ds ≡ suc k) (q : length es ≡ suc k) (r : length fs ≡ suc k)
  (z : Zip N._*_ ds es fs) (X : Tensor ds) (Y : Tensor es) → emb r (kron z X Y) ≲ (emb p X ⊗ emb q Y)
emb-kron p q r z X Y = kron-zip z (E.trans p (E.sym q)) X Y

------------------------------------------------------------------------
-- ⟨m⟩ on any shape of length k+1

idFn : ∀ {m} ds es → length ds ≡ length es → Legs (labels m ds) (labels m es)
idFn []       []       _ = []
idFn (d ∷ ds) (e ∷ es) p = (λ i → i) ∷ idFn ds es (suc-injective p)

diag-idFn : ∀ {m} ds es (p : length ds ≡ length es) (i : Fin m) j →
  value (diagonal es i) (at (idFn ds es p) j) ≈ value (diagonal ds i) j
diag-idFn []       []       p i tt       = refl
diag-idFn (d ∷ ds) (e ∷ es) p i (j , js) = *-cong refl (diag-idFn ds es (suc-injective p) i js)

unit-relabel : ∀ {m} ds es (p : length ds ≡ length es) j →
  unit m es (at (idFn ds es p) j) ≈ unit m ds j
unit-relabel {m} ds es p j = sum-cong-≋ {m} (λ i → diag-idFn ds es p i j)

emb-unit : ∀ m {ds} (p : length ds ≡ suc k) (q : length (labels m ds) ≡ suc k) →
  emb q (unit m ds) ≲ ⟨ m ⟩
emb-unit m {ds} p q = restricts-along (idFn ds shape₀ (E.trans p (E.sym (length-replicate (suc k)))))
  (unit-relabel ds shape₀ _)
  where open import Data.List.Properties using (length-replicate)

------------------------------------------------------------------------
-- Three legs: the triangle tensor is nonzero

module Triangle (k≡2 : k ≡ 2) where

  three-len : ∀ m → length (three m) ≡ suc k
  three-len m = E.sym (E.cong suc k≡2)

  embᵗ : ∀ {m} → Tensor (three m) → Obj
  embᵗ {m} = emb (three-len m)

  embᵗ-restr : ∀ {m n} {X : Tensor (three m)} {U : Tensor (three n)} → Restricts X U → embᵗ U ≲ embᵗ X
  embᵗ-restr {m} {n} = emb-restr (three-len m) (three-len n)

  embᵗ-kron : ∀ a b (X : Tensor (three a)) (Y : Tensor (three b)) →
    embᵗ (kron (leg (leg (leg end))) X Y) ≲ (embᵗ X ⊗ embᵗ Y)
  embᵗ-kron a b = emb-kron (three-len a) (three-len b) (three-len (a N.* b)) (leg (leg (leg end)))

  embᵗ-nz : ∀ w → ¬ IsZero (embᵗ {suc w N.* suc w} (triangle (suc w)))
  embᵗ-nz w h = 1≉0 (trans (sym entry) (h (c , c , c , tt)))
    where
    c : Fin (suc w N.* suc w)
    c = combine {suc w} {suc w} zero zero
    rq : remQuot {suc w} (suc w) c E.≡ (zero , zero)
    rq = remQuot-combine {suc w} {suc w} zero zero
    entry : triangle (suc w) (c , c , c , tt) ≈ 1#
    entry = E.subst (λ r → I (proj₁ r) (proj₁ r) * (I (proj₂ r) (proj₁ r) * I (proj₂ r) (proj₂ r)) ≈ 1#)
      (E.sym rq)
      (trans (*-cong (I-same {suc w} zero) (trans (*-cong (I-same {suc w} zero) (I-same {suc w} zero)) (*-identityˡ 1#))) (*-identityˡ 1#))
