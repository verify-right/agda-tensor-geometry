{-# OPTIONS --safe --without-K #-}
-- Greedy flush completed to a basis: the transition matrix U is invertible.
--
-- Setting. K is a field (commutative ring with decidable equality, inverses, 1 ≢ 0), V = K^d is the pointwise module
-- `Algebra.PointwiseModule`, and the columns of the greedy run (`Arithmetic.GreedyIterate`) are listed newest first.
--
-- Mathematics. Let u_{t-1},…,u₀ be the columns of a run with t ≥ every rᵢ. Every row of every block has been used, so a
-- column added later is constrained by no block, and the span argument of `Arithmetic.GreedyFlushSpan` is unchanged by
-- adding columns (`Span` is monotone in its generators). Hence the run may be followed by an identity-block phase that
-- adds coordinate vectors, with no further scalar requirement. If the first t columns are independent, d − t coordinate
-- vectors complete them to d independent columns, and d independent vectors span K^d (Arithmetic.BasisCompletion):
-- the d × d matrix U of the completed flush is invertible, and every Mᵢ v still lies in the span of the images of the
-- columns.
--
-- Results.
--   * `Comb⇒Span`: a linear combination of a list lies in the module-theoretic span `FlushState.Span` of its members
--     (the bridge between `RankSeparation.Comb` and the flush spans);
--   * `Fresh⇒Indep`: freshness stated with `Span` (`GreedyIterate.Fresh`, `FlushFresh`) gives `BasisCompletion.Indep`;
--   * `complete-ext`: an independent list is extended at the front by coordinate vectors to d independent vectors;
--   * `flush-basis`: for a run of t ≥ every rᵢ steps with independent columns, the completed list es ++ us has length d,
--     is independent, spans K^d, and Mᵢ v lies in the span of the images of its members;
--   * `run-indep`: if some block has rᵢ₀ = t, the columns of the run are independent. This holds because each block
--     keeps the invariant "residual of its biorthogonal system vanishes on its columns" (`BiorthogonalResidual.res-ext`),
--     and the chosen column has q(res u) ≠ 0 (`GreedyIterate.Blk.res0`, `Blk.fresh`);
--   * `flush-invertible`, `flush-invertible-sharp`: the two combined; the sharp form needs c₊ + 1 distinct scalars only.
-- The coordinate vectors are not constrained by any block, so the identity phase needs no scalars and the count |F| > c₊
-- of `GreedyFlushSharp` is unchanged.
-- Sources. Elimination and dimension bounds: Horn–Johnson, Matrix Analysis, §0.7; Axler, Linear Algebra Done Right,
-- 2.23 and 2.39 (statements; the proofs are those of Arithmetic.BasisCompletion).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule; Module)
open import Level using (0ℓ)
import Level
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
import Data.List.Properties as ListP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.FlushBasis {ℓ ℓa} (R : CommutativeRing 0ℓ ℓ) (d : ℕ)
  (A : LeftModule (CommutativeRing.ring R) 0ℓ ℓa)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#)
  (1≢0 : ¬ (K.1# K.≈ K.0#))
  (S : Set) (ι : S → K.Carrier) where

open CommutativeRing R using (_≈_; _+_; _*_; -_; 0#; 1#)
import Algebra.Properties.Ring as RingP
import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R) as KR
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.Any.Properties using (++⁺ʳ; ++⁺ˡ)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Matrix.Base (CommutativeRing.semiring R) using (I)
open import Algebra.PointwiseModule R (Fin d) using (pointwise)

-- V = K^d as a left module over K.
V : LeftModule (CommutativeRing.ring R) 0ℓ ℓ
V = Module.leftModule pointwise

open LeftModule V renaming (Carrierᴹ to Vec)
import Arithmetic.FlushState R V inv as FV
import Arithmetic.FlushState R A inv as FA
import Arithmetic.BasisCompletion R _≟_ inv 1≢0 as BC
import Arithmetic.RankSeparation R _≟_ inv as RS
import Arithmetic.GreedyIterate R V _≟_ inv 1≢0 S ι (LeftModule.Carrierᴹ A) as GI
import Arithmetic.GreedyFlushSpan R V A _≟_ inv 1≢0 S ι as GF
import Arithmetic.GreedyFlush R V A _≟_ inv 1≢0 S ι as GFl
import Arithmetic.GreedyFlushSharp R V A _≟_ inv 1≢0 S ι as GFS
import Arithmetic.ColumnFlush R _≟_ inv as CF
import Arithmetic.GreedyStepList R V _≟_ inv 1≢0 S ι as GS
private module Am = LeftModule A
open GI using (Blocks)
open GF using (LinMap)

-- Members of a list, up to ≈ᴹ (as in `GreedyIterate.Mem`).
Mem : List Vec → Vec → Set ℓ
Mem ls x = Any (λ y → x ≈ᴹ y) ls

-- Bridge: a linear combination lies in the span.
Comb⇒Span : ∀ {cs : List Vec} {v} → RS.Comb cs v → FV.Span (Mem cs) v
Comb⇒Span (RS.nil z) = FV.span≈ (λ x → CommutativeRing.sym R (z x)) FV.span0
Comb⇒Span {v = v} (RS.cons {c} {cs} a h) =
  FV.span≈ back (FV.span+ (FV.Span-mono there (Comb⇒Span h)) (FV.span* (- a) (FV.gen (here ≈ᴹ-refl))))
  where
    open CommutativeRing R using (-‿inverseʳ; +-assoc; +-identityʳ; +-cong; refl; sym; trans)
    open RingP (CommutativeRing.ring R) using (-‿distribˡ-*)
    back : ∀ x → (v x + a * c x) + (- a) * c x ≈ v x
    back x = let open KR in begin
      (v x + a * c x) + (- a) * c x ≈⟨ +-assoc _ _ _ ⟩
      v x + (a * c x + (- a) * c x) ≈⟨ +-cong refl (+-cong refl (sym (-‿distribˡ-* a (c x)))) ⟩
      v x + (a * c x + - (a * c x)) ≈⟨ +-cong refl (-‿inverseʳ _) ⟩
      v x + 0# ≈⟨ +-identityʳ _ ⟩
      v x ∎

-- Freshness against the span implies freshness against combinations.
fresh⇒¬Comb : ∀ {cs : List Vec} {c} → ¬ FV.Span (Mem cs) c → ¬ RS.Comb cs c
fresh⇒¬Comb nf h = nf (Comb⇒Span h)

-- Sequential freshness in terms of the module span.
data IndepV : List Vec → Set ℓ where
  [] : IndepV []
  _∷_ : ∀ {c cs} → ¬ FV.Span (Mem cs) c → IndepV cs → IndepV (c ∷ cs)

IndepV⇒Indep : ∀ {cs} → IndepV cs → BC.Indep cs
IndepV⇒Indep [] = BC.[]
IndepV⇒Indep (nf ∷ ind) = fresh⇒¬Comb nf BC.∷ IndepV⇒Indep ind

Fresh⇒Indep : ∀ B {cs} → GI.Fresh B cs → BC.Indep cs
Fresh⇒Indep B GI.[] = BC.[]
Fresh⇒Indep B (nf GI.∷ f) = fresh⇒¬Comb nf BC.∷ Fresh⇒Indep B f

-- Completion at the front: ds = es ++ cs is independent of length d.
complete-ext : ∀ m (cs : List Vec) → length cs ℕ.+ m ≡ d → BC.Indep cs →
  Σ (List Vec) λ ds → (Σ (List Vec) λ es → ds ≡ es ++ cs) × BC.Indep ds × length ds ≡ d
complete-ext zero cs eq ind = cs , ([] , ≡.refl) , ind , ≡.trans (≡.sym (ℕP.+-identityʳ (length cs))) eq
complete-ext (suc m) cs eq ind with BC.outside-coordinate cs
  (≡.subst (suc (length cs) ≤_) (≡.trans (≡.sym (ℕP.+-suc (length cs) m)) eq) (s≤s (ℕP.m≤m+n (length cs) m)))
... | x , nx with complete-ext m (I x ∷ cs) (≡.trans (≡.sym (ℕP.+-suc (length cs) m)) eq) (nx BC.∷ ind)
...   | ds , (es , e) , ind′ , len =
        ds , (es ++ I x ∷ [] , ≡.trans e (≡.sym (ListP.++-assoc es (I x ∷ []) cs))) , ind′ , len

-- A flush followed by the identity-block phase.
module _ (B : Blocks) (let open Blocks B)
  (scal : ∀ t → Σ (Fin (suc (length (GI.actives B t))) → S) (CF.Distinct ι GS.ray))
  (t : ℕ) (rt : ∀ i → r i ≤ t)
  (M : Fin n → Vec → Am.Carrierᴹ) (LM : ∀ i → LinMap (M i)) where

  private us = GI.Run.us (GI.run B scal t)

  -- Images of the members of a list under every map.
  Images : List Vec → Am.Carrierᴹ → Set (ℓ Level.⊔ ℓa)
  Images ds y = Σ (Fin n) λ j → Σ Vec λ x → Mem ds x × y Am.≈ᴹ M j x

  private
    -- The columns of every block belong to the run.
    mem-run : ∀ j {x} → Mem (GI.Blk.ls (proj₁ (GFl.columns B scal t rt j))) x → Mem us x
    mem-run j {x} m = ≡.subst (Mem′ x) (≡.sym (proj₂ (proj₂ (GFl.columns B scal t rt j)))) (++⁺ʳ _ m)
      where Mem′ : Vec → List Vec → Set ℓ
            Mem′ x ls = Mem ls x

    flushed⇒images : ∀ {es y} → GF.Flushed B (λ j → proj₁ (GFl.columns B scal t rt j)) M LM y → Images (es ++ us) y
    flushed⇒images {es} (j , x , m , e) = j , x , ++⁺ʳ es (mem-run j m) , e

  -- Result. If the real-phase columns are independent, the flush extends to d columns forming a basis of K^d, and
  -- every image of every block still lies in the span of the images of the columns.
  flush-basis : BC.Indep us →
    GF.Factorization B (λ j → proj₁ (GFl.columns B scal t rt j)) M LM →
    Σ (List Vec) λ ds → (Σ (List Vec) λ es → ds ≡ es ++ us) × BC.Indep ds × length ds ≡ d ×
      (∀ v → RS.Comb ds v) × (∀ i v → FA.Span (Images ds) (M i v))
  flush-basis ind fac with BC.independent-≤ ind
  ... | us≤d with complete-ext (d ℕ.∸ length us) us (ℕP.m+[n∸m]≡n us≤d) ind
  ...   | ds , (es , e) , ind′ , len =
    ds , (es , e) , ind′ , len , BC.independent-spans ind′ len ,
    λ i v → FA.Span-mono (λ {y} f → ≡.subst (λ l → Images l y) (≡.sym e) (flushed⇒images f))
                         (GFl.flush-spans B scal t rt M LM fac i v)

  -- Real-phase columns are independent: a block with the maximal number of rows used every column of the run.
  run-indep : ∀ i₀ → r i₀ ≡ t → BC.Indep us
  run-indep i₀ eq = Fresh⇒Indep B (≡.subst (GI.Fresh B) (≡.sym us≡ls) (GI.Blk.fresh b))
    where
      cs = GFl.columns B scal t rt i₀
      b = proj₁ cs
      p = proj₁ (proj₂ cs)
      e = proj₂ (proj₂ cs)
      p≡[] : p ≡ []
      p≡[] = GI.pre-empty B (GI.Run.us-len (GI.run B scal t)) (≡.trans (GI.Blk.len b) eq) e
      us≡ls : us ≡ GI.Blk.ls b
      us≡ls = ≡.trans e (≡.cong (_++ GI.Blk.ls b) p≡[])

  -- Flush with U invertible. Run the greedy for t = max rᵢ steps (some block i₀ has rᵢ₀ = t), then append coordinate
  -- vectors: no scalar beyond those of the real phase is needed.
  flush-invertible : ∀ i₀ → r i₀ ≡ t →
    GF.Factorization B (λ j → proj₁ (GFl.columns B scal t rt j)) M LM →
    Σ (List Vec) λ ds → (Σ (List Vec) λ es → ds ≡ es ++ us) × BC.Indep ds × length ds ≡ d ×
      (∀ v → RS.Comb ds v) × (∀ i v → FA.Span (Images ds) (M i v))
  flush-invertible i₀ eq = flush-basis (run-indep i₀ eq)

-- With c₊ + 1 distinct scalars (|F| > c₊, c₊ = number of nonzero blocks) and no identity block in the greedy:
-- the flush of t = rᵢ₀ = max rᵢ steps, completed by coordinate vectors, has an invertible U.
module _ (B : Blocks) (let open Blocks B)
  (σ : Σ (Fin (suc (GFS.c₊ B)) → S) (CF.Distinct ι GS.ray))
  (i₀ : Fin n) (max : ∀ i → r i ≤ r i₀)
  (M : Fin n → Vec → Am.Carrierᴹ) (LM : ∀ i → LinMap (M i)) where

  flush-invertible-sharp :
    GF.Factorization B (λ j → proj₁ (GFl.columns B (GFS.uniform-scal B σ) (r i₀) max j)) M LM →
    Σ (List Vec) λ ds → (Σ (List Vec) λ es → ds ≡ es ++ GI.Run.us (GI.run B (GFS.uniform-scal B σ) (r i₀))) ×
      BC.Indep ds × length ds ≡ d × (∀ v → RS.Comb ds v) × (∀ i v → FA.Span (Images B (GFS.uniform-scal B σ) (r i₀) max M LM ds) (M i v))
  flush-invertible-sharp fac = flush-invertible B (GFS.uniform-scal B σ) (r i₀) max M LM i₀ ≡.refl fac
