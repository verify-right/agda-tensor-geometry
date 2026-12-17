{-# OPTIONS --safe --without-K #-}
-- Adapted bases for distributive arrangements: spanning.
--
-- Let A₁, …, A_m be subspaces of Fⁿ (F finite) generating a distributive lattice (`DistGen`, decided by
-- `Presentation.SubspaceDistributivity`), enumerated by `Lattice.GeneratedEnumeration`. For each element J of the
-- generated lattice, `block J` = C_J is a complement block of J⁻ (`lower J`) in J (`Presentation.ComplementBlock`),
-- with dim J − dim J⁻ columns. `span`: every x ∈ X lies in the span of the blocks C_J of the join-irreducibles
-- J ≤ X. Proof by induction on dim X: if X is join-irreducible, x = l + C_X y with l ∈ X⁻ < X; otherwise X ≤ X⁻ is a
-- finite join of smaller elements, and x splits along it (`Presentation.Join.join-elim`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Presentation.Subspace
import Presentation.SubspaceDistributivity
module Presentation.AdaptedBasis {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (n m : ℕ)
  (A : Fin m → Presentation.Subspace.Sub isField inverse nontrivial n)
  (dg : Presentation.SubspaceDistributivity.Arrangement.DistGen isField inverse nontrivial n A) where

open import Presentation.Subspace isField inverse nontrivial n
  using (Sub; subspaces; dimension; strict; dim) renaming (_≤_ to _⊆_)
open import Presentation.SubspaceDistributivity isField inverse nontrivial n using (⊥; ⊤; ⊥-min; ⊤-max; _≤D_)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (zero; suc) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row)
open import Presentation.Join isField inverse nontrivial using (join-elim)
open CommutativeRing Field using (0#) renaming (_+_ to _⊞_)
import Presentation.ComplementBlock isField inverse nontrivial as CB
import Presentation.RowComplement isField inverse nontrivial as RC
open import Relation.Binary.Lattice.Bundles using (Lattice)
import Lattice.GeneratedEnumeration
import Lattice.Generated

open Lattice subspaces using (_≈_; reflexive) renaming (trans to ≤-trans)

module GE = Lattice.GeneratedEnumeration subspaces ⊥ ⊤ ⊥-min ⊤-max _≤D_ m A

N : ℕ
N = GE.N dg

elem : Fin N → Sub
elem = GE.elem dg

private
  bot = GE.bot dg
  bot-min : ∀ k → elem bot ⊆ elem k
  bot-min k = ≤-trans (reflexive (GE.index-ok dg Lattice.Generated.gen-⊥)) (⊥-min (elem k))

open import Lattice.JoinIrreducible (GE.sub dg) bot bot-min (λ i j → elem i ≤D elem j) N (λ k → k) (λ k → k , Lattice.Eq.refl subspaces)
  using (lower; JI; JI?; join; join-least; join-upper; _<L_; _<?_; join-ind; lower-ind)

-- Applying an inclusion of subspaces to a vector (generic, so instances need not compute the subspaces).
⊆-apply : ∀ (Y Z : Sub) → Y ⊆ Z → ∀ v → Kernel (proj₂ Y) v → Kernel (proj₂ Z) v
⊆-apply (_ , _) (_ , _) h = h

-- Splitting a vector of a join of subspaces (stated for arbitrary subspaces, so instances need not compute them).
∨-split : ∀ (Y Z : Sub) v → Kernel (proj₂ (Lattice._∨_ subspaces Y Z)) v →
  Σ[ u ∈ Row n ] Σ[ w ∈ Row n ] (Kernel (proj₂ Y) u × Kernel (proj₂ Z) w × (∀ i → v i ≡ u i ⊞ w i))
∨-split (_ , RY) (_ , RZ) v kv = join-elim RY RZ v kv

-- Constraint matrices of lattice elements, and the lower part below each element.
Rof : (k : Fin N) → Matrix (proj₁ (elem k)) n
Rof k = proj₂ (elem k)

lower≤ : ∀ k → elem (lower k) ⊆ elem k
lower≤ k = join-least N (λ j → j) (λ j → j <? k) k (λ j j<k → proj₁ j<k)

-- Complement blocks.
r : Fin N → ℕ
r k = CB.r (Rof (lower k)) (Rof k) (lower≤ k)

block : (k : Fin N) → Matrix n (r k)
block k = CB.C (Rof (lower k)) (Rof k) (lower≤ k)

-- Join-irreducibles below X.
Below : Fin N → Fin N → Set
Below X k = JI k × (elem k ⊆ elem X)

Below? : ∀ X k → Dec (Below X k)
Below? X k = JI? k ×? (elem k ≤D elem X)
  where open import Relation.Nullary.Decidable.Core using (_×?_)

open import Presentation.BlockSpan isField inverse nontrivial {n} {N} r using (InSpan; span-0; span-+; span-mono; span-block)

SpanOf : Fin N → Row n → Set
SpanOf X = InSpan block (Below? X)

private
  span-≡ : ∀ {X} {x x′ : Row n} → (∀ j → x j ≡ x′ j) → SpanOf X x′ → SpanOf X x
  span-≡ e (y , s) = y , λ j → trans (e j) (s j)

  -- Strict inclusion decreases dimension (direct, without instantiating `Lattice.JoinIrreducible.Span`).
  val-< : ∀ {x y} → x <L y → dim (elem x) <ₙ dim (elem y)
  val-< {x} {y} (x≤y , y≰x) = ℕP.≤∧≢⇒< (Valuation.val-mono dimension x≤y) (λ e → y≰x (proj₂ (strict x≤y e)))
    where open import Lattice.Valued subspaces using (Valuation)

  dec-elim : ∀ {P : Set} → Dec P → ¬ ¬ P → P
  dec-elim (yes p) _ = p
  dec-elim (no np) nn = ⊥-elim (nn np)

  decide : ∀ x → ¬ JI x → elem x ⊆ elem (lower x)
  decide x n = dec-elim (elem x ≤D elem (lower x)) n

  below-mono : ∀ {X Y} → elem X ⊆ elem Y → ∀ k → Below X k → Below Y k
  below-mono XY k (jk , kX) = jk , ≤-trans kX XY

  -- Vectors of the bottom element vanish.
  bot-zero : ∀ v → Kernel (Rof bot) v → ∀ j → v j ≡ 0#
  bot-zero v kv j = trans (sym (dot-row j v)) (⊆-apply (elem bot) ⊥ (proj₁ (GE.index-ok dg Lattice.Generated.gen-⊥)) v kv j)

span′ : ∀ fuel X → dim (elem X) ≤ₙ fuel → ∀ x → Kernel (Rof X) x → SpanOf X x
smaller : ∀ fuel X → dim (elem X) ≤ₙ fuel → ∀ k → dim (elem k) <ₙ dim (elem X) → ∀ v → Kernel (Rof k) v → SpanOf k v

smaller zero X b k lt v kv = ⊥-elim (ℕP.n≮0 (ℕP.<-≤-trans lt b))
smaller (suc f) X b k lt v kv = span′ f k (ℕP.≤-pred (ℕP.<-≤-trans lt b)) v kv

span′ fuel X b x kx = byJI (JI? X)
  where
  byJI : Dec (JI X) → SpanOf X x
  byJI (yes jX) = span-≡ eq (span-+ block (Below? X) (span-mono block (Below? (lower X)) (Below? X) (below-mono (lower≤ X)) l-span)
                                                     (span-block block (Below? X) X (jX , Lattice.refl subspaces) y))
    where
    dec = CB.decompose (Rof (lower X)) (Rof X) (lower≤ X) x kx
    l = proj₁ dec
    y = proj₁ (proj₂ dec)
    kl = proj₁ (proj₂ (proj₂ dec))
    eq = proj₂ (proj₂ (proj₂ dec))
    l-span : SpanOf (lower X) l
    l-span = smaller fuel X b (lower X) (val-< (lower≤ X , jX)) l kl
  byJI (no njX) = lower-ind Good good-⊥ good-∨ X parts x (⊆-apply (elem X) (elem (lower X)) (decide X njX) x kx)
    where
    Good : Fin N → Set
    Good z = ∀ v → Kernel (Rof z) v → SpanOf X v
    good-⊥ : Good bot
    good-⊥ v kv = span-≡ (bot-zero v kv) (span-0 block (Below? X))
    good-∨ : ∀ a b′ → Good a → Good b′ → Good (GE.jn dg a b′)
    good-∨ a b′ ga gb v kv = let (u , w , ku , kw , e) = ∨-split (elem a) (elem b′) v (⊆-apply (elem (GE.jn dg a b′)) (Lattice._∨_ subspaces (elem a) (elem b′)) (proj₁ (GE.jn-ok dg a b′)) v kv) in
      span-≡ e (span-+ block (Below? X) (ga u ku) (gb w kw))
    parts : ∀ k → k <L X → Good k
    parts k k<X v kv = span-mono block (Below? k) (Below? X) (below-mono (proj₁ k<X)) (smaller fuel X b k (val-< k<X) v kv)

span : ∀ X x → Kernel (Rof X) x → SpanOf X x
span X = span′ (dim (elem X)) X ℕP.≤-refl

------------------------------------------------------------------------
-- Independence: the blocks below X form a basis of X.

open import Presentation.BlockSpan isField inverse nontrivial {n} {N} r using (blocks; span⇒colspace; blocks-in)
open import Lattice.IndicatorSum using (sumI; sumI-cong)
import Presentation.Image isField inverse nontrivial as Img
open import LinearAlgebra.RowBasis isField inverse nontrivial using (kernel-trivial)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-identity)
open import LinearAlgebra.Elimination isField _≟_ inverse using (module Solve; dot-cong)
open import Presentation.Join isField inverse nontrivial using (dot-add-vec)

-- The basis matrix of X: blocks of the join-irreducibles below X.
B : (X : Fin N) → Matrix n (sumI (Below? X) r)
B X = blocks block (Below? X)

private
  ⊆-intro : ∀ (Y Z : Sub) → (∀ v → Kernel (proj₂ Y) v → Kernel (proj₂ Z) v) → Y ⊆ Z
  ⊆-intro (_ , _) (_ , _) h = h

  dim-def : ∀ Y → dim Y ≡ Solve.nullity (proj₂ Y)
  dim-def (_ , _) = refl

  dim-≈ : ∀ Y Z → Y ⊆ Z → Z ⊆ Y → dim Y ≡ dim Z
  dim-≈ Y Z a b = ℕP.≤-antisym (Valuation.val-mono dimension a) (Valuation.val-mono dimension b)
    where open import Lattice.Valued subspaces using (Valuation)

  open CommutativeRing Field using (+-identityʳ)

-- Columns of B X lie in X.
B-in : ∀ X z → Kernel (Rof X) (RC.apply (B X) z)
B-in X = blocks-in block (Below? X) (Kernel (Rof X))
  (λ e k i → trans (dot-cong (Rof X i) e) (k i))
  (λ i → Img.dot-zeroVec (Rof X i))
  (λ kx ky i → trans (dot-add-vec (Rof X i) _ _) (trans (cong₂ _⊞_ (kx i) (ky i)) (+-identityʳ 0#)))
  (λ k bk y → ⊆-apply (elem k) (elem X) (proj₂ bk) _ (CB.C-in-J (Rof (lower k)) (Rof k) (lower≤ k) y))
  where open import Relation.Binary.PropositionalEquality using (cong₂)

-- The column space of B X is X, so rank (B X) = dim X.
private
  Ann : Fin N → Sub
  Ann X = _ , Img.annihilator (B X)

  X⊆Ann : ∀ X → elem X ⊆ Ann X
  X⊆Ann X = ⊆-intro (elem X) (Ann X) (λ v kv → let (z , e) = span⇒colspace block (Below? X) (span X v kv) in
    Img.colspace⇒annihilated (B X) v (z , λ i → sym (e i)))

  Ann⊆X : ∀ X → Ann X ⊆ elem X
  Ann⊆X X = ⊆-intro (Ann X) (elem X) (λ v kv → let (y , e) = Img.annihilated⇒colspace (B X) v kv in
    λ i → trans (dot-cong (Rof X i) (λ j → sym (e j))) (B-in X y i))

rank-B : ∀ X → Solve.rank (B X) ≡ dim (elem X)
rank-B X = trans (sym (Img.nullity-annihilator (B X))) (trans (sym (dim-def (Ann X))) (dim-≈ (Ann X) (elem X) (Ann⊆X X) (X⊆Ann X)))

-- The number of columns is dim X (valuation identity, dim ⊥ = 0).
private
  open GE.Birkhoff dg dimension strict using (valuation-identity; inc) renaming (Below? to BelowB?)
  open import Lattice.IndicatorSum using (sumI-ext)

  dim-bot : dim (elem bot) ≡ 0
  dim-bot = trans (dim-≈ (elem bot) ⊥ (proj₁ (GE.index-ok dg Lattice.Generated.gen-⊥)) (proj₂ (GE.index-ok dg Lattice.Generated.gen-⊥)))
    (ℕP.+-cancelˡ-≡ n _ _ (trans (cong (_ℕ+ Solve.nullity (Id n)) (sym (rank-identity n))) (trans (Solve.rank-nullity (Id n)) (sym (ℕP.+-identityʳ n)))))
    where open import Data.Nat.Base using () renaming (_+_ to _ℕ+_)

  r≡inc : ∀ k → r k ≡ inc k
  r≡inc k = trans (CB.r-count (Rof (lower k)) (Rof k) (lower≤ k)) (sym (cong₂ _∸_ (dim-def (elem k)) (dim-def (elem (lower k)))))
    where open import Relation.Binary.PropositionalEquality using (cong₂)
          open import Data.Nat.Base using (_∸_)

count : ∀ X → sumI (Below? X) r ≡ dim (elem X)
count X = trans (sumI-ext (Below? X) r inc r≡inc)
  (trans (sumI-cong (Below? X) (BelowB? X) inc (λ k b → b) (λ k b → b))
    (sym (trans (valuation-identity X) (cong (_ℕ+ sumI (BelowB? X) inc) dim-bot))))
  where open import Data.Nat.Base using () renaming (_+_ to _ℕ+_)

-- Independence: B X has trivial kernel.
nullity-B : ∀ X → Solve.nullity (B X) ≡ 0
nullity-B X = ℕP.+-cancelˡ-≡ (Solve.rank (B X)) _ _
  (trans (Solve.rank-nullity (B X)) (trans (count X) (trans (sym (rank-B X)) (sym (ℕP.+-identityʳ _)))))

independent : ∀ X z → Kernel (B X) z → ∀ j → z j ≡ 0#
independent X = kernel-trivial (B X) (nullity-B X)

------------------------------------------------------------------------
-- Adapted coordinates: block coefficients over X are unique, and a vector of Y has its X-coefficients supported on
-- the join-irreducibles below Y.

open import Presentation.BlockSpan isField inverse nontrivial {n} {N} r using (image; colspace′; colspace′-zero; vsum′; vsum-diff; span-mono-supp; Coeffs)

block-independent : ∀ X (y : Coeffs) → (∀ j → vsum′ N (Below? X) (image block y) j ≡ 0#) → ∀ k → Below X k → ∀ i → y k i ≡ 0#
block-independent X y z = colspace′-zero block N (λ k → r k , block k) (Below? X) y
  (independent X _ (λ i → trans (sym (proj₂ (colspace′ block N (λ k → r k , block k) (Below? X) y) i)) (z i)))

private
  open CommutativeRing Field using (-_; -‿inverseʳ; +-comm; +-assoc; -‿cong)
  open import Algebra.Properties.AbelianGroup (CommutativeRing.+-abelianGroup Field) using (⁻¹-injective; inverseʳ-unique)

-- If y and y′ represent the same vector over X, they agree on the blocks below X.
block-unique : ∀ X (y y′ : Coeffs) → (∀ j → vsum′ N (Below? X) (image block y) j ≡ vsum′ N (Below? X) (image block y′) j) →
  ∀ k → Below X k → ∀ i → y k i ≡ y′ k i
block-unique X y y′ e k bk i = sym (inverseʳ-unique′ (block-independent X (λ k i → y k i ⊞ - y′ k i)
  (λ j → trans (vsum-diff block (Below? X) y y′ j) (trans (cong (_⊞ _) (e j)) (-‿inverseʳ _))) k bk i))
  where
  inverseʳ-unique′ : ∀ {a b} → a ⊞ - b ≡ 0# → b ≡ a
  inverseʳ-unique′ {a} {b} h = ⁻¹-injective (inverseʳ-unique a (- b) h)

-- Adapted coordinates (tag converse): for Y ⊆ X, a vector of Y written over the blocks of X has zero coefficients on
-- every block J ≰ Y. So in the basis B X each lattice element below X is a coordinate subspace.
adapted : ∀ X Y → elem Y ⊆ elem X → ∀ x → Kernel (Rof Y) x → ∀ (y : Coeffs) →
  (∀ j → x j ≡ vsum′ N (Below? X) (image block y) j) → ∀ k → Below X k → ¬ (elem k ⊆ elem Y) → ∀ i → y k i ≡ 0#
adapted X Y YX x kx y ey k bk k≰Y i =
  let (y′ , ey′ , off) = span-mono-supp block (Below? Y) (Below? X) (below-mono YX) (span Y x kx) in
  trans (block-unique X y y′ (λ j → trans (sym (ey j)) (ey′ j)) k bk i) (off k (λ (_ , kY) → k≰Y kY) i)

-- Columns of the block of k lie in k.
block-in-elem : ∀ k y → Kernel (Rof k) (RC.apply (block k) y)
block-in-elem k = CB.C-in-J (Rof (lower k)) (Rof k) (lower≤ k)
