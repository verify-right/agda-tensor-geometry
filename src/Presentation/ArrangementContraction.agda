{-# OPTIONS --safe --without-K #-}
-- Explicit contraction of a distributive arrangement complex through adapted coordinates.
--
-- Coordinates are the block coefficients of the adapted basis of the top element (`Presentation.AdaptedBasis`),
-- indexed by I = Σ (J join-irreducible) Fin (dim J − dim J⁻). φ sends coordinates to Fⁿ (Σ_J C_J y_J), ψ takes the
-- block slices of G x for a left inverse G of B ⊤; φ ψ = 1 (`φψ`). In these coordinates Aᵢ is the coordinate
-- subspace of the blocks J ≤ Aᵢ (`ψ-in`, `φ-in`, via `AdaptedBasis.adapted`), so `Algebra.CoordinateContraction`
-- applies after transport: `homotopy`: if every block lies below some Aᵢ (`BC.Nonempty` for every coordinate, a finite
-- decidable condition; it holds when the Aᵢ cover), H = φ h ψ satisfies ∂H + H∂ = 1 on arrangement chains. Hence every
-- arrangement cycle f equals ∂(H f), and H f is an arrangement chain (`H-in`): the covered complex is acyclic with an
-- explicit contracting homotopy. Without the covering hypothesis, `homotopy′`: ∂H′ + H′∂ + P = 1, with P keeping the
-- components of f(∅) along blocks below no Aᵢ (V / ΣAᵢ in adapted coordinates).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Presentation.Subspace
import Presentation.SubspaceDistributivity
module Presentation.ArrangementContraction {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (n m : ℕ)
  (A : Fin m → Presentation.Subspace.Sub isField inverse nontrivial n)
  (dg : Presentation.SubspaceDistributivity.Arrangement.DistGen isField inverse nontrivial n A) where

open import Presentation.AdaptedBasis isField inverse nontrivial n m A dg
open import Presentation.Subspace isField inverse nontrivial n using (Sub; dim) renaming (_≤_ to _⊆_)
open import Presentation.SubspaceDistributivity isField inverse nontrivial n using (⊥; ⊤; _≤D_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-sym)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (left-inverse)
open import Presentation.Image isField inverse nontrivial using (dot-zeroVec)
import Presentation.RowComplement isField inverse nontrivial as RC
import Presentation.ComplementBlock isField inverse nontrivial as CB
import Lattice.Generated
open CommutativeRing Field using (0#) renaming (_+_ to _⊞_)
open import Presentation.BlockSpan isField inverse nontrivial {n} {N} r
  using (Coeffs; image; vsum′; slice′; slice-sum; vsum-mono′; span⇒colspace; slice-outside)

top : Fin N
top = GE.index dg Lattice.Generated.gen-⊤

private
  Cs : (k : Fin N) → Σ ℕ (λ s → Matrix n s)
  Cs k = r k , block k

-- Coordinates.
I : Set
I = Σ[ k ∈ Fin N ] (Below top k × Fin (r k))

private
  dec-coeff : ∀ {k} → Dec (Below top k) → ((Below top k) → Row (r k)) → Row (r k)
  dec-coeff (yes b) f = f b
  dec-coeff (no _) f = λ _ → 0#

coeffs : (I → Fin q) → Coeffs
coeffs w k = dec-coeff (Below? top k) (λ b i → w (k , b , i))

φ : (I → Fin q) → Row n
φ w = vsum′ N (Below? top) (image block (coeffs w))

d : ℕ
d = sumI (Below? top) r
  where open import Lattice.IndicatorSum using (sumI)

-- A left inverse of the basis matrix of the top element.
G : Matrix d n
G = proj₁ (left-inverse (B top) (nullity-B top))

private
  GB : ∀ i j → (G ∙ B top) i j ≡ Id d i j
  GB = proj₂ (left-inverse (B top) (nullity-B top))

  GB-apply : ∀ z c → RC.apply G (RC.apply (B top) z) c ≡ z c
  GB-apply z c = trans (dot-dot (G c) (B top) z) (trans (dot-congˡ z (GB c)) (dot-row c z))
    where
    dot-congˡ : ∀ {k} {u v : Row k} (x : Row k) → (∀ j → u j ≡ v j) → dot u x ≡ dot v x
    dot-congˡ {u = u} {v} x e = trans (dot-sym u x) (trans (dot-cong x e) (dot-sym x v))

ψ : Row n → (I → Fin q)
ψ x (k , _ , i) = slice′ block N Cs (Below? top) (RC.apply G x) k i

-- Every vector lies in the top element.
private
  in-top : ∀ x → Kernel (Rof top) x
  in-top x = ⊆-apply ⊤ (elem top) (proj₂ (GE.index-ok dg Lattice.Generated.gen-⊤)) x (λ ())

  coeffs-ψ : ∀ x k → Below top k → ∀ i → image block (coeffs (ψ x)) k i ≡ image block (λ k′ → slice′ block N Cs (Below? top) (RC.apply G x) k′) k i
  coeffs-ψ x k b i = helper (Below? top k)
    where
    helper : (dd : Dec (Below top k)) → dot (block k i) (dec-coeff dd (λ b′ i′ → ψ x (k , b′ , i′))) ≡ dot (block k i) (slice′ block N Cs (Below? top) (RC.apply G x) k)
    helper (yes _) = refl
    helper (no nb) = ⊥-elim (nb b)

  coeffs-off : ∀ (w : I → Fin q) k → ¬ Below top k → ∀ i → image block (coeffs w) k i ≡ 0#
  coeffs-off w k nb i = helper (Below? top k)
    where
    helper : (dd : Dec (Below top k)) → dot (block k i) (dec-coeff dd (λ b′ i′ → w (k , b′ , i′))) ≡ 0#
    helper (yes b) = ⊥-elim (nb b)
    helper (no _) = dot-zeroVec (block k i)

  slice-off : ∀ z k → ¬ Below top k → ∀ i → image block (λ k′ → slice′ block N Cs (Below? top) z k′) k i ≡ 0#
  slice-off z k nb i = trans (dot-cong (block k i) (slice-zero k nb)) (dot-zeroVec (block k i))
    where
    slice-zero : ∀ k → ¬ Below top k → ∀ i′ → slice′ block N Cs (Below? top) z k i′ ≡ 0#
    slice-zero k nb′ = slice-outside block N Cs (Below? top) z k nb′

-- φ ψ = 1.
φψ : ∀ x j → φ (ψ x) j ≡ x j
φψ x j =
  let (z₀ , e₀) = span⇒colspace block (Below? top) (span top x (in-top x)) in
  trans (vsum-mono′ block N (Below? top) (Below? top) _ _ (λ _ b → b) (λ k b i → sym (coeffs-ψ x k b i)) (λ k nb i → slice-off _ k nb i) j)
  (trans (sym (slice-sum block N Cs (Below? top) (RC.apply G x) j))
  (trans (dot-cong (B top j) (λ c → trans (dot-cong (G c) e₀) (GB-apply z₀ c))) (sym (e₀ j))))

------------------------------------------------------------------------
-- Masks: coordinate (J, i′) belongs to Aᵢ exactly when J ≤ Aᵢ.

open import Data.Vec.Base using (Vec; tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Nullary using (does)

gi : Fin m → Fin N
gi i = GE.index dg (Lattice.Generated.gen i)

S : I → Vec Bool m
S (k , _ , _) = tabulate (λ i → does (elem k ≤D elem (gi i)))

private
  not-below : ∀ {k} i → (dd : Dec (elem k ⊆ elem (gi i))) → does dd ≡ false → ¬ (elem k ⊆ elem (gi i))
  not-below i (yes p) () 
  not-below i (no np) _ = np

  mask-false : ∀ idx i → lookup (S idx) i ≡ false → ¬ (elem (proj₁ idx) ⊆ elem (gi i))
  mask-false (k , _ , _) i e = not-below i (elem k ≤D elem (gi i)) (trans (sym (lookup∘tabulate _ i)) e)

  -- ψ x at (k, b, i′) is the k-th coefficient of ψ x.
  ψ-coeff : ∀ x k (b : Below top k) i′ → ψ x (k , b , i′) ≡ coeffs (ψ x) k i′
  ψ-coeff x k b i′ = helper (Below? top k)
    where
    helper : (dd : Dec (Below top k)) → ψ x (k , b , i′) ≡ dec-coeff dd (λ b′ i″ → ψ x (k , b′ , i″)) i′
    helper (yes _) = refl
    helper (no nb) = ⊥-elim (nb b)

  gi⊆top : ∀ i → elem (gi i) ⊆ elem top
  gi⊆top i = ⊆-intro′ (elem (gi i)) (elem top) (λ v _ → in-top′ v)
    where
    ⊆-intro′ : ∀ (Y Z : Sub) → (∀ v → Kernel (proj₂ Y) v → Kernel (proj₂ Z) v) → Y ⊆ Z
    ⊆-intro′ (_ , _) (_ , _) h = h
    in-top′ : ∀ v → Kernel (Rof top) v
    in-top′ v = ⊆-apply ⊤ (elem top) (proj₂ (GE.index-ok dg Lattice.Generated.gen-⊤)) v (λ ())

-- ψ maps Aᵢ into the coordinate subspace of blocks below Aᵢ.
ψ-in : ∀ i x → Kernel (Rof (gi i)) x → ∀ idx → lookup (S idx) i ≡ false → ψ x idx ≡ 0#
ψ-in i x kx (k , b , i′) e = trans (ψ-coeff x k b i′)
  (adapted top (gi i) (gi⊆top i) x kx (coeffs (ψ x)) (λ j → sym (φψ x j)) k b (mask-false (k , b , i′) i e) i′)

-- φ maps the coordinate subspace of blocks below Aᵢ into Aᵢ.
private
  open import Presentation.BlockSpan isField inverse nontrivial {n} {N} r using (vsum-in)
  open import Presentation.Join isField inverse nontrivial using (dot-add-vec)
  open CommutativeRing Field using (+-identityʳ)
  open import Relation.Binary.PropositionalEquality using (cong₂)

  coeff-zero : ∀ (w : I → Fin q) k → (∀ b i′ → w (k , b , i′) ≡ 0#) → ∀ i′ → coeffs w k i′ ≡ 0#
  coeff-zero w k z i′ = helper (Below? top k)
    where
    helper : (dd : Dec (Below top k)) → dec-coeff dd (λ b′ i″ → w (k , b′ , i″)) i′ ≡ 0#
    helper (yes b) = z b i′
    helper (no _) = refl

  block-in : ∀ i (w : I → Fin q) → (∀ idx → lookup (S idx) i ≡ false → w idx ≡ 0#) → ∀ k →
    (dd : Dec (elem k ⊆ elem (gi i))) → Kernel (Rof (gi i)) (image block (coeffs w) k)
  block-in i w mask k (yes k⊆) = ⊆-apply (elem k) (elem (gi i)) k⊆ _ (block-in-elem k (coeffs w k))
  block-in i w mask k (no k⊈) j′ = trans (dot-cong (Rof (gi i) j′) (λ l → trans (dot-cong (block k l) (coeff-zero w k zero′)) (dot-zeroVec (block k l))))
                                          (dot-zeroVec (Rof (gi i) j′))
    where
    zero′ : ∀ b i′ → w (k , b , i′) ≡ 0#
    zero′ b i′ = mask (k , b , i′) (trans (lookup∘tabulate _ i) (does-no (elem k ≤D elem (gi i)) k⊈))
      where
      does-no : ∀ {P : Set} (dd : Dec P) → ¬ P → does dd ≡ false
      does-no (yes p) np = ⊥-elim (np p)
      does-no (no _) _ = refl

φ-in : ∀ i (w : I → Fin q) → (∀ idx → lookup (S idx) i ≡ false → w idx ≡ 0#) → Kernel (Rof (gi i)) (φ w)
φ-in i w mask = vsum-in block N (Below? top) (image block (coeffs w)) (Kernel (Rof (gi i)))
  (λ e k j′ → trans (dot-cong (Rof (gi i) j′) e) (k j′))
  (λ j′ → dot-zeroVec (Rof (gi i) j′))
  (λ kx ky j′ → trans (dot-add-vec (Rof (gi i) j′) _ _) (trans (cong₂ _⊞_ (kx j′) (ky j′)) (+-identityʳ 0#)))
  (λ k _ → block-in i w mask k (elem k ≤D elem (gi i)))

------------------------------------------------------------------------
-- φ and ψ are additive.

open import Algebra.Bundles using (AbelianGroup)
import Algebra.Construct.Pointwise as PW
import Algebra.ArrangementTransport as AT
import Algebra.CoordinateContraction as CC

Fadd : AbelianGroup _ _
Fadd = CommutativeRing.+-abelianGroup Field

Vn : AbelianGroup _ _
Vn = PW.abelianGroup (Fin n) Fadd

KI : AbelianGroup _ _
KI = CC.Kd Fadd I

private
  open CommutativeRing Field using (-_; -‿cong; +-identityˡ)
  open import Presentation.BlockSpan isField inverse nontrivial {n} {N} r
    using (vsum-cong′; vsum-+′; vsum-neg′; vsum-0′; slice-+; slice-cong; slice-neg; slice-0)
  open import Algebra.Properties.Ring (CommutativeRing.ring Field) using (-‿distribʳ-*; -0#≈0#)
  open import Algebra.Properties.AbelianGroup Fadd using () renaming (⁻¹-∙-comm to neg-+)
  open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋)
  import Data.Nat.Base as ℕ
  import Data.Fin.Base as FinB

  sum-neg : ∀ {k} (f : Fin k → Fin q) → sum (λ j → - f j) ≡ - sum f
  sum-neg {ℕ.zero} f = sym -0#≈0#
  sum-neg {ℕ.suc k} f = trans (cong (- f FinB.zero ⊞_) (sum-neg (λ j → f (FinB.suc j)))) (neg-+ _ _)

  dot-neg : ∀ {k} (u x : Row k) → dot u (λ j → - x j) ≡ - dot u x
  dot-neg {k} u x = trans (sum-cong-≋ {k} (λ j → sym (-‿distribʳ-* (u j) (x j)))) (sum-neg {k} (λ j → CommutativeRing._*_ Field (u j) (x j)))

  -- Coefficients commute with the group operations.
  coeffs-op : ∀ (w w′ : I → Fin q) (op : Fin q → Fin q → Fin q) (z : op 0# 0# ≡ 0#) k i′ →
    coeffs (λ idx → op (w idx) (w′ idx)) k i′ ≡ op (coeffs w k i′) (coeffs w′ k i′)
  coeffs-op w w′ op z k i′ = helper (Below? top k)
    where
    helper : (dd : Dec (Below top k)) → dec-coeff dd (λ b i″ → op (w (k , b , i″)) (w′ (k , b , i″))) i′
                                        ≡ op (dec-coeff dd (λ b i″ → w (k , b , i″)) i′) (dec-coeff dd (λ b i″ → w′ (k , b , i″)) i′)
    helper (yes _) = refl
    helper (no _) = sym z

  coeffs-un : ∀ (w : I → Fin q) (op : Fin q → Fin q) (z : op 0# ≡ 0#) k i′ → coeffs (λ idx → op (w idx)) k i′ ≡ op (coeffs w k i′)
  coeffs-un w op z k i′ = helper (Below? top k)
    where
    helper : (dd : Dec (Below top k)) → dec-coeff dd (λ b i″ → op (w (k , b , i″))) i′ ≡ op (dec-coeff dd (λ b i″ → w (k , b , i″)) i′)
    helper (yes _) = refl
    helper (no _) = sym z

  coeffs-cong : ∀ {w w′ : I → Fin q} → (∀ idx → w idx ≡ w′ idx) → ∀ k i′ → coeffs w k i′ ≡ coeffs w′ k i′
  coeffs-cong {w} {w′} e k i′ = helper (Below? top k)
    where
    helper : (dd : Dec (Below top k)) → dec-coeff dd (λ b i″ → w (k , b , i″)) i′ ≡ dec-coeff dd (λ b i″ → w′ (k , b , i″)) i′
    helper (yes b) = e _
    helper (no _) = refl

φ-hom : AT.Hom Vn KI
φ-hom = record
  { φ = φ
  ; φ-cong = λ e j → vsum-cong′ block N (Below? top) _ _ (λ k i → dot-cong (block k i) (coeffs-cong e k)) j
  ; φ-ε = λ j → trans (vsum-cong′ block N (Below? top) _ _ (λ k i → trans (dot-cong (block k i) (coeffs-un (λ _ → 0#) (λ _ → 0#) refl k)) (dot-zeroVec (block k i))) j)
                     (vsum-0′ block N (Below? top) (λ _ _ → 0#) (λ _ _ → refl) j)
  ; φ-∙ = λ w w′ j → trans (vsum-cong′ block N (Below? top) _ _
              (λ k i → trans (dot-cong (block k i) (coeffs-op w w′ _⊞_ (+-identityʳ 0#) k)) (dot-add-vec (block k i) _ _)) j)
            (vsum-+′ block N (Below? top) _ _ j)
  ; φ-⁻¹ = λ w j → trans (vsum-cong′ block N (Below? top) _ _
              (λ k i → trans (dot-cong (block k i) (coeffs-un w -_ -0#≈0# k)) (dot-neg (block k i) _)) j)
            (vsum-neg′ block N (Below? top) _ j) }

ψ-hom : AT.Hom KI Vn
ψ-hom = record
  { φ = ψ
  ; φ-cong = λ e (k , _ , i′) → slice-cong block N Cs (Below? top) (λ c → dot-cong (G c) e) k i′
  ; φ-ε = λ (k , _ , i′) → slice-0 block N Cs (Below? top) (λ c → dot-zeroVec (G c)) k i′
  ; φ-∙ = λ x y (k , _ , i′) → trans (slice-cong block N Cs (Below? top) (λ c → dot-add-vec (G c) x y) k i′)
                                     (slice-+ block N Cs (Below? top) (RC.apply G x) (RC.apply G y) k i′)
  ; φ-⁻¹ = λ x (k , _ , i′) → trans (slice-cong block N Cs (Below? top) (λ c → dot-neg (G c) x) k i′)
                                   (slice-neg block N Cs (Below? top) (RC.apply G x) k i′) }

------------------------------------------------------------------------
-- The transported contraction.

import Algebra.DeletionComplex as DC
import Algebra.ConeTransfer as CT
import Algebra.BooleanContraction as BC
open import Level using (0ℓ)

-- The arrangement subgroups Aᵢ of Fⁿ.
Asub : Fin m → DC.Subgroup Vn 0ℓ
Asub i = record
  { member = Kernel (Rof (gi i))
  ; ε-closed = λ j′ → dot-zeroVec (Rof (gi i) j′)
  ; ∙-closed = λ kx ky j′ → trans (dot-add-vec (Rof (gi i) j′) _ _) (trans (cong₂ _⊞_ (kx j′) (ky j′)) (+-identityʳ 0#))
  ; ⁻¹-closed = λ kx j′ → trans (dot-neg (Rof (gi i) j′) _) (trans (-‿cong (kx j′)) -0#≈0#)
  ; resp = λ e kx j′ → trans (dot-cong (Rof (gi i) j′) (λ l → sym (e l))) (kx j′) }

wholeV : DC.Subgroup Vn 0ℓ
wholeV = record { member = λ _ → Data.Unit.⊤ ; ε-closed = _ ; ∙-closed = λ _ _ → _ ; ⁻¹-closed = λ _ → _ ; resp = λ _ _ → _ }
  where import Data.Unit

-- Contracting homotopy H = φ ∘ h ∘ ψ on arrangement chains.
H : DC.Chain Vn m → DC.Chain Vn m
H f U = φ (CC.h Fadd I S (λ V → ψ (f V)) U)

-- If every block lies below some Aᵢ (every coordinate is covered), ∂H + H∂ = 1 on arrangement chains.
homotopy : (∀ idx → BC.Nonempty Fadd (S idx)) → ∀ f → CT.Chain-in Vn wholeV Asub f →
  DC._≋_ Vn (λ V → AbelianGroup._∙_ Vn (DC.∂ Vn (H f) V) (H (DC.∂ Vn f) V)) f
homotopy cover f f-in V j =
  trans (cong₂ _⊞_ (AT.∂-hom Vn KI φ-hom (CC.h Fadd I S ψf) V j)
                   (AT.Hom.φ-cong φ-hom (λ idx → BC.hS-cong Fadd (S idx) (λ W → sym (AT.∂-hom KI Vn ψ-hom f W idx)) V) j))
  (trans (sym (AT.Hom.φ-∙ φ-hom (DC.∂ KI (CC.h Fadd I S ψf) V) (CC.h Fadd I S (DC.∂ KI ψf) V) j))
  (trans (AT.Hom.φ-cong φ-hom (CC.homotopy Fadd I S cover ψf ψf-in V) j) (φψ (f V) j)))
  where
  ψf : DC.Chain KI m
  ψf W = ψ (f W)
  ψf-in : CT.Chain-in KI (CC.whole Fadd I S) (CC.Coord Fadd I S) ψf
  ψf-in W = _ , λ i a idx e → ψ-in i (f W) (proj₂ (f-in W) i a) idx e

-- H preserves arrangement chains, so arrangement cycles are boundaries of arrangement chains.
H-in : ∀ f → CT.Chain-in Vn wholeV Asub f → CT.Chain-in Vn wholeV Asub (H f)
H-in f f-in U = _ , λ i a → φ-in i (CC.h Fadd I S ψf U) (λ idx e → proj₂ (CC.h-in Fadd I S ψf ψf-in U) i a idx e)
  where
  ψf : DC.Chain KI m
  ψf W = ψ (f W)
  ψf-in : CT.Chain-in KI (CC.whole Fadd I S) (CC.Coord Fadd I S) ψf
  ψf-in W = _ , λ i a idx e → ψ-in i (f W) (proj₂ (f-in W) i a) idx e

-- General case: H′ = φ h′ ψ and P = φ p ψ with ∂H′ + H′∂ + P = 1 on arrangement chains (no covering hypothesis).
-- P keeps, at U = ∅, the components of f(∅) along the blocks lying below no Aᵢ: the homology is V / ΣAᵢ.
H′ P : DC.Chain Vn m → DC.Chain Vn m
H′ f U = φ (CC.h′ Fadd I S (λ V → ψ (f V)) U)
P f U = φ (CC.p Fadd I S (λ V → ψ (f V)) U)

homotopy′ : ∀ f → CT.Chain-in Vn wholeV Asub f → ∀ V j →
  (DC.∂ Vn (H′ f) V j ⊞ H′ (DC.∂ Vn f) V j) ⊞ P f V j ≡ f V j
homotopy′ f f-in V j =
  trans (cong₂ _⊞_ (cong₂ _⊞_ (AT.∂-hom Vn KI φ-hom (CC.h′ Fadd I S ψf) V j)
                              (AT.Hom.φ-cong φ-hom (CC.h′-cong Fadd I S (λ W idx → sym (AT.∂-hom KI Vn ψ-hom f W idx)) V) j)) refl)
  (trans (cong (_⊞ P f V j) (sym (AT.Hom.φ-∙ φ-hom (DC.∂ KI (CC.h′ Fadd I S ψf) V) (CC.h′ Fadd I S (DC.∂ KI ψf) V) j)))
  (trans (sym (AT.Hom.φ-∙ φ-hom _ (CC.p Fadd I S ψf V) j))
  (trans (AT.Hom.φ-cong φ-hom (λ idx → CC.homotopy′ Fadd I S ψf ψf-in V idx) j) (φψ (f V) j))))
  where
  ψf : DC.Chain KI m
  ψf W = ψ (f W)
  ψf-in : CT.Chain-in KI (CC.whole Fadd I S) (CC.Coord Fadd I S) ψf
  ψf-in W = _ , λ i a idx e → ψ-in i (f W) (proj₂ (f-in W) i a) idx e

-- H′ preserves arrangement chains.
H′-in : ∀ f → CT.Chain-in Vn wholeV Asub f → CT.Chain-in Vn wholeV Asub (H′ f)
H′-in f f-in U = _ , λ i a → φ-in i (CC.h′ Fadd I S ψf U) (λ idx e → proj₂ (CC.h′-in Fadd I S ψf ψf-in U) i a idx e)
  where
  ψf : DC.Chain KI m
  ψf W = ψ (f W)
  ψf-in : CT.Chain-in KI (CC.whole Fadd I S) (CC.Coord Fadd I S) ψf
  ψf-in W = _ , λ i a idx e → ψ-in i (f W) (proj₂ (f-in W) i a) idx e
