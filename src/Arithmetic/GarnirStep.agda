{-# OPTIONS --safe --without-K #-}

-- The Garnir step of the straightening algorithm as a `Step` of
-- `Arithmetic.StraighteningSetoid`.
--
-- Let t be a column-standard tableau with a row descent x = (c, i), y = (c+1, i), and
-- E = garnirEmb vA vB the embedding of the Garnir sets (Arithmetic.GarnirTerm).
-- Garnir vanishing (Arithmetic.GarnirWiring.garnir-vanishing-tableau) gives
--     Σ_{r ∈ R₀} sgn r · (E r)·e_t = 0                      (R₀ = shuffles Sh(|vA|, |vB|)),
-- and R₀ ↭ id ∷ R' (Arithmetic.ShuffleTransversalGeneral.id-once), so by
-- Arithmetic.GarnirWiring.expansion-split
--     e_t = - Σ_{r ∈ R'} sgn r · s r · e_{colstd (r·t)},
-- as soon as (E r)·e_t = s r · e_{colstd (r·t)} (`ConjFixes`, from
-- Arithmetic.PolytabloidConjugation and the column-sign lemma of
-- Arithmetic.PolytabloidColumnSign).  Each r ∈ R' is a block-increasing nonidentity shuffle,
-- so colstd (r·t) ≺T t (`garnir-term-smaller`).  The result is a `Step`.
--
-- Hypotheses not proved here: the facts on the column group C of t (a closed list with
-- inverses, containing the extended Young subgroup, every member preserving columns), the
-- column geometry of A and B (`colA`, `colB`, `boundA`, `boundB`), the size count
-- |A| + |B| = (length of column c) + 1 (`ShapeBig`) and `ConjFixes` for the Garnir terms.
-- Reference: James, LNM 682, Thm 8.4; Fulton, Young Tableaux, §7.4.

module Arithmetic.GarnirStep where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Fin.Base using (Fin; _<_)
import Data.Fin.Base as Fin
import Data.Fin.Permutation as FP
open import Data.Integer.Base using (ℤ; _*_; -[1+_]) renaming (+_ to pos)
open import Data.List.Base using (List; []; _∷_; map; length)
import Data.List.Properties as ListP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
import Data.List.Relation.Binary.Permutation.Setoid as Perm
import Data.List.Relation.Binary.Permutation.Setoid.Properties as PermP
open import Data.Nat.Base using (ℕ; suc; _+_) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Function.Bundles using (Inverse)
open import Level using (Level; _⊔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
import Algebra.Construct.Pointwise as PW-Ab

open import Arithmetic.StraighteningSetoid using (ZModuleₛ; Comb; ⟦_⟧; scale; ⟦scale⟧; Step)
open import Arithmetic.ZActionModule using (ZAction; pointwise)
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumSetoid using (_↭ₑ_)
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList
  using (_≈ₛ_; mk≈; SPermSetoid; sp; Honest)
open import Arithmetic.SignedPermutationExtend using (Emb; module Emb; extend; ext; ext-just; ext-nothing; extend-cong)
open import Arithmetic.GarnirAssemblySetoid using (map-actS-↭)
open import Arithmetic.GarnirTableau using (InColumnGroup; colOf; rowOf)
open import Arithmetic.GarnirWiring using (garnir-vanishing-tableau; expansion-split; ColumnFixing; fixed-sum)
open import Arithmetic.PolytabloidConjugation using (ConjFixes; column-fixing-conj)
open import Arithmetic.PolytabloidVector using (polytabloid)
open import Arithmetic.PermutationSign using (sgnB; sgnB-id; sgnB-cong)
open import Arithmetic.TorsionFreeCancellation using (TorsionFree)
open import Arithmetic.ShuffleFactorisation using (Incr)
open import Arithmetic.ShuffleTransversalGeneral using (R₀; H₀; R₀-Rok; id-once; Rok)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Lex; module Tableaux)
open import Arithmetic.TableauColumnStandardise using (colstd; colstd-ColumnStandard)
open import Arithmetic.GarnirEmbedding using (garnirEmb)
open import Arithmetic.GarnirTerm
  using (vA; vB; values-unique; garnir-term; garnir-term-smaller)

open SPerm

------------------------------------------------------------------------
-- A signed sum with ConjFixes data is a ℤ-combination

module Expansion {lc lv : Level} {n : ℕ} (V : AbelianGroup lc lv) (Z : ZAction V) where
  private
    W = PW-Ab.abelianGroup (Fin n) V
    M = pointwise (Fin n) V Z
    module MM = ZModuleₛ M
  open Signed W
  open SEnd
  open ZAction Z using (·-neg)

  zs : Bool → ℤ
  zs false = pos 1
  zs true  = -[1+ 0 ]

  zs-sg : ∀ b x → (zs b MM.∙ x) MM.≈ sg b x
  zs-sg false x = MM.∙-one x
  zs-sg true  x = λ i → ·-neg (x i)

  module _ {A B T : Set} (g₁ : B → SEnd) (g₂ : A → B) (tab : A → T) (e : T → MM.V)
           (s : SEnd → Bool) (w : SEnd → MM.V) where

    coef : A → ℤ
    coef r = zs (sgn (g₁ (g₂ r)) xor s (g₁ (g₂ r)))

    terms : List A → Comb M e
    terms = map (λ r → coef r , tab r)

    fixed-sum-comb : ∀ Rs → All (λ r → w (g₁ (g₂ r)) MM.≈ e (tab r)) Rs →
      fixed-sum W s w (map g₁ (map g₂ Rs)) MM.≈ ⟦_⟧ M e (terms Rs)
    fixed-sum-comb [] [] = MM.refl
    fixed-sum-comb (r ∷ Rs) (ok ∷ oks) =
      AbelianGroup.∙-cong W head (fixed-sum-comb Rs oks)
      where
      g = g₁ (g₂ r)
      head : sg (sgn g) (sg (s g) (w g)) MM.≈ (coef r MM.∙ e (tab r))
      head = MM.trans (MM.sym (sg-xor (sgn g) (s g) (w g)))
               (MM.trans (MM.sym (zs-sg (sgn g xor s g) (w g)))
                 (MM.∙-cong (coef r) ok))

    -- v ≈ - Σ_{r ∈ Rs} (sgn r · s r) e (tab r)
    expansion-comb : ∀ v (idE : SEnd) → (∀ x → fun idE x MM.≈ x) → sgn idE ≡ false →
      ∀ (G : List SEnd) (Rs : List A) → _↭ₑ_ W G (idE ∷ map g₁ (map g₂ Rs)) →
      ColumnFixing W v s w (map g₁ (map g₂ Rs)) →
      All (λ r → w (g₁ (g₂ r)) MM.≈ e (tab r)) Rs →
      signed-sum G v MM.≈ AbelianGroup.ε W →
      v MM.≈ ⟦_⟧ M e (scale M e (-[1+ 0 ]) (terms Rs))
    expansion-comb v idE idf idsgn G Rs perm fx oks z =
      MM.trans (expansion-split W v idE idf idsgn G (map g₁ (map g₂ Rs)) s w perm fx z)
        (MM.trans (AbelianGroup.⁻¹-cong W (fixed-sum-comb Rs oks))
          (MM.trans (MM.sym (zs-sg true _)) (MM.sym (⟦scale⟧ M e (-[1+ 0 ]) (terms Rs)))))

------------------------------------------------------------------------
-- The Garnir step

-- extension of the identity is the identity
ext-id : ∀ {m n} (E : Emb m n) x → ext E (λ a → a) x ≡ x
ext-id E x = go (Emb.pre E x) refl
  where
  go : ∀ p → Emb.pre E x ≡ p → ext E (λ a → a) x ≡ x
  go (just a) q = trans (ext-just E (λ a → a) q) (Emb.ι-pre E q)
  go nothing  q = ext-nothing E (λ a → a) q

-- a shuffle increasing on both blocks, not the identity as a function
module _ (a b : ℕ) where

  Incr-resp : ∀ {f g : Fin (a + b) → Fin (a + b)} → (∀ x → f x ≡ g x) → Incr a f → Incr a g
  Incr-resp {f} {g} eq (iA , iN) =
    (λ i j pi pj lt → subst₂< (eq i) (eq j) (iA i j pi pj lt)) ,
    (λ i j pi pj lt → subst₂< (eq i) (eq j) (iN i j pi pj lt))
    where
    subst₂< : ∀ {u u′ v v′ : Fin (a + b)} → u ≡ u′ → v ≡ v′ → u < v → u′ < v′
    subst₂< refl refl p = p

  -- r ∈ R₀ is block-increasing, whichever member of its class is used
  Rok-Incr : ∀ {r : SPerm (Fin (a + b))} → Rok a b r → Incr a (Inverse.to (π r))
  Rok-Incr = proj₂

  Rok-resp : ∀ {p q : SPerm (Fin (a + b))} → p ≈ₛ q → Rok a b p → Rok a b q
  Rok-resp e (h , i) =
    trans (sym (_≈ₛ_.sign≈ e)) (trans h (sgnB-cong (_≈ₛ_.fun≈ e))) ,
    Incr-resp (_≈ₛ_.fun≈ e) i

  -- a nonidentity element of R₀ (an element not ≈ₛ id) is not the identity function
  nonid : ∀ {r : SPerm (Fin (a + b))} → Rok a b r → ¬ (sp FP.id ≈ₛ r) →
    ¬ (∀ z → Inverse.to (π r) z ≡ z)
  nonid {r} (h , _) nes f = nes (mk≈ (λ z → sym (f z))
    (sym′ {r} h f))
    where
    sym′ : ∀ {r : SPerm (Fin (a + b))} → sign r ≡ sgnB (Inverse.to (π r)) → (∀ z → Inverse.to (π r) z ≡ z) →
           sgnB {a + b} (λ z → z) ≡ sign r
    sym′ h f = sym (trans h (sgnB-cong f))

------------------------------------------------------------------------
-- The Garnir step for a column-standard tableau with a row descent

module Garnir {lc lv : Level} (V : AbelianGroup lc lv) (Z : ZAction V) (tf : TorsionFree V)
    (cs : Shape) {ℓr : ℕ} {Col : Set}
    (eV : Fin ℓr → AbelianGroup.Carrier V)
    (pos : Fin (size cs) → Fin ℓr × Col) (pos-inj : ∀ {x y} → pos x ≡ pos y → x ≡ y) where
  open Lex (size cs)
  open Tableaux (cell cs)
  private
    n = size cs
    W = PW-Ab.abelianGroup (Fin n) V
    M = pointwise (Fin n) V Z
    module MM = ZModuleₛ M
  open Signed W using (SEnd)
  open Expansion {n = n} V Z using (terms; expansion-comb)

  module _ (c : ℕ) (t : Tableau) (cst : ColumnStandard t) (x y : Fin n)
           (cx : col x ≡ c) (cy : col y ≡ suc c) (rxy : row x ≡ row y)
           (ty<tx : entry t y < entry t x) where
    private
      A′ = vA cs c t cst x y cx cy rxy ty<tx
      B′ = vB cs c t cst x y cx cy rxy ty<tx
      uniq = values-unique cs c t cst x y cx cy rxy ty<tx
      a = length A′
      b = length B′
      E = garnirEmb A′ B′ uniq
      gt = garnir-term cs c t cst x y cx cy rxy ty<tx
      smaller = garnir-term-smaller cs c t cst x y cx cy rxy ty<tx

      colstdCT : SPerm (Fin (a + b)) → CT
      colstdCT r = colstd cs (gt r) , colstd-ColumnStandard cs (gt r)

    -- Hypotheses: column group C of t, column geometry of the Garnir sets, the size count,
    -- and the relation of the Garnir terms to column-standard polytabloids.
    module _ (cA cB : Col) (L : ℕ)
        (colA : ∀ i → colOf pos (Emb.ι E (i Fin.↑ˡ b)) ≡ cA)
        (colB : ∀ j → colOf pos (Emb.ι E (a Fin.↑ʳ j)) ≡ cB)
        (boundA : ∀ z → colOf pos z ≡ cA → Fin.toℕ (rowOf pos z) <ℕ L)
        (boundB : ∀ z → colOf pos z ≡ cB → Fin.toℕ (rowOf pos z) <ℕ L)
        (ShapeBig : a + b ≡ suc L)
        (C : List (SPerm (Fin n)))
        (C-cols : All (InColumnGroup pos) C)
        (uC : UniqueS.Unique (SPermSetoid n) C)
        (∘-closed : ∀ {p q} → Any (p ≈ₛ_) C → Any (q ≈ₛ_) C → Any ((p ∘ₚ q) ≈ₛ_) C)
        (inv : ∀ {p} → Any (p ≈ₛ_) C → ∃ λ q → Any (q ≈ₛ_) C × (p ∘ₚ q) ≈ₛ idₚ)
        (H⊆C : All (λ h → Any (h ≈ₛ_) C) (map (extend E) (H₀ a b)))
        (e : CT → MM.V)
        (e-t : e (t , cst) MM.≈ polytabloid V eV pos C)
        (s : SEnd → Bool) (w : SEnd → MM.V)
        (fixes : ∀ r → Rok a b r → ¬ (sp FP.id ≈ₛ r) → ConjFixes V eV pos C s w (extend E r))
        (w-ok : ∀ r → Rok a b r → ¬ (sp FP.id ≈ₛ r) →
                w (actS (Fin n) V (extend E r)) MM.≈ e (colstdCT r))
        where

      big : L <ℕ a + b
      big = subst (L <ℕ_) (sym ShapeBig) (ℕP.n<1+n L)

      vanish = garnir-vanishing-tableau V eV pos pos-inj a b E cA cB L colA colB boundA boundB
                 big C C-cols uC ∘-closed inv H⊆C tf

      -- the Garnir expansion of e_t
      garnir-step : Step M e (λ u → Standard (proj₁ u)) _≺_ (t , cst)
      garnir-step with id-once a b
      ... | R′ , perm , nes = step-from R′ perm nes
        where
        R′-ok : ∀ R′ → Perm._↭_ (SPermSetoid (a + b)) (R₀ a b) (sp FP.id ∷ R′) → All (Rok a b) R′
        R′-ok R′ perm with PermP.All-resp-↭ (SPermSetoid (a + b)) (Rok-resp a b) perm (R₀-Rok a b)
        ... | _ ∷ ok = ok

        step-from : ∀ R′ → Perm._↭_ (SPermSetoid (a + b)) (R₀ a b) (sp FP.id ∷ R′) →
          All (λ z → ¬ (sp FP.id ≈ₛ z)) R′ → Step M e (λ u → Standard (proj₁ u)) _≺_ (t , cst)
        step-from R′ perm nes = scale M e (-[1+ 0 ]) (terms (actS (Fin n) V) (extend E) colstdCT e s w R′)
          , small , MM.trans e-t eq
          where
          ok = R′-ok R′ perm
          both : All (λ r → Rok a b r × ¬ (sp FP.id ≈ₛ r)) R′
          both = All.zip (ok , nes)
          hyp : All (ConjFixes V eV pos C s w) (map (extend E) R′)
          hyp = AllP.map⁺ (All.map (λ {r} (k , ne) → fixes r k ne) both)
          fx = column-fixing-conj V eV pos C (map (extend E) R′) s w hyp
          perm′ = map-actS-↭ V (PermP.map⁺ (SPermSetoid (a + b)) (SPermSetoid n) (extend-cong E) perm)
          eq = expansion-comb (actS (Fin n) V) (extend E) colstdCT e s w
                 (polytabloid V eV pos C) (actS (Fin n) V (extend E (sp FP.id)))
                 (λ f i → AbelianGroup.reflexive V (cong f (ext-id E i)))
                 (sgnB-id (a + b))
                 (map (actS (Fin n) V) (map (extend E) (R₀ a b))) R′ perm′ fx
                 (All.map (λ {r} (k , ne) → w-ok r k ne) both) vanish
          small : All (λ p → proj₂ p ≺ (t , cst)) (scale M e (-[1+ 0 ]) (terms (actS (Fin n) V) (extend E) colstdCT e s w R′))
          small = AllP.map⁺ (AllP.map⁺ (All.map (λ {r} (k , ne) → smaller r (Rok-Incr a b {r} k) (nonid a b {r} k ne)) both))
