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
open import Data.Integer.Base using (ℤ; -[1+_]) renaming (+_ to pos)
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
open import Function.Bundles using (Inverse)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)

open import Arithmetic.StraighteningSetoid using (ZModuleₛ; Comb; ⟦_⟧; scale; ⟦scale⟧; Step)
open import Arithmetic.ZActionModule using (ZAction; toZModule)
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumSetoid using (_↭ₑ_; signed-sum-↭ₛ)
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList
  using (_≈ₛ_; mk≈; SPermSetoid; sp; Honest)
open import Arithmetic.SignedPermutationExtend using (Emb; module Emb; extend; ext; ext-just; ext-nothing; extend-cong)
open import Arithmetic.GarnirAssemblySetoid using (map-act-↭)
open import Arithmetic.GarnirTableau using (InColumnGroup; colOf; rowOf)
open import Arithmetic.GarnirWiring using (garnir-vanishing-tableau; expansion)
open import Arithmetic.PolytabloidConjugation using (ConjFixesAt; conj-fixes-step)
open import Arithmetic.PolytabloidVector using (polytabloid)
open import Arithmetic.SignedRepresentation using (module Representation; Representation; module TabloidVectors; TabloidVectors)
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

module Expansion {lc lv : Level} {n : ℕ} (ρ : Representation n lc lv) (Z : ZAction (Representation.W ρ)) where
  private
    M = toZModule Z
    module MM = ZModuleₛ M
  open Representation ρ using (W)
  open Signed W
  open SEnd
  open ZAction Z using (·-neg)

  zs : Bool → ℤ
  zs false = pos 1
  zs true  = -[1+ 0 ]

  zs-sg : ∀ b x → (zs b MM.∙ x) MM.≈ sg b x
  zs-sg false x = MM.∙-one x
  zs-sg true  x = ·-neg x

  module _ {A T : Set} (g : A → SEnd) (tab : A → T) (e : T → MM.V) (s : A → Bool) where

    coef : A → ℤ
    coef r = zs (sgn (g r) xor s r)

    terms : List A → Comb M e
    terms = map (λ r → coef r , tab r)

    -- Σ_{r ∈ Rs} sgn r · r·v = Σ coef r · e (tab r), when r·v = ± e (tab r)
    sum-comb : ∀ v Rs → All (λ r → fun (g r) v MM.≈ sg (s r) (e (tab r))) Rs →
      signed-sum (map g Rs) v MM.≈ ⟦_⟧ M e (terms Rs)
    sum-comb v [] [] = MM.refl
    sum-comb v (r ∷ Rs) (ok ∷ oks) =
      AbelianGroup.∙-cong W head (sum-comb v Rs oks)
      where
      head : sg (sgn (g r)) (fun (g r) v) MM.≈ (coef r MM.∙ e (tab r))
      head = MM.trans (sg-cong (sgn (g r)) ok)
               (MM.trans (MM.sym (sg-xor (sgn (g r)) (s r) (e (tab r))))
                 (MM.sym (zs-sg (sgn (g r) xor s r) (e (tab r)))))

    -- v ≈ - Σ_{r ∈ Rs} (sgn r · s r) e (tab r)
    expansion-comb : ∀ v (idE : SEnd) → (∀ x → fun idE x MM.≈ x) → sgn idE ≡ false →
      ∀ (G : List SEnd) (Rs : List A) → _↭ₑ_ W G (idE ∷ map g Rs) →
      All (λ r → fun (g r) v MM.≈ sg (s r) (e (tab r))) Rs →
      signed-sum G v MM.≈ AbelianGroup.ε W →
      v MM.≈ ⟦_⟧ M e (scale M e (-[1+ 0 ]) (terms Rs))
    expansion-comb v idE idf idsgn G Rs perm fx z =
      MM.trans (expansion W v idE idf idsgn (map g Rs)
                  (MM.trans (MM.sym (signed-sum-↭ₛ W perm v)) z))
        (MM.trans (AbelianGroup.⁻¹-cong W (sum-comb v Rs fx))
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

module Garnir {lc lv : Level} (cs : Shape) (ρ : Representation (size cs) lc lv)
    (Z : ZAction (Representation.W ρ)) (tf : TorsionFree (Representation.W ρ))
    {ℓr : ℕ} {Col : Set}
    (T : TabloidVectors ρ ℓr)
    (pos : Fin (size cs) → Fin ℓr × Col) (pos-inj : ∀ {x y} → pos x ≡ pos y → x ≡ y) where
  open Lex (size cs)
  open Tableaux (cell cs)
  private
    n = size cs
    M = toZModule Z
    module MM = ZModuleₛ M
  open Representation ρ using (W; act; ·-resp; ·-id)
  open Signed W using (SEnd; signed-sum; sg)
  open Expansion ρ Z using (terms; expansion-comb)

  -- The step from a vanishing Garnir sum, for any embedding E of the two blocks and any map `tab` from
  -- shuffles to column-standard tableaux. The Garnir sets of a tableau enter only in `garnir-step`:
  -- here E and `tab` are variables, so that they are not normalised.
  module FromVanishing (u : CT) {a b : ℕ} (E : Emb (a + b) n) (tab : SPerm (Fin (a + b)) → CT)
      (smaller : ∀ r → Incr a (Inverse.to (π r)) → ¬ (∀ z → Inverse.to (π r) z ≡ z) → tab r ≺ u)
      (C : List (SPerm (Fin n)))
      (e : CT → MM.V)
      (e-u : e u MM.≈ polytabloid ρ T pos C)
      (s : SPerm (Fin (a + b)) → Bool)
      (fixes : ∀ r → Rok a b r → ¬ (sp FP.id ≈ₛ r) → ConjFixesAt ρ T pos C (extend E r) (s r) (e (tab r)))
      (vanish : signed-sum (map act (map (extend E) (R₀ a b))) (polytabloid ρ T pos C) MM.≈ AbelianGroup.ε W)
      where
    private
      Sₛ = SPermSetoid (a + b)

      g : SPerm (Fin (a + b)) → SEnd
      g r = act (extend E r)

      idₑ : SPerm (Fin (a + b))
      idₑ = sp FP.id

    R′-ok : ∀ {R′} → Perm._↭_ Sₛ (R₀ a b) (idₑ ∷ R′) → All (Rok a b) R′
    R′-ok perm = All.tail (PermP.All-resp-↭ Sₛ (Rok-resp a b) perm (R₀-Rok a b))

    step-from : ∀ R′ → Perm._↭_ Sₛ (R₀ a b) (idₑ ∷ R′) → All (λ z → ¬ (idₑ ≈ₛ z)) R′ →
      Step M e (λ v → Standard (proj₁ v)) _≺_ u
    step-from R′ perm nes = scale M e (-[1+ 0 ]) (terms g tab e s R′) , small , MM.trans e-u eq
      where
      both : All (λ r → Rok a b r × ¬ (idₑ ≈ₛ r)) R′
      both = All.zip (R′-ok perm , nes)

      fx : All (λ r → SEnd.fun (g r) (polytabloid ρ T pos C) MM.≈ sg (s r) (e (tab r))) R′
      fx = All.map (λ {r} (k , ne) → conj-fixes-step ρ T pos C {extend E r} {s r} {e (tab r)} (fixes r k ne)) both

      perm′ : _↭ₑ_ W (map act (map (extend E) (R₀ a b))) (g idₑ ∷ map g R′)
      perm′ = subst (λ G → _↭ₑ_ W (map act (map (extend E) (R₀ a b))) (g idₑ ∷ G))
                    (sym (ListP.map-∘ {g = act} {f = extend E} R′))
                    (map-act-↭ ρ (PermP.map⁺ Sₛ (SPermSetoid n) (extend-cong E) perm))

      eq : polytabloid ρ T pos C MM.≈ ⟦_⟧ M e (scale M e (-[1+ 0 ]) (terms g tab e s R′))
      eq = expansion-comb g tab e s (polytabloid ρ T pos C) (g idₑ)
             (λ f → MM.trans (·-resp {extend E idₑ} {idₚ} (mk≈ (ext-id E) (sgnB-id (a + b))) f) (·-id f))
             (sgnB-id (a + b)) (map act (map (extend E) (R₀ a b))) R′ perm′ fx vanish

      small : All (λ p → proj₂ p ≺ u) (scale M e (-[1+ 0 ]) (terms g tab e s R′))
      small = AllP.map⁺ (AllP.map⁺ (All.map
                (λ {r} (k , ne) → smaller r (Rok-Incr a b {r} k) (nonid a b {r} k ne)) both))

    step : Step M e (λ v → Standard (proj₁ v)) _≺_ u
    step = let R′ , perm , nes = id-once a b in step-from R′ perm nes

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
        (e-t : e (t , cst) MM.≈ polytabloid ρ T pos C)
        (s : SPerm (Fin (a + b)) → Bool)
        (fixes : ∀ r → Rok a b r → ¬ (sp FP.id ≈ₛ r) →
                 ConjFixesAt ρ T pos C (extend E r) (s r) (e (colstdCT r)))
        where

      big : L <ℕ a + b
      big = subst (L <ℕ_) (sym ShapeBig) (ℕP.n<1+n L)

      -- the Garnir expansion of e_t
      garnir-step : Step M e (λ u → Standard (proj₁ u)) _≺_ (t , cst)
      garnir-step = FromVanishing.step (t , cst) {a} {b} E colstdCT smaller C e e-t s fixes
        (garnir-vanishing-tableau ρ T pos pos-inj a b E cA cB L colA colB boundA boundB
           big C C-cols uC ∘-closed inv H⊆C tf)
