{-# OPTIONS --safe --without-K #-}

-- Garnir vanishing for a tableau: G·e_t = 0 with the shuffle transversal.
--
-- Wires together
--   * Arithmetic.TableauPosBridge  (position data pos t of a tableau t),
--   * Arithmetic.GarnirTableau     (rows of k·t, swap fixes the tabloid),
--   * Arithmetic.ShuffleTransversalGeneral (R₀, H₀: S_{a+b} = Sh(a,b) · (S_a × S_b)),
--   * Arithmetic.GarnirSubset      (vanishing for A ∪ B ⊊ entries).
--
-- Pigeonhole with a column bound.  The rows that A ⊆ column cA and B ⊆ column cB can occupy
-- in k·t, for k preserving columns, lie below a bound L (the length of column cA); the
-- bound, not the number of rows of the whole shape, must be smaller than |A| + |B|.
-- `mixed-row-bounded` is `Arithmetic.GarnirTableau.mixed-row-column` with this refinement.
-- `garnir-sizes` is the arithmetic of the Garnir sets at a row descent: with
-- |A| = L - i (column c, rows i, …, L-1) and |B| = i + 1 (column c+1, rows 0, …, i),
-- |A| + |B| = L + 1 > L.
--
-- The group-theoretic data (column group C, closed, with inverses, containing the extended
-- Young subgroup) are hypotheses.
-- References: James, LNM 682, §7 (Garnir relations); Fulton, Young Tableaux, §7.4.

module Arithmetic.GarnirWiring where

open import Algebra.Bundles using (AbelianGroup)
import Data.Fin.Base as Fin
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; []; _∷_; map; length; _++_; concatMap)
import Data.List.Properties as ListP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Membership.Setoid as Membership
open import Data.Bool.Base using (Bool; false)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_)
open import Data.Nat.Base using () renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; ∃₂; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
import Relation.Binary.PropositionalEquality as Eq
open import Relation.Nullary.Negation using (contradiction)
import Algebra.Construct.Pointwise as PW-Ab

open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumSetoid using (_↭ₑ_; signed-sum-↭ₛ)
open import Arithmetic.SignedPermutationAction
open import Arithmetic.SignedPermutationList using (_≈ₛ_; SPermSetoid; allSPerms; allSPerms-complete)
open import Arithmetic.PermutationSign using (sgnB-id)
open import Arithmetic.ShuffleTransversal using (_⋆'_)
open import Arithmetic.SignedPermutationExtend using (Emb; module Emb; extend; ι-inj)
open import Arithmetic.TorsionFreeCancellation using (TorsionFree)
open import Arithmetic.TorsionFreeFunction using (torsionFree-function)
open import Arithmetic.GarnirPigeonhole using (garnir-pigeonhole)
open import Arithmetic.ColumnReadOrder using (module Tableaux)
open import Arithmetic.GarnirTableau
open import Arithmetic.GarnirSubset using (garnir-vanishing-subset; actE)
open import Arithmetic.GarnirCosetReduction using (coset-from-bag)
open import Arithmetic.ShuffleTransversalGeneral
open import Arithmetic.PolytabloidVector using (polytabloid) renaming (b to tabloid-vec)

open SPerm

------------------------------------------------------------------------
-- Shape arithmetic

-- length of column c of a shape (a list of column lengths)
colLen : List ℕ → ℕ → ℕ
colLen []        _       = 0
colLen (h ∷ cs) zero    = h
colLen (h ∷ cs) (suc c) = colLen cs c

-- |A| + |B| = L + 1 for A = rows i..L-1 of column c and B = rows 0..i of column c+1,
-- where i < L = colLen c.  (Row i exists in column c+1 and column c+1 is not longer, so
-- i < colLen (c+1) ≤ L.)
garnir-sizes : ∀ L i → i <ℕ L → (L ∸ i) + suc i ≡ suc L
garnir-sizes L i i<L = trans (ℕP.+-comm (L ∸ i) (suc i)) (cong suc (ℕP.m+[n∸m]≡n (ℕP.<⇒≤ i<L)))

garnir-big : ∀ L i → i <ℕ L → L <ℕ (L ∸ i) + suc i
garnir-big L i i<L = Eq.subst (L <ℕ_) (sym (garnir-sizes L i i<L)) (ℕP.n<1+n L)

-- the shape version: column c+1 not longer than column c, row i in column c+1
garnir-big-shape : ∀ cs c i → colLen cs (suc c) ≤ colLen cs c → i <ℕ colLen cs (suc c) →
  colLen cs c <ℕ (colLen cs c ∸ i) + suc i
garnir-big-shape cs c i le i<L′ = garnir-big (colLen cs c) i (ℕP.<-≤-trans i<L′ le)

------------------------------------------------------------------------
-- Pigeonhole with a bound on the rows of the two columns

module _ {n ℓ : ℕ} {Col : Set} (pos : Fin n → Fin ℓ × Col)
         (pos-inj : ∀ {x y} → pos x ≡ pos y → x ≡ y) where

  mixed-row-bounded : ∀ {a b} (ιA : Fin a → Fin n) (ιB : Fin b → Fin n) cA cB (L : ℕ) →
    (∀ i {j} → ιA i ≡ ιA j → i ≡ j) → (∀ i {j} → ιB i ≡ ιB j → i ≡ j) →
    (∀ i → colOf pos (ιA i) ≡ cA) → (∀ i → colOf pos (ιB i) ≡ cB) →
    (∀ x → colOf pos x ≡ cA → toℕ (rowOf pos x) <ℕ L) →
    (∀ x → colOf pos x ≡ cB → toℕ (rowOf pos x) <ℕ L) → L <ℕ a + b →
    ∀ k → InColumnGroup pos k → ∃₂ λ (i : Fin a) (j : Fin b) → rowIn pos k (ιA i) ≡ rowIn pos k (ιB j)
  mixed-row-bounded {a} {b} ιA ιB cA cB L injA injB colA colB boundA boundB lt k kc =
    let i , j , e = garnir-pigeonhole (λ i → fromℕ< (pA i)) (λ j → fromℕ< (pB j))
                      (λ eq → rowIn-inj-column pos pos-inj ιA cA injA colA k kc (injF (pA _) (pA _) eq))
                      (λ eq → rowIn-inj-column pos pos-inj ιB cB injB colB k kc (injF (pB _) (pB _) eq))
                      lt
    in i , j , injF (pA i) (pB j) e
    where
    pA : ∀ i → toℕ (rowIn pos k (ιA i)) <ℕ L
    pA i = boundA (src pos k (ιA i)) (trans (kc (ιA i)) (colA i))
    pB : ∀ j → toℕ (rowIn pos k (ιB j)) <ℕ L
    pB j = boundB (src pos k (ιB j)) (trans (kc (ιB j)) (colB j))
    injF : ∀ {x y : Fin ℓ} (p : toℕ x <ℕ L) (q : toℕ y <ℕ L) → fromℕ< p ≡ fromℕ< q → x ≡ y
    injF p q e = FinP.toℕ-injective
      (trans (sym (FinP.toℕ-fromℕ< p)) (trans (cong toℕ e) (FinP.toℕ-fromℕ< q)))

------------------------------------------------------------------------
-- The two blocks of Fin (a + b) and the Young subgroup

module _ (a b : ℕ) where

  ↑ˡ-inj : ∀ {i j : Fin a} → (i Fin.↑ˡ b) ≡ (j Fin.↑ˡ b) → i ≡ j
  ↑ˡ-inj {i} {j} e = FinP.↑ˡ-injective b i j e

  ↑ʳ-inj : ∀ {i j : Fin b} → (a Fin.↑ʳ i) ≡ (a Fin.↑ʳ j) → i ≡ j
  ↑ʳ-inj {i} {j} e = FinP.toℕ-injective (ℕP.+-cancelˡ-≡ a _ _
    (trans (sym (FinP.toℕ-↑ʳ a i)) (trans (cong toℕ e) (FinP.toℕ-↑ʳ a j))))

  blocks-disjoint : ∀ (i : Fin a) (k : Fin b) → (i Fin.↑ˡ b) ≢ (a Fin.↑ʳ k)
  blocks-disjoint i k e = ℕP.<⇒≱ (Eq.subst (_<ℕ a) (trans (sym (FinP.toℕ-↑ˡ i b))
      (trans (cong toℕ e) (FinP.toℕ-↑ʳ a k))) (FinP.toℕ<n i))
    (ℕP.m≤m+n a (toℕ k))

  -- the Young subgroup list H₀ is nonempty: R₀ ⋆' H₀ contains the identity
  private
    open Membership (SPermSetoid (a + b)) using (_∈_)

    ⋆'-[] : ∀ (R : List (SPerm (Fin (a + b)))) → (R ⋆' []) ≡ []
    ⋆'-[] []      = refl
    ⋆'-[] (r ∷ R) = ⋆'-[] R

    nonempty-⋆ : ∀ (R H : List (SPerm (Fin (a + b)))) {z} → z ∈ (R ⋆' H) → ∃ λ k → length H ≡ suc k
    nonempty-⋆ R []      m with Eq.subst (_ ∈_) (⋆'-[] R) m
    ... | ()
    nonempty-⋆ R (h ∷ H) m = _ , refl

    id∈allSPerms : idₚ ∈ allSPerms (a + b)
    id∈allSPerms = allSPerms-complete idₚ (sym (sgnB-id (a + b)))

  H₀-nonempty : ∃ λ k → length (H₀ a b) ≡ suc k
  H₀-nonempty = nonempty-⋆ (R₀ a b) (H₀ a b) (shuffle-onto-general a b id∈allSPerms)

------------------------------------------------------------------------
-- G·e_t = 0

module _ {c ℓv} {n ℓ : ℕ} (V : AbelianGroup c ℓv) (e : Fin ℓ → AbelianGroup.Carrier V)
         {Col : Set} (pos : Fin n → Fin ℓ × Col)
         (pos-inj : ∀ {x y} → pos x ≡ pos y → x ≡ y)
         (a b : ℕ) (E : Emb (a + b) n) (cA cB : Col) (L : ℕ)
         (colA : ∀ i → colOf pos (Emb.ι E (i Fin.↑ˡ b)) ≡ cA)
         (colB : ∀ j → colOf pos (Emb.ι E (a Fin.↑ʳ j)) ≡ cB)
         (boundA : ∀ x → colOf pos x ≡ cA → toℕ (rowOf pos x) <ℕ L)
         (boundB : ∀ x → colOf pos x ≡ cB → toℕ (rowOf pos x) <ℕ L)
         (big : L <ℕ a + b)
         (C : List (SPerm (Fin n)))
         (C-cols : All (InColumnGroup pos) C)
         (uC : UniqueS.Unique (SPermSetoid n) C)
         (∘-closed : ∀ {x y} → Any (x ≈ₛ_) C → Any (y ≈ₛ_) C → Any ((x ∘ₚ y) ≈ₛ_) C)
         (inv : ∀ {x} → Any (x ≈ₛ_) C → ∃ λ y → Any (y ≈ₛ_) C × (x ∘ₚ y) ≈ₛ idₚ)
         (H⊆C : All (λ h → Any (h ≈ₛ_) C) (map (extend E) (H₀ a b)))
         where
  private
    X = Fin n
    W = PW-Ab.abelianGroup X V
    ι = Emb.ι E

  -- the Garnir transversal, as permutations of the entries
  Rₜ : List (SPerm X)
  Rₜ = map (extend E) (R₀ a b)

  garnir-vanishing-tableau : TorsionFree V →
    AbelianGroup._≈_ W (Signed.signed-sum W (map (actS X V) Rₜ) (polytabloid V e pos C))
                       (AbelianGroup.ε W)
  garnir-vanishing-tableau tf =
    garnir-vanishing-subset V E (Fin._↑ˡ b) (Fin._↑ʳ_ a) (blocks-disjoint a b) C Rₜ
      (map (extend E) (H₀ a b)) (b-vec) (rowIn pos)
      (All.map (λ {k} kc → mixed-row-bounded pos pos-inj (λ i → ι (i Fin.↑ˡ b)) (λ j → ι (a Fin.↑ʳ j)) cA cB L
          (λ i eq → ↑ˡ-inj a b (ι-inj E eq)) (λ i eq → ↑ʳ-inj a b (ι-inj E eq)) colA colB boundA boundB big k kc) C-cols)
      (λ k i j same x → AbelianGroup.reflexive V (Eq.cong e
         (swap-tabloid (ι (i Fin.↑ˡ b)) (ι (a Fin.↑ʳ j))
            (λ eq → blocks-disjoint a b i j (ι-inj E eq)) pos k same x)))
      uC ∘-closed inv H⊆C coset′ (Eq.subst (λ L′ → ∃ λ k → L′ ≡ suc k) (sym (ListP.length-map (extend E) (H₀ a b))) (H₀-nonempty a b))
      (torsionFree-function V tf)
    where
    b-vec = tabloid-vec V e pos
    coset′ = Eq.subst₂ (λ P Q → _↭ₑ_ W (Signed._⋆_ W P Q) (map (actE V E) (allSPerms (a + b))))
               (ListP.map-∘ (R₀ a b)) (ListP.map-∘ (H₀ a b)) (coset-general a b V E)

------------------------------------------------------------------------
-- The expansion e_t = - Σ_{r ≠ id} sgn r · r·e_t, and column fixing
--
-- If a list G of signed endomorphisms is id ∷ G′ (up to rearrangement) and Σ_G sgn g · g v = 0,
-- then v = - Σ_{G′} sgn g · g v.  `ColumnFixing`: each g·v is ± a chosen vector w g (for the
-- Garnir terms r·e_t = e_{r t}: w g = e_{colstd (r t)} and s g records the sign of the
-- column permutation c with c·(r t) = colstd (r t); then g·v = sg (s g) (w g)).

module _ {c ℓv} (M : AbelianGroup c ℓv) where
  open Signed M
  open SEnd
  open AbelianGroup M renaming (Carrier to Mc; refl to ≈refl; trans to ≈trans; sym to ≈sym)
  open import Algebra.Properties.Group group using (inverseˡ-unique)
  open import Relation.Binary.Reasoning.Setoid setoid

  -- the sum of the signed vectors Σ sgn g · s g · w g
  fixed-sum : (SEnd → Bool) → (SEnd → Mc) → List SEnd → Mc
  fixed-sum s w []       = ε
  fixed-sum s w (g ∷ Gs) = sg (sgn g) (sg (s g) (w g)) ∙ fixed-sum s w Gs

  ColumnFixing : Mc → (SEnd → Bool) → (SEnd → Mc) → List SEnd → Set _
  ColumnFixing v s w Gs = All (λ g → fun g v ≈ sg (s g) (w g)) Gs

  fix-sum : ∀ v s w Gs → ColumnFixing v s w Gs → signed-sum Gs v ≈ fixed-sum s w Gs
  fix-sum v s w []       []       = ≈refl
  fix-sum v s w (g ∷ Gs) (p ∷ ps) = ∙-cong (sg-cong (sgn g) p) (fix-sum v s w Gs ps)

  -- v ≈ - Σ_{G′}, given Σ_{id ∷ G′} ≈ 0
  expansion : ∀ v (idE : SEnd) → (∀ x → fun idE x ≈ x) → sgn idE ≡ false → ∀ Gs →
    signed-sum (idE ∷ Gs) v ≈ ε → v ≈ signed-sum Gs v ⁻¹
  expansion v idE idf idsgn Gs z = inverseˡ-unique v (signed-sum Gs v) (≈trans (∙-cong (≈sym term-id) ≈refl) z)
    where
    term-id : term idE v ≈ v
    term-id = Eq.subst (λ b → sg b (fun idE v) ≈ v) (Eq.sym idsgn) (idf v)

  expansion-fixed : ∀ v (idE : SEnd) → (∀ x → fun idE x ≈ x) → sgn idE ≡ false → ∀ Gs s w →
    ColumnFixing v s w Gs → signed-sum (idE ∷ Gs) v ≈ ε → v ≈ fixed-sum s w Gs ⁻¹
  expansion-fixed v idE idf idsgn Gs s w fx z =
    ≈trans (expansion v idE idf idsgn Gs z) (⁻¹-cong (fix-sum v s w Gs fx))

  -- G ↭ id ∷ G′ and Σ_G ≈ 0 give v ≈ -Σ_{G′} sgn g · s g · w g
  expansion-split : ∀ v (idE : SEnd) → (∀ x → fun idE x ≈ x) → sgn idE ≡ false → ∀ G Gs s w →
    _↭ₑ_ M G (idE ∷ Gs) → ColumnFixing v s w Gs → signed-sum G v ≈ ε → v ≈ fixed-sum s w Gs ⁻¹
  expansion-split v idE idf idsgn G Gs s w p fx z =
    expansion-fixed v idE idf idsgn Gs s w fx (≈trans (≈sym (signed-sum-↭ₛ M p v)) z)

------------------------------------------------------------------------
-- For a tableau t: pos = TableauPosBridge.pos t

module WordTableau {n ℓ : ℕ} (cell : Fin n → ℕ × ℕ)
    (rowBound : ∀ i → proj₂ (cell i) <ℕ ℓ) (cell-inj : ∀ {i j} → cell i ≡ cell j → i ≡ j)
    (t : Tableaux.Tableau cell) where
  open import Arithmetic.TableauPosBridge using (pos; pos-inj)

  -- G·e_t = 0 for the polytabloid e_t of the word t (all remaining arguments as in
  -- `garnir-vanishing-tableau`)
  garnir-vanishing-word = λ {c ℓv} (V : AbelianGroup c ℓv) e →
    garnir-vanishing-tableau V e (pos cell rowBound cell-inj t) (pos-inj cell rowBound cell-inj t)
