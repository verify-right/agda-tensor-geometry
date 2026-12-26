{-# OPTIONS --safe --without-K #-}
-- Wick's theorem for two normal-ordered products, over an abstract algebra.
--
-- Setting. K is a commutative ring and E a (noncommutative) ring with a ring
-- homomorphism ι : K → E into its centre (`CentralEmbedding`), i.e. E is a
-- K-algebra; the action is s • e = ι s * e. Creator and annihilator parts
-- C, A : α → E of the fields satisfy, for a kernel κ : α → α → K,
--
--   A x * C y + C y * A x = κ x y · 1        (hac)
--   A x * A y + A y * A x = 0                (haa).
--
-- The normal product of a word is defined by
--   normal []      = 1
--   normal (f ∷ r) = C f * normal r + (-1)^|r| • (normal r * A f).
--
-- `ann-mul-normal`: commuting one annihilator through a
-- normal product,
--   A x * normal r = (-1)^|r| • (normal r * A x) + Σ_{j} (-1)^j κ x r[j] • normal (r minus r[j]).
-- The sum runs over `dels r`, the list of all ways to delete one field of r;
-- the position j is recorded by the deletion witness `Del`, with sign `sgnΔ`.
--
-- `normal-mul-normal`: Wick expansion of a product of two normal products,
--   normal l * normal r = Σ_{M : Matching l r ρ} weight M • normal ρ,
-- summed over `matchings l r`, an explicit list containing every partial matching
-- (`matchings-complete`). The head x of l is skipped or paired with a field y of
-- r; a pair has weight (-1)^|l'| (-1)^j κ x y, where l' is the rest of l and j
-- the position of y in the remaining right word. The proof is two inductions:
-- `ann-mul-normal` on r, then `normal-mul-normal` on l, with the parity
-- `residual-sign` (-1)^|ρ| = (-1)^|l| (-1)^|r|.
--
-- Source: Lean `OAI.LinearAlgebra.SpectralBooks.Fermion.normal` and
-- `Fermion.ann_mul_normal` in openai_math
-- `lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickFields.lean`
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickFields.lean);
-- `Fermion.Matching`, `Matching.weight`, `Matching.residual_sign`,
-- `Fermion.normal_mul_normal` in `.../Fermion/WickOrder.lean` of the same revision.
-- Differences: Lean sums over `j : Fin r.length` with `r.eraseIdx j`; here the
-- finite sum is a fold over the explicit list `dels r` of deletion witnesses
-- (relational `eraseIdx`, for
-- arbitrary labels). `Arithmetic.MatchingWeight` instantiates `Del` and `Matching`
-- at ℕ labels (no weight there). `Matching` and `Del` are defined here once.
-- Equality is the setoid equality of E; no choice is used.
module Algebra.Wick where

open import Algebra.Bundles using (CommutativeRing; Ring)
open import Level using (Level; _⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Fin.Base as F
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-concatMap⁺)
import Data.List.Relation.Unary.All as All
open import Algebra.FoldMap as FoldMap using (IsFoldMap; rules)
open import Data.List.Relation.Unary.Any as Any using (here; there)

record CentralEmbedding {c ℓ d m} (K : CommutativeRing c ℓ) (E : Ring d m)
                        : Set (c ⊔ ℓ ⊔ d ⊔ m) where
  private module K = CommutativeRing K
  private module E = Ring E
  field
    ι       : K.Carrier → E.Carrier
    ι-cong  : ∀ {s t} → s K.≈ t → ι s E.≈ ι t
    ι-+     : ∀ s t → ι (s K.+ t) E.≈ ι s E.+ ι t
    ι-*     : ∀ s t → ι (s K.* t) E.≈ ι s E.* ι t
    ι-0     : ι K.0# E.≈ E.0#
    ι-1     : ι K.1# E.≈ E.1#
    central : ∀ s e → ι s E.* e E.≈ e E.* ι s

------------------------------------------------------------------------
-- Deleting one field

module Deletion {a} {α : Set a} where

  data Del (y : α) : List α → List α → Set a where
    here  : ∀ {r} → Del y (y ∷ r) r
    there : ∀ {z r r'} → Del y r r' → Del y (z ∷ r) (z ∷ r')

  length-del : ∀ {y r r'} → Del y r r' → length r ≡ suc (length r')
  length-del here      = P.refl
  length-del (there d) = P.cong suc (length-del d)

  record Pick (r : List α) : Set a where
    constructor pick
    field
      y    : α
      rest : List α
      del  : Del y r rest

  liftPick : ∀ z {r} → Pick r → Pick (z ∷ r)
  liftPick z (pick y r' d) = pick y (z ∷ r') (there d)

  -- All ways to delete one field, in order of position.
  dels : (r : List α) → List (Pick r)
  dels []      = []
  dels (z ∷ r) = pick z r here ∷ map (liftPick z) (dels r)

  ----------------------------------------------------------------
  -- Partial matchings of two words

  -- `Matching l r ρ`: each field of l is left unmatched, or paired with a
  -- field of r that is then deleted. ρ lists the unmatched fields of l
  -- followed by the unmatched fields of r. This is the generic-label form of
  -- `Arithmetic.MatchingWeight.Matching` (there the labels are ℕ).
  data Matching : List α → List α → List α → Set a where
    nil  : ∀ {r} → Matching [] r r
    skip : ∀ {x l r ρ} → Matching l r ρ → Matching (x ∷ l) r (x ∷ ρ)
    pair : ∀ {x y l r r' ρ} → Del y r r' → Matching l r' ρ → Matching (x ∷ l) r ρ

  -- A matching together with its residual.
  Packed : List α → List α → Set a
  Packed l r = Σ (List α) (Matching l r)

  skipP : ∀ x {l r} → Packed l r → Packed (x ∷ l) r
  skipP x (ρ , M) = x ∷ ρ , skip M

  pairP : ∀ x {l r} (p : Pick r) → Packed l (Pick.rest p) → Packed (x ∷ l) r
  pairP x p (ρ , M) = ρ , pair (Pick.del p) M

  -- All matchings: the head of l is skipped, or paired with each deletable field of r.
  matchings : (l r : List α) → List (Packed l r)
  matchings []      r = (r , nil) ∷ []
  matchings (x ∷ l) r = map (skipP x) (matchings l r)
                        ++ concatMap (λ p → map (pairP x p) (matchings l (Pick.rest p))) (dels r)

  ----------------------------------------------------------------
  -- The enumeration is complete: every matching occurs in `matchings`.

  dels-complete : ∀ {y r r'} (d : Del y r r') → pick y r' d ∈ dels r
  dels-complete here      = here P.refl
  dels-complete (there d) = there (∈-map⁺ (liftPick _) (dels-complete d))

  matchings-complete : ∀ {l r ρ} (M : Matching l r ρ) → (ρ , M) ∈ matchings l r
  matchings-complete nil      = here P.refl
  matchings-complete (skip {x} M) = ∈-++⁺ˡ (∈-map⁺ (skipP x) (matchings-complete M))
  matchings-complete (pair {x} {y} {l} {r} {r'} d M) =
    ∈-++⁺ʳ _ (∈-concatMap⁺ (λ p → map (pairP x p) (matchings l (Pick.rest p))) (Any.map (λ { P.refl → ∈-map⁺ (pairP x (pick y r' d)) (matchings-complete M) })
                                     (dels-complete d)))

------------------------------------------------------------------------
-- Normal products and the one-annihilator identity

module Algebra {c ℓ d m} (K : CommutativeRing c ℓ) (E : Ring d m)
               (S : CentralEmbedding K E) where
  private module K = CommutativeRing K
  open Ring E
  open CentralEmbedding S
  open import Algebra.Properties.Ring E using (-‿distribˡ-*; -‿distribʳ-*; -‿involutive; -0#≈0#)
  open import Algebra.Properties.Group +-group using (inverseˡ-unique)
  import Algebra.Properties.Ring K.ring as KR
  import Algebra.NoncommutativeSolver E as NS
  import Algebra.Properties.CommutativeSemigroup as CS
  open import Algebra.Properties.AbelianGroup +-abelianGroup using (⁻¹-∙-comm)
  private module CSE = CS +-commutativeSemigroup

  -- (-1)^n
  sp : ℕ → K.Carrier
  sp zero    = K.1#
  sp (suc n) = K.- sp n

  sp-sp : ∀ n → sp n K.* sp n K.≈ K.1#
  sp-sp zero    = K.*-identityˡ K.1#
  sp-sp (suc n) = begin
    (K.- sp n) K.* (K.- sp n) ≈⟨ K.sym (KR.-‿distribˡ-* (sp n) (K.- sp n)) ⟩
    K.- (sp n K.* (K.- sp n)) ≈⟨ K.-‿cong (K.sym (KR.-‿distribʳ-* (sp n) (sp n))) ⟩
    K.- (K.- (sp n K.* sp n)) ≈⟨ KR.-‿involutive _ ⟩
    sp n K.* sp n             ≈⟨ sp-sp n ⟩
    K.1#                      ∎
    where open import Relation.Binary.Reasoning.Setoid K.setoid

  neg-neg-* : ∀ a b → (K.- a) K.* (K.- b) K.≈ a K.* b
  neg-neg-* a b = begin
      (K.- a) K.* (K.- b)  ≈⟨ K.sym (KR.-‿distribˡ-* a (K.- b)) ⟩
      K.- (a K.* (K.- b))  ≈⟨ K.-‿cong (K.sym (KR.-‿distribʳ-* a b)) ⟩
      K.- (K.- (a K.* b))  ≈⟨ KR.-‿involutive _ ⟩
      a K.* b              ∎
    where open import Relation.Binary.Reasoning.Setoid K.setoid

  -- ((-g)κ) s' = s (g κ) when s = -s'.
  sign-swap : ∀ g κ' s s' → s K.≈ K.- s' → ((K.- g) K.* κ') K.* s' K.≈ s K.* (g K.* κ')
  sign-swap g κ' s s' e = begin
      ((K.- g) K.* κ') K.* s'  ≈⟨ K.*-cong (K.sym (KR.-‿distribˡ-* g κ')) K.refl ⟩
      (K.- (g K.* κ')) K.* s'  ≈⟨ K.sym (KR.-‿distribˡ-* (g K.* κ') s') ⟩
      K.- ((g K.* κ') K.* s')  ≈⟨ KR.-‿distribʳ-* (g K.* κ') s' ⟩
      (g K.* κ') K.* (K.- s')  ≈⟨ K.*-cong K.refl (K.sym e) ⟩
      (g K.* κ') K.* s         ≈⟨ K.*-comm _ s ⟩
      s K.* (g K.* κ')         ∎
    where open import Relation.Binary.Reasoning.Setoid K.setoid

  open import Relation.Binary.Reasoning.Setoid setoid

  infixr 8 _•_
  _•_ : K.Carrier → Carrier → Carrier
  s • e = ι s * e

  •-cong : ∀ {s t e f} → s K.≈ t → e ≈ f → s • e ≈ t • f
  •-cong st ef = *-cong (ι-cong st) ef

  •-+ˡ : ∀ s t e → (s K.+ t) • e ≈ s • e + t • e
  •-+ˡ s t e = trans (*-congʳ (ι-+ s t)) (distribʳ e (ι s) (ι t))

  •-+ʳ : ∀ s e f → s • (e + f) ≈ s • e + s • f
  •-+ʳ s e f = distribˡ (ι s) e f

  •-* : ∀ s t e → (s K.* t) • e ≈ s • (t • e)
  •-* s t e = trans (*-congʳ (ι-* s t)) (*-assoc (ι s) (ι t) e)

  1-• : ∀ e → K.1# • e ≈ e
  1-• e = trans (*-congʳ ι-1) (*-identityˡ e)

  0-• : ∀ e → K.0# • e ≈ 0#
  0-• e = trans (*-congʳ ι-0) (zeroˡ e)

  ι-neg : ∀ s → ι (K.- s) ≈ - ι s
  ι-neg s = inverseˡ-unique (ι (K.- s)) (ι s)
              (trans (sym (ι-+ (K.- s) s)) (trans (ι-cong (K.-‿inverseˡ s)) ι-0))

  neg-• : ∀ s e → (K.- s) • e ≈ - (s • e)
  neg-• s e = trans (*-congʳ (ι-neg s)) (sym (-‿distribˡ-* (ι s) e))

  •-neg : ∀ s e → s • (- e) ≈ - (s • e)
  •-neg s e = sym (-‿distribʳ-* (ι s) e)

  *-• : ∀ e s f → e * (s • f) ≈ s • (e * f)
  *-• e s f = trans (sym (*-assoc e (ι s) f))
              (trans (*-congʳ (sym (central s e))) (*-assoc (ι s) e f))

  •-*ʳ : ∀ s e f → (s • e) * f ≈ s • (e * f)
  •-*ʳ s e f = *-assoc (ι s) e f

  ------------------------------------------------------------------
  -- Finite sums over lists

  sumBy : ∀ {a} {X : Set a} → (X → Carrier) → List X → Carrier
  sumBy f []       = 0#
  sumBy f (x ∷ xs) = f x + sumBy f xs

  module _ {a} {X : Set a} where

    sumBy-fold : ∀ (f : X → Carrier) → IsFoldMap +-monoid f (sumBy f)
    sumBy-fold f = rules refl (λ _ _ → refl)

    -- The image under an additive map.
    sumBy-hom : ∀ (φ : Carrier → Carrier) → (∀ {x y} → x ≈ y → φ x ≈ φ y) → φ 0# ≈ 0# →
      (∀ x y → φ (x + y) ≈ φ x + φ y) → ∀ (f : X → Carrier) xs → sumBy (λ x → φ (f x)) xs ≈ φ (sumBy f xs)
    sumBy-hom φ φ-cong φ-0 φ-+ f = FoldMap.Laws.unique +-monoid (sumBy-fold (λ x → φ (f x)))
      (FoldMap.hom +-monoid +-monoid (sumBy-fold f) record
        { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = φ-cong } ; homo = φ-+ } ; ε-homo = φ-0 })

    sumBy-cong : ∀ {f g : X → Carrier} → (∀ x → f x ≈ g x) → ∀ xs → sumBy f xs ≈ sumBy g xs
    sumBy-cong {f} {g} h xs = FoldMap.Laws.cong +-monoid (sumBy-fold f) (sumBy-fold g) (All.universal h xs)

    sumBy-+ : ∀ (f g : X → Carrier) xs → sumBy (λ x → f x + g x) xs ≈ sumBy f xs + sumBy g xs
    sumBy-+ f g []       = sym (+-identityˡ 0#)
    sumBy-+ f g (x ∷ xs) = trans (+-congˡ (sumBy-+ f g xs)) (CSE.interchange (f x) (g x) (sumBy f xs) (sumBy g xs))

    sumBy-++ : ∀ (f : X → Carrier) xs ys → sumBy f (xs ++ ys) ≈ sumBy f xs + sumBy f ys
    sumBy-++ f = FoldMap.Laws.++-homo +-monoid (sumBy-fold f)

    sumBy-neg : ∀ (f : X → Carrier) xs → sumBy (λ x → - f x) xs ≈ - sumBy f xs
    sumBy-neg = sumBy-hom -_ -‿cong -0#≈0# (λ x y → sym (⁻¹-∙-comm x y))

    sumBy-• : ∀ s (f : X → Carrier) xs → sumBy (λ x → s • f x) xs ≈ s • sumBy f xs
    sumBy-• s = sumBy-hom (s •_) *-congˡ (zeroʳ (ι s)) (•-+ʳ s)

    sumBy-*ˡ : ∀ e (f : X → Carrier) xs → sumBy (λ x → e * f x) xs ≈ e * sumBy f xs
    sumBy-*ˡ e = sumBy-hom (e *_) *-congˡ (zeroʳ e) (distribˡ e)

    sumBy-*ʳ : ∀ e (f : X → Carrier) xs → sumBy (λ x → f x * e) xs ≈ sumBy f xs * e
    sumBy-*ʳ e = sumBy-hom (_* e) *-congʳ (zeroˡ e) (distribʳ e)

  module _ {a b} {X : Set a} {Y : Set b} where

    sumBy-map : ∀ (f : Y → Carrier) (g : X → Y) xs → sumBy f (map g xs) ≡ sumBy (λ x → f (g x)) xs
    sumBy-map f g []       = P.refl
    sumBy-map f g (x ∷ xs) = P.cong (f (g x) +_) (sumBy-map f g xs)

    sumBy-concatMap : ∀ (f : Y → Carrier) (g : X → List Y) xs →
                      sumBy f (concatMap g xs) ≈ sumBy (λ x → sumBy f (g x)) xs
    sumBy-concatMap f g []       = refl
    sumBy-concatMap f g (x ∷ xs) = trans (sumBy-++ f (g x) (concatMap g xs)) (+-congˡ (sumBy-concatMap f g xs))

  ------------------------------------------------------------------
  -- Normal products

  module Fields {a} {α : Set a} (C A : α → Carrier) where

    open Deletion {a} {α}

    normal : List α → Carrier
    normal []      = 1#
    normal (f ∷ r) = C f * normal r + sp (length r) • (normal r * A f)

    -- Sign (-1)^j of a deletion at position j.
    sgnΔ : ∀ {y r r'} → Del y r r' → K.Carrier
    sgnΔ here      = K.1#
    sgnΔ (there d) = K.- sgnΔ d

    sp-del : ∀ {y r r'} → Del y r r' → sp (length r) K.≈ K.- sp (length r')
    sp-del d = K.reflexive (P.cong sp (length-del d))

    -- Σ_j (-1)^j κ x r[j] • normal (r minus r[j]).
    term : (α → α → K.Carrier) → α → ∀ {r} → Pick r → Carrier
    term κ x (pick y r' d) = (sgnΔ d K.* κ x y) • normal r'

    contr : (α → α → K.Carrier) → α → List α → Carrier
    contr κ x r = sumBy (term κ x) (dels r)

    module Contraction (κ : α → α → K.Carrier)
        (hac : ∀ x y → A x * C y + C y * A x ≈ κ x y • 1#)
        (haa : ∀ x y → A x * A y + A y * A x ≈ 0#) where

      sub : ∀ {p q r} → p + q ≈ r → p ≈ r + - q
      sub {p} {q} {r} e = begin
        p            ≈⟨ sym (+-identityʳ p) ⟩
        p + 0#       ≈⟨ +-congˡ (sym (-‿inverseʳ q)) ⟩
        p + (q + - q) ≈⟨ sym (+-assoc p q (- q)) ⟩
        (p + q) + - q ≈⟨ +-congʳ e ⟩
        r + - q      ∎

      hc' : ∀ x y → A x * C y ≈ κ x y • 1# + - (C y * A x)
      hc' x y = sub (hac x y)

      ha' : ∀ x y → A x * A y ≈ - (A y * A x)
      ha' x y = trans (sub (haa x y)) (trans (+-congʳ refl) (+-identityˡ _))

      term-there : ∀ f x {y r r'} (d : Del y r r') →
        ((K.- sgnΔ d) K.* κ x y) • normal (f ∷ r')
          ≈ - (C f * ((sgnΔ d K.* κ x y) • normal r'))
            + sp (length r) • (((sgnΔ d K.* κ x y) • normal r') * A f)
      term-there f x {y} {r} {r'} d = begin
        u • (C f * normal r' + sp (length r') • (normal r' * A f))
          ≈⟨ •-+ʳ u _ _ ⟩
        u • (C f * normal r') + u • (sp (length r') • (normal r' * A f))
          ≈⟨ +-cong e1 e2 ⟩
        - (C f * (g • normal r')) + sp (length r) • ((g • normal r') * A f) ∎
        where
          g = sgnΔ d K.* κ x y
          u = (K.- sgnΔ d) K.* κ x y
          e1 : u • (C f * normal r') ≈ - (C f * (g • normal r'))
          e1 = begin
            u • (C f * normal r')           ≈⟨ •-cong (K.sym (KR.-‿distribˡ-* (sgnΔ d) (κ x y))) refl ⟩
            (K.- g) • (C f * normal r')     ≈⟨ neg-• g _ ⟩
            - (g • (C f * normal r'))       ≈⟨ -‿cong (sym (*-• (C f) g (normal r'))) ⟩
            - (C f * (g • normal r'))       ∎
          e2 : u • (sp (length r') • (normal r' * A f)) ≈ sp (length r) • ((g • normal r') * A f)
          e2 = begin
            u • (sp (length r') • (normal r' * A f))     ≈⟨ sym (•-* u (sp (length r')) _) ⟩
            (u K.* sp (length r')) • (normal r' * A f)   ≈⟨ •-cong (sign-swap (sgnΔ d) (κ x y) (sp (length r)) (sp (length r')) (sp-del d)) refl ⟩
            (sp (length r) K.* g) • (normal r' * A f)    ≈⟨ •-* _ g _ ⟩
            sp (length r) • (g • (normal r' * A f))      ≈⟨ •-cong K.refl (sym (•-*ʳ g (normal r') (A f))) ⟩
            sp (length r) • ((g • normal r') * A f)      ∎

      term-lift : ∀ f x {r} (p : Pick r) → term κ x (liftPick f p)
        ≈ - (C f * term κ x p) + sp (length r) • (term κ x p * A f)
      term-lift f x (pick y r' d) = term-there f x d

      contr-cons : ∀ f x r → contr κ x (f ∷ r)
        ≈ (κ x f • normal r + - (C f * contr κ x r)) + sp (length r) • (contr κ x r * A f)
      contr-cons f x r = begin
        term κ x (pick f r here) + sumBy (term κ x) (map (liftPick f) (dels r))
          ≈⟨ +-cong (•-cong (K.*-identityˡ _) refl) (reflexive (sumBy-map (term κ x) (liftPick f) (dels r))) ⟩
        κ x f • normal r + sumBy (λ p → term κ x (liftPick f p)) (dels r)
          ≈⟨ +-congˡ (sumBy-cong (term-lift f x) (dels r)) ⟩
        κ x f • normal r + sumBy (λ p → - (C f * term κ x p) + sp (length r) • (term κ x p * A f)) (dels r)
          ≈⟨ +-congˡ (sumBy-+ (λ p → - (C f * term κ x p)) (λ p → sp (length r) • (term κ x p * A f)) (dels r)) ⟩
        κ x f • normal r + (sumBy (λ p → - (C f * term κ x p)) (dels r) + sumBy (λ p → sp (length r) • (term κ x p * A f)) (dels r))
          ≈⟨ +-congˡ (+-cong (sumBy-neg (λ p → C f * term κ x p) (dels r))
                             (sumBy-• (sp (length r)) (λ p → term κ x p * A f) (dels r))) ⟩
        κ x f • normal r + (- sumBy (λ p → C f * term κ x p) (dels r) + sp (length r) • sumBy (λ p → term κ x p * A f) (dels r))
          ≈⟨ +-congˡ (+-cong (-‿cong (sumBy-*ˡ (C f) (term κ x) (dels r)))
                             (•-cong K.refl (sumBy-*ʳ (A f) (term κ x) (dels r)))) ⟩
        κ x f • normal r + (- (C f * contr κ x r) + sp (length r) • (contr κ x r * A f))
          ≈⟨ sym (+-assoc _ _ _) ⟩
        (κ x f • normal r + - (C f * contr κ x r)) + sp (length r) • (contr κ x r * A f) ∎

      -- Pure additive rearrangement used in the inductive step.
      rearrange : ∀ X1 X2 Y Z W →
        (X1 + - (X2 + Y)) + (- Z + W) ≈ (- X2 + - Z) + ((X1 + - Y) + W)
      rearrange X1 X2 Y Z W = NS.solve ρ
          ((var F.zero ⊕ ⊝ (var (F.suc F.zero) ⊕ var (F.suc (F.suc F.zero)))) ⊕ (⊝ var (F.suc (F.suc (F.suc F.zero))) ⊕ var (F.suc (F.suc (F.suc (F.suc F.zero))))))
          (((⊝ var (F.suc F.zero)) ⊕ (⊝ var (F.suc (F.suc (F.suc F.zero))))) ⊕ ((var F.zero ⊕ ⊝ var (F.suc (F.suc F.zero))) ⊕ var (F.suc (F.suc (F.suc (F.suc F.zero))))))
          _
        where
          open NS using (Expr; var; _⊕_; ⊝_)
          ρ : F.Fin 5 → Carrier
          ρ F.zero = X1
          ρ (F.suc F.zero) = X2
          ρ (F.suc (F.suc F.zero)) = Y
          ρ (F.suc (F.suc (F.suc F.zero))) = Z
          ρ (F.suc (F.suc (F.suc (F.suc F.zero)))) = W

      -- The one-annihilator Wick identity.
      ann-mul-normal : ∀ x r →
        A x * normal r ≈ sp (length r) • (normal r * A x) + contr κ x r
      ann-mul-normal x [] =
        trans (*-identityʳ _)
          (sym (trans (+-identityʳ _) (trans (1-• _) (*-identityˡ _))))
      ann-mul-normal x (f ∷ r) = begin
        A x * (C f * n + s • (n * A f))
          ≈⟨ distribˡ _ _ _ ⟩
        A x * (C f * n) + A x * (s • (n * A f))
          ≈⟨ +-cong t1 t2 ⟩
        (κ x f • n + - (s • (C f * (n * A x)) + C f * Γ)) + (- ((n * A f) * A x) + s • (Γ * A f))
          ≈⟨ rearrange (κ x f • n) (s • (C f * (n * A x))) (C f * Γ) ((n * A f) * A x) (s • (Γ * A f)) ⟩
        (- (s • (C f * (n * A x))) + - ((n * A f) * A x)) + ((κ x f • n + - (C f * Γ)) + s • (Γ * A f))
          ≈⟨ +-cong (sym t3) (sym (contr-cons f x r)) ⟩
        (K.- s) • ((C f * n + s • (n * A f)) * A x) + contr κ x (f ∷ r) ∎
        where
          n = normal r
          s = sp (length r)
          Γ = contr κ x r
          ih : A x * n ≈ s • (n * A x) + Γ
          ih = ann-mul-normal x r

          t1 : A x * (C f * n) ≈ κ x f • n + - (s • (C f * (n * A x)) + C f * Γ)
          t1 = begin
            A x * (C f * n)                          ≈⟨ sym (*-assoc _ _ _) ⟩
            (A x * C f) * n                          ≈⟨ *-congʳ (hc' x f) ⟩
            (κ x f • 1# + - (C f * A x)) * n         ≈⟨ distribʳ n _ _ ⟩
            (κ x f • 1#) * n + (- (C f * A x)) * n   ≈⟨ +-cong (trans (•-*ʳ _ _ _) (•-cong K.refl (*-identityˡ n)))
                                                               (sym (-‿distribˡ-* (C f * A x) n)) ⟩
            κ x f • n + - ((C f * A x) * n)          ≈⟨ +-congˡ (-‿cong (*-assoc _ _ _)) ⟩
            κ x f • n + - (C f * (A x * n))          ≈⟨ +-congˡ (-‿cong (*-congˡ ih)) ⟩
            κ x f • n + - (C f * (s • (n * A x) + Γ)) ≈⟨ +-congˡ (-‿cong (distribˡ _ _ _)) ⟩
            κ x f • n + - (C f * (s • (n * A x)) + C f * Γ)
                                                     ≈⟨ +-congˡ (-‿cong (+-congʳ (*-• _ s _))) ⟩
            κ x f • n + - (s • (C f * (n * A x)) + C f * Γ) ∎

          t2z : (n * A x) * A f ≈ - ((n * A f) * A x)
          t2z = begin
            (n * A x) * A f      ≈⟨ *-assoc _ _ _ ⟩
            n * (A x * A f)      ≈⟨ *-congˡ (ha' x f) ⟩
            n * - (A f * A x)    ≈⟨ sym (-‿distribʳ-* _ _) ⟩
            - (n * (A f * A x))  ≈⟨ -‿cong (sym (*-assoc _ _ _)) ⟩
            - ((n * A f) * A x)  ∎

          t2 : A x * (s • (n * A f)) ≈ - ((n * A f) * A x) + s • (Γ * A f)
          t2 = begin
            A x * (s • (n * A f))                       ≈⟨ *-• _ s _ ⟩
            s • (A x * (n * A f))                       ≈⟨ •-cong K.refl (sym (*-assoc _ _ _)) ⟩
            s • ((A x * n) * A f)                       ≈⟨ •-cong K.refl (*-congʳ ih) ⟩
            s • ((s • (n * A x) + Γ) * A f)             ≈⟨ •-cong K.refl (distribʳ _ _ _) ⟩
            s • ((s • (n * A x)) * A f + Γ * A f)       ≈⟨ •-cong K.refl (+-congʳ (•-*ʳ s _ _)) ⟩
            s • (s • ((n * A x) * A f) + Γ * A f)       ≈⟨ •-+ʳ s _ _ ⟩
            s • (s • ((n * A x) * A f)) + s • (Γ * A f) ≈⟨ +-congʳ (sym (•-* s s _)) ⟩
            (s K.* s) • ((n * A x) * A f) + s • (Γ * A f) ≈⟨ +-congʳ (•-cong (sp-sp (length r)) refl) ⟩
            K.1# • ((n * A x) * A f) + s • (Γ * A f)   ≈⟨ +-congʳ (1-• _) ⟩
            (n * A x) * A f + s • (Γ * A f)             ≈⟨ +-congʳ t2z ⟩
            - ((n * A f) * A x) + s • (Γ * A f)         ∎

          t3 : (K.- s) • ((C f * n + s • (n * A f)) * A x)
               ≈ - (s • (C f * (n * A x))) + - ((n * A f) * A x)
          t3 = begin
            (K.- s) • ((C f * n + s • (n * A f)) * A x)       ≈⟨ neg-• s _ ⟩
            - (s • ((C f * n + s • (n * A f)) * A x))         ≈⟨ -‿cong (•-cong K.refl (distribʳ _ _ _)) ⟩
            - (s • ((C f * n) * A x + (s • (n * A f)) * A x)) ≈⟨ -‿cong (•-cong K.refl (+-cong (*-assoc _ _ _) (•-*ʳ s _ _))) ⟩
            - (s • (C f * (n * A x) + s • ((n * A f) * A x))) ≈⟨ -‿cong (•-+ʳ s _ _) ⟩
            - (s • (C f * (n * A x)) + s • (s • ((n * A f) * A x)))
                                                              ≈⟨ -‿cong (+-congˡ (trans (sym (•-* s s _)) (trans (•-cong (sp-sp (length r)) refl) (1-• _)))) ⟩
            - (s • (C f * (n * A x)) + (n * A f) * A x)       ≈⟨ sym (⁻¹-∙-comm _ _) ⟩
            - (s • (C f * (n * A x))) + - ((n * A f) * A x)   ∎

      ------------------------------------------------------------------
      -- Wick expansion of a product of two normal products

      -- κ-weight of a matching: each pair (x, y) contributes (-1)^|l| (-1)^j κ x y,
      -- where j is the position of y in the remaining right word.
      weight : ∀ {l r ρ} → Matching l r ρ → K.Carrier
      weight nil = K.1#
      weight (skip M) = weight M
      weight (pair {x} {y} {l} d M) = (sp (length l) K.* (sgnΔ d K.* κ x y)) K.* weight M

      -- Σ over all matchings M of weight M • H (residual M).
      Tm : (List α → Carrier) → ∀ {l r} → Packed l r → Carrier
      Tm H (ρ , M) = weight M • H ρ

      wickSum : (List α → Carrier) → List α → List α → Carrier
      wickSum H l r = sumBy (Tm H) (matchings l r)

      -- Parity of the residual: (-1)^|ρ| = (-1)^|l| (-1)^|r|.
      residual-sign : ∀ {l r ρ} → Matching l r ρ → sp (length ρ) K.≈ sp (length l) K.* sp (length r)
      residual-sign nil = K.sym (K.*-identityˡ _)
      residual-sign (skip M) = K.trans (K.-‿cong (residual-sign M)) (KR.-‿distribˡ-* _ _)
      residual-sign {x ∷ l} {r} (pair {y = y} {r' = r'} d M) =
        K.trans (residual-sign M)
          (K.trans (K.sym (neg-neg-* _ _)) (K.*-cong K.refl (K.sym (sp-del d))))

      wickSum-cons : ∀ H x l r → wickSum H (x ∷ l) r
        ≈ wickSum (λ ρ → H (x ∷ ρ)) l r
          + sumBy (λ p → (sp (length l) K.* (sgnΔ (Pick.del p) K.* κ x (Pick.y p))) • wickSum H l (Pick.rest p)) (dels r)
      wickSum-cons H x l r = begin
        sumBy (Tm H) (map (skipP x) (matchings l r) ++ concatMap g (dels r))
          ≈⟨ sumBy-++ (Tm H {x ∷ l} {r}) (map (skipP x) (matchings l r)) (concatMap g (dels r)) ⟩
        sumBy (Tm H) (map (skipP x) (matchings l r)) + sumBy (Tm H) (concatMap g (dels r))
          ≈⟨ +-cong (reflexive (sumBy-map (Tm H) (skipP x) (matchings l r))) (sumBy-concatMap (Tm H) g (dels r)) ⟩
        wickSum (λ ρ → H (x ∷ ρ)) l r + sumBy (λ p → sumBy (Tm H) (g p)) (dels r)
          ≈⟨ +-congˡ (sumBy-cong inner (dels r)) ⟩
        wickSum (λ ρ → H (x ∷ ρ)) l r + sumBy (λ p → (sp (length l) K.* (sgnΔ (Pick.del p) K.* κ x (Pick.y p))) • wickSum H l (Pick.rest p)) (dels r) ∎
        where
          g : Pick r → List (Packed (x ∷ l) r)
          g p = map (pairP x p) (matchings l (Pick.rest p))
          inner : ∀ p → sumBy (Tm H) (g p)
            ≈ (sp (length l) K.* (sgnΔ (Pick.del p) K.* κ x (Pick.y p))) • wickSum H l (Pick.rest p)
          inner p = trans (reflexive (sumBy-map (Tm H) (pairP x p) (matchings l (Pick.rest p))))
            (trans (sumBy-cong (λ e → •-* _ _ _) (matchings l (Pick.rest p)))
                   (sumBy-• _ (Tm H) (matchings l (Pick.rest p))))

      -- Prepending a field to the residual: per matching.
      lift-term : ∀ x {l r} (e : Packed l r) →
        Tm (λ ρ → normal (x ∷ ρ)) e
          ≈ C x * Tm normal e + (sp (length l) K.* sp (length r)) • (Tm normal e * A x)
      lift-term x {l} {r} (ρ , M) = begin
        w • (C x * normal ρ + sp (length ρ) • (normal ρ * A x))
          ≈⟨ •-+ʳ w _ _ ⟩
        w • (C x * normal ρ) + w • (sp (length ρ) • (normal ρ * A x))
          ≈⟨ +-cong (sym (*-• _ w _)) (sym (•-* w _ _)) ⟩
        C x * (w • normal ρ) + (w K.* sp (length ρ)) • (normal ρ * A x)
          ≈⟨ +-congˡ (•-cong (K.trans (K.*-cong K.refl (residual-sign M)) (K.*-comm _ _)) refl) ⟩
        C x * (w • normal ρ) + ((sp (length l) K.* sp (length r)) K.* w) • (normal ρ * A x)
          ≈⟨ +-congˡ (trans (•-* _ w _) (•-cong K.refl (sym (•-*ʳ w _ _)))) ⟩
        C x * (w • normal ρ) + (sp (length l) K.* sp (length r)) • ((w • normal ρ) * A x) ∎
        where w = weight M

      wickSum-lift : ∀ x l r →
        wickSum (λ ρ → normal (x ∷ ρ)) l r
          ≈ C x * wickSum normal l r + (sp (length l) K.* sp (length r)) • (wickSum normal l r * A x)
      wickSum-lift x l r = begin
        sumBy (Tm (λ ρ → normal (x ∷ ρ))) (matchings l r)
          ≈⟨ sumBy-cong (lift-term x) (matchings l r) ⟩
        sumBy (λ e → C x * Tm normal e + k • (Tm normal e * A x)) (matchings l r)
          ≈⟨ sumBy-+ (λ e → C x * Tm normal e) (λ e → k • (Tm normal e * A x)) (matchings l r) ⟩
        sumBy (λ e → C x * Tm normal e) (matchings l r) + sumBy (λ e → k • (Tm normal e * A x)) (matchings l r)
          ≈⟨ +-cong (sumBy-*ˡ (C x) (Tm normal) (matchings l r))
                    (trans (sumBy-• k (λ e → Tm normal e * A x) (matchings l r))
                           (•-cong K.refl (sumBy-*ʳ (A x) (Tm normal) (matchings l r)))) ⟩
        C x * wickSum normal l r + k • (wickSum normal l r * A x) ∎
        where k = sp (length l) K.* sp (length r)

      -- Normal products against the contraction sum, given the expansion for
      -- every right word.
      mul-contr : ∀ x l r → (∀ r' → normal l * normal r' ≈ wickSum normal l r') →
        normal l * contr κ x r
          ≈ sumBy (λ p → (sgnΔ (Pick.del p) K.* κ x (Pick.y p)) • wickSum normal l (Pick.rest p)) (dels r)
      mul-contr x l r ih = trans (sym (sumBy-*ˡ (normal l) (term κ x) (dels r)))
        (sumBy-cong (λ { (pick y r' d) → trans (*-• _ _ _) (•-cong K.refl (ih r')) }) (dels r))

      -- Wick's theorem: the product of two normal products is the sum over all
      -- partial matchings of the κ-weight times the normal product of the residual.
      normal-mul-normal : ∀ l r → normal l * normal r ≈ wickSum normal l r
      normal-mul-normal [] r = trans (*-identityˡ _) (trans (sym (1-• _)) (sym (+-identityʳ _)))
      normal-mul-normal (x ∷ l) r = begin
        (C x * Nl + sl • (Nl * A x)) * Nr
          ≈⟨ distribʳ _ _ _ ⟩
        (C x * Nl) * Nr + (sl • (Nl * A x)) * Nr
          ≈⟨ +-cong (*-assoc _ _ _) (trans (•-*ʳ sl _ _) (•-cong K.refl (*-assoc _ _ _))) ⟩
        C x * (Nl * Nr) + sl • (Nl * (A x * Nr))
          ≈⟨ +-cong (*-congˡ (normal-mul-normal l r)) (•-cong K.refl (*-congˡ (ann-mul-normal x r))) ⟩
        C x * W + sl • (Nl * (sr • (Nr * A x) + Γ))
          ≈⟨ +-congˡ (•-cong K.refl (trans (distribˡ _ _ _) (+-cong mid (mul-contr x l r (normal-mul-normal l))))) ⟩
        C x * W + sl • (sr • (W * A x) + Σp (λ q → g q • Wp q))
          ≈⟨ +-congˡ (trans (•-+ʳ sl _ _) (+-cong (sym (•-* sl sr _)) (trans (sym (sumBy-• sl (λ q → g q • Wp q) (dels r))) (sumBy-cong (λ q → sym (•-* sl (g q) _)) (dels r))))) ⟩
        C x * W + ((sl K.* sr) • (W * A x) + Σp (λ q → (sl K.* g q) • Wp q))
          ≈⟨ sym (+-assoc _ _ _) ⟩
        (C x * W + (sl K.* sr) • (W * A x)) + Σp (λ q → (sl K.* g q) • Wp q)
          ≈⟨ +-cong (sym (wickSum-lift x l r)) refl ⟩
        wickSum (λ ρ → normal (x ∷ ρ)) l r + Σp (λ q → (sl K.* g q) • Wp q)
          ≈⟨ sym (wickSum-cons normal x l r) ⟩
        wickSum normal (x ∷ l) r ∎
        where
          Nl = normal l
          Nr = normal r
          sl = sp (length l)
          sr = sp (length r)
          W = wickSum normal l r
          Γ = contr κ x r
          g : Pick r → K.Carrier
          g q = sgnΔ (Pick.del q) K.* κ x (Pick.y q)
          Wp : Pick r → Carrier
          Wp q = wickSum normal l (Pick.rest q)
          Σp : (Pick r → Carrier) → Carrier
          Σp f = sumBy f (dels r)
          mid : Nl * (sr • (Nr * A x)) ≈ sr • (W * A x)
          mid = trans (*-• _ sr _) (•-cong K.refl (trans (sym (*-assoc _ _ _)) (*-congʳ (normal-mul-normal l r))))
