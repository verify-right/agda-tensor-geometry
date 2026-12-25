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
-- Stage 1 (this file, `ann-mul-normal`): commuting one annihilator through a
-- normal product,
--   A x * normal r = (-1)^|r| • (normal r * A x) + Σ_{j} (-1)^j κ x r[j] • normal (r minus r[j]).
-- The sum runs over `dels r`, the list of all ways to delete one field of r;
-- the position j is recorded by the deletion witness `Del`, with sign `sgnΔ`.
--
-- Source: Lean `OAI.LinearAlgebra.SpectralBooks.Fermion.normal` and
-- `Fermion.ann_mul_normal` in openai_math
-- `lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickFields.lean`
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickFields.lean).
-- Differences: Lean sums over `j : Fin r.length` with `r.eraseIdx j`; here the
-- finite sum is a fold over the explicit list `dels r` of deletion witnesses
-- (relational `eraseIdx`, as in `Arithmetic.MatchingWeight.Del`, but for
-- arbitrary labels). Equality is the setoid equality of E; no choice is used.
module Algebra.Wick where

open import Algebra.Bundles using (CommutativeRing; Ring)
open import Level using (Level; _⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; length)
open import Data.Product.Base using (_×_; _,_)
import Data.Fin.Base as F
open import Relation.Binary.PropositionalEquality as P using (_≡_)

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

    sumBy-cong : ∀ {f g : X → Carrier} → (∀ x → f x ≈ g x) → ∀ xs → sumBy f xs ≈ sumBy g xs
    sumBy-cong h []       = refl
    sumBy-cong h (x ∷ xs) = +-cong (h x) (sumBy-cong h xs)

    sumBy-+ : ∀ (f g : X → Carrier) xs → sumBy (λ x → f x + g x) xs ≈ sumBy f xs + sumBy g xs
    sumBy-+ f g []       = sym (+-identityˡ 0#)
    sumBy-+ f g (x ∷ xs) = trans (+-congˡ (sumBy-+ f g xs)) (CSE.interchange (f x) (g x) (sumBy f xs) (sumBy g xs))

    sumBy-++ : ∀ (f : X → Carrier) xs ys → sumBy f (xs ++ ys) ≈ sumBy f xs + sumBy f ys
    sumBy-++ f []       ys = sym (+-identityˡ _)
    sumBy-++ f (x ∷ xs) ys = trans (+-congˡ (sumBy-++ f xs ys)) (sym (+-assoc (f x) _ _))

    sumBy-neg : ∀ (f : X → Carrier) xs → sumBy (λ x → - f x) xs ≈ - sumBy f xs
    sumBy-neg f []       = sym -0#≈0#
    sumBy-neg f (x ∷ xs) = trans (+-congˡ (sumBy-neg f xs)) (⁻¹-∙-comm (f x) (sumBy f xs))

    sumBy-• : ∀ s (f : X → Carrier) xs → sumBy (λ x → s • f x) xs ≈ s • sumBy f xs
    sumBy-• s f []       = sym (zeroʳ (ι s))
    sumBy-• s f (x ∷ xs) = trans (+-congˡ (sumBy-• s f xs)) (sym (•-+ʳ s (f x) _))

    sumBy-*ˡ : ∀ e (f : X → Carrier) xs → sumBy (λ x → e * f x) xs ≈ e * sumBy f xs
    sumBy-*ˡ e f []       = sym (zeroʳ e)
    sumBy-*ˡ e f (x ∷ xs) = trans (+-congˡ (sumBy-*ˡ e f xs)) (sym (distribˡ e (f x) _))

    sumBy-*ʳ : ∀ e (f : X → Carrier) xs → sumBy (λ x → f x * e) xs ≈ sumBy f xs * e
    sumBy-*ʳ e f []       = sym (zeroˡ e)
    sumBy-*ʳ e f (x ∷ xs) = trans (+-congˡ (sumBy-*ʳ e f xs)) (sym (distribʳ e (f x) _))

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
