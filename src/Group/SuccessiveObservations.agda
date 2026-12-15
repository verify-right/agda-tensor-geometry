{-# OPTIONS --safe --without-K #-}
-- Successive observations: |im (f,g)| = |im f| · |g (ker f)| for homomorphisms f : G → H, g : G → K of finite groups.
--
-- Here im (f,g) ⊆ H × K is the image of x ↦ (f x, g x), and g(ker f) the image under g of the kernel of f.
-- Sizes are counted as sums of indicators of "has a preimage" over the finite codomain, so no kernel group,
-- quotient group or product setoid is built.
--
-- Proof. For h = f a in the image of f, right translation by a⁻¹ maps the pairs over h bijectively to the pairs
-- over ε:   (∃x. f x = h ∧ g x = k)  ⇔  (∃y. f y = ε ∧ g y = k·(g a)⁻¹),   y = x·a⁻¹, x = y·a.
-- Right translation k ↦ k·(g a)⁻¹ of K preserves sums (`Probability.Finite.Map.Injective.preserves`), so every
-- nonempty fibre of f contributes |g(ker f)|, and an empty fibre contributes 0. Neither commutativity nor
-- surjectivity is assumed.
-- Since every nonempty fibre of f has |ker f| elements (`Probability.FiniteGroupHomomorphism.fibre-image`),
-- |G| = |im f|·|ker f|, and the formula expresses |im (f,g)| through the image of ker f under g.
module Group.SuccessiveObservations where


open import Level using (Level; 0ℓ)
open import Algebra.Bundles using (Group)
import Algebra.Properties.Group as GroupProps
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Empty using (⊥; ⊥-elim)
import Relation.Nullary
import Relation.Nullary.Decidable
open import Relation.Nullary.Decidable using (does)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Setoid)
open import Function.Base using (_|>_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.Finite using (Finite; module Map; same-does; does-true; total-zero)
open import Probability.FixedWeight using (count; count-none)
open import Probability.ListTotals using (total-scale)

------------------------------------------------------------------------
-- Homomorphisms preserve the unit and inverses.

module HomFacts {ℓ ℓ′} (A : Group 0ℓ ℓ) (B : Group 0ℓ ℓ′) (u : Group.Carrier A → Group.Carrier B)
  (u-cong : ∀ {x y} → Group._≈_ A x y → Group._≈_ B (u x) (u y))
  (u-hom : ∀ x y → Group._≈_ B (u (Group._∙_ A x y)) (Group._∙_ B (u x) (u y))) where
  private
    module A = Group A
    module B = Group B
    module AP = GroupProps A
    module BP = GroupProps B
  open import Relation.Binary.Reasoning.Setoid B.setoid

  u-ε : u A.ε B.≈ B.ε
  u-ε = BP.∙-cancelˡ (u A.ε) (u A.ε) B.ε (begin
    u A.ε B.∙ u A.ε ≈⟨ B.sym (u-hom A.ε A.ε) ⟩
    u (A.ε A.∙ A.ε) ≈⟨ u-cong (A.identityˡ A.ε) ⟩
    u A.ε           ≈⟨ B.sym (B.identityʳ (u A.ε)) ⟩
    u A.ε B.∙ B.ε   ∎)

  u-inv : ∀ x → u (x A.⁻¹) B.≈ (u x) B.⁻¹
  u-inv x = BP.inverseˡ-unique (u (x A.⁻¹)) (u x) (begin
    u (x A.⁻¹) B.∙ u x ≈⟨ B.sym (u-hom (x A.⁻¹) x) ⟩
    u (x A.⁻¹ A.∙ x)   ≈⟨ u-cong (A.inverseˡ x) ⟩
    u A.ε              ≈⟨ u-ε ⟩
    B.ε                ∎)

------------------------------------------------------------------------
-- Existence over a finite setoid, as a Boolean: `ex P` is true iff some element satisfies P.

nz : ℕ → Bool
nz zero = false
nz (suc _) = true

module Exists {ℓ} (S : Setoid 0ℓ ℓ) (FS : Finite S) where
  private module S = Setoid S
  module FS = Finite FS

  ex : (S.Carrier → Bool) → Bool
  ex P = nz (count P FS.elements)

  -- P is invariant under the equivalence of S.
  Invariant : (S.Carrier → Bool) → Set ℓ
  Invariant P = ∀ {x y} → x S.≈ y → P x ≡ P y

  pos⇒any : ∀ (P : S.Carrier → Bool) xs → nz (count P xs) ≡ true → Any (λ x → P x ≡ true) xs
  pos⇒any P [] ()
  pos⇒any P (x ∷ xs) c with P x in e
  ... | true = here e
  ... | false = there (pos⇒any P xs c)

  any⇒pos : ∀ (P : S.Carrier → Bool) xs → Any (λ x → P x ≡ true) xs → nz (count P xs) ≡ true
  any⇒pos P (x ∷ xs) (here e) rewrite e = refl
  any⇒pos P (x ∷ xs) (there a) with P x
  ... | true = refl
  ... | false = any⇒pos P xs a

  ex-elim : ∀ P → ex P ≡ true → Σ S.Carrier (λ x → P x ≡ true)
  ex-elim P e = witness (pos⇒any P FS.elements e)
    where witness : ∀ {xs} → Any (λ x → P x ≡ true) xs → Σ S.Carrier (λ x → P x ≡ true)
          witness (here e) = _ , e
          witness (there a) = witness a

  ex-intro : ∀ P → Invariant P → ∀ x → P x ≡ true → ex P ≡ true
  ex-intro P inv x px = any⇒pos P FS.elements (Data.List.Relation.Unary.Any.map step (FS.listed x))
    where step : ∀ {y} → x S.≈ y → P y ≡ true
          step x≈y = trans (sym (inv x≈y)) px

  -- Existence is the same for predicates that have witnesses for each other.
  ex-≡ : ∀ P Q → Invariant P → Invariant Q →
    (∀ x → P x ≡ true → Σ S.Carrier (λ y → Q y ≡ true)) →
    (∀ x → Q x ≡ true → Σ S.Carrier (λ y → P y ≡ true)) → ex P ≡ ex Q
  ex-≡ P Q iP iQ pq qp with ex P in eP | ex Q in eQ
  ... | true | true = refl
  ... | false | false = refl
  ... | true | false with ex-elim P eP
  ...   | x , px with pq x px
  ...     | y , qy = P.trans (sym eQ) (ex-intro Q iQ y qy) |> λ ()
  ex-≡ P Q iP iQ pq qp | false | true with ex-elim Q eQ
  ... | x , qx with qp x qx
  ...   | y , py = P.trans (sym eP) (ex-intro P iP y py) |> λ ()

------------------------------------------------------------------------
-- The cardinality identity.

module Observe {ℓG ℓH ℓK}
  (G : Group 0ℓ ℓG) (H : Group 0ℓ ℓH) (K : Group 0ℓ ℓK)
  (FG : Finite (Group.setoid G)) (FH : Finite (Group.setoid H)) (FK : Finite (Group.setoid K))
  (f : Group.Carrier G → Group.Carrier H)
  (f-cong : ∀ {x y} → Group._≈_ G x y → Group._≈_ H (f x) (f y))
  (f-hom : ∀ x y → Group._≈_ H (f (Group._∙_ G x y)) (Group._∙_ H (f x) (f y)))
  (g : Group.Carrier G → Group.Carrier K)
  (g-cong : ∀ {x y} → Group._≈_ G x y → Group._≈_ K (g x) (g y))
  (g-hom : ∀ x y → Group._≈_ K (g (Group._∙_ G x y)) (Group._∙_ K (g x) (g y))) where

  private
    module G = Group G
    module H = Group H
    module K = Group K
    module GP = GroupProps G
    module HP = GroupProps H
    module KP = GroupProps K
    module FG = Finite FG
    module FH = Finite FH
    module FK = Finite FK
    module Ff = HomFacts G H f f-cong f-hom
    module Fg = HomFacts G K g g-cong g-hom
  open Exists G.setoid FG using (ex; ex-≡; Invariant)

  ind : Bool → ℕ
  ind b = if b then 1 else 0

  -- "x lies over h in H and over k in K".
  Pair : H.Carrier → K.Carrier → G.Carrier → Bool
  Pair h k x = does (f x FH.≟ h) ∧ does (g x FK.≟ k)

  seen : H.Carrier → K.Carrier → Bool
  seen h k = ex (Pair h k)

  over : H.Carrier → G.Carrier → Bool
  over h x = does (f x FH.≟ h)

  |im-f| |g-ker-f| |im-fg| : ℕ
  |im-f| = FH.sum (λ h → ind (ex (over h)))
  |g-ker-f| = FK.sum (λ k → ind (seen H.ε k))
  |im-fg| = FH.sum (λ h → FK.sum (λ k → ind (seen h k)))

  private
    ∧-true : ∀ a b → a ∧ b ≡ true → a ≡ true × b ≡ true
    ∧-true true true _ = refl , refl

    ∧-intro : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
    ∧-intro refl refl = refl

    yes-does : ∀ {ℓ} {X : Set ℓ} (d : Relation.Nullary.Decidable.Dec X) → X → does d ≡ true
    yes-does (Relation.Nullary.yes _) _ = refl
    yes-does (Relation.Nullary.no ¬x) x = ⊥-elim (¬x x)

    invariant-f : ∀ h → Invariant (over h)
    invariant-f h {x} {y} x≈y = same-does (λ p → H.trans (H.sym (f-cong x≈y)) p) (λ p → H.trans (f-cong x≈y) p) (f x FH.≟ h) (f y FH.≟ h)

    invariant-pair : ∀ h k → Invariant (Pair h k)
    invariant-pair h k {x} {y} x≈y = cong₂ _∧_ (invariant-f h x≈y)
      (same-does (λ p → K.trans (K.sym (g-cong x≈y)) p) (λ p → K.trans (g-cong x≈y) p) (g x FK.≟ k) (g y FK.≟ k))

    -- Right translation by a⁻¹ carries the pairs over (h,k) to those over (ε, k·(g a)⁻¹), when f a = h.
    forward : ∀ a h k → f a H.≈ h → ∀ x → Pair h k x ≡ true → Σ G.Carrier (λ y → Pair H.ε (k K.∙ (g a) K.⁻¹) y ≡ true)
    forward a h k fa≈h x p with ∧-true _ _ p
    ... | pf , pg = (x G.∙ a G.⁻¹) , ∧-intro (yes-does (f (x G.∙ a G.⁻¹) FH.≟ H.ε) fy) (yes-does (g (x G.∙ a G.⁻¹) FK.≟ _) gy)
      where
      open import Relation.Binary.Reasoning.Setoid H.setoid
      fy : f (x G.∙ a G.⁻¹) H.≈ H.ε
      fy = begin
        f (x G.∙ a G.⁻¹)      ≈⟨ f-hom x (a G.⁻¹) ⟩
        f x H.∙ f (a G.⁻¹)    ≈⟨ H.∙-cong (H.trans (does-true (f x FH.≟ h) pf) (H.sym fa≈h)) (Ff.u-inv a) ⟩
        f a H.∙ (f a) H.⁻¹    ≈⟨ H.inverseʳ (f a) ⟩
        H.ε                   ∎
      gy : g (x G.∙ a G.⁻¹) K.≈ (k K.∙ (g a) K.⁻¹)
      gy = K.trans (g-hom x (a G.⁻¹)) (K.∙-cong (does-true (g x FK.≟ k) pg) (Fg.u-inv a))

    backward : ∀ a h k → f a H.≈ h → ∀ y → Pair H.ε (k K.∙ (g a) K.⁻¹) y ≡ true → Σ G.Carrier (λ x → Pair h k x ≡ true)
    backward a h k fa≈h y p with ∧-true _ _ p
    ... | pf , pg = (y G.∙ a) , ∧-intro (yes-does (f (y G.∙ a) FH.≟ h) fx) (yes-does (g (y G.∙ a) FK.≟ k) gx)
      where
      fx : f (y G.∙ a) H.≈ h
      fx = H.trans (f-hom y a) (H.trans (H.∙-cong (does-true (f y FH.≟ H.ε) pf) H.refl) (H.trans (H.identityˡ (f a)) fa≈h))
      gx : g (y G.∙ a) K.≈ k
      gx = K.trans (g-hom y a) (K.trans (K.∙-cong (does-true (g y FK.≟ _) pg) K.refl)
             (K.trans (K.assoc k ((g a) K.⁻¹) (g a)) (K.trans (K.∙-cong K.refl (K.inverseˡ (g a))) (K.identityʳ k))))

    translate : ∀ a h k → f a H.≈ h → seen h k ≡ seen H.ε (k K.∙ (g a) K.⁻¹)
    translate a h k fa≈h = ex-≡ (Pair h k) (Pair H.ε (k K.∙ (g a) K.⁻¹)) (invariant-pair h k) (invariant-pair H.ε _)
      (forward a h k fa≈h) (backward a h k fa≈h)

    invariant-seen : ∀ {k k′} → k K.≈ k′ → seen H.ε k ≡ seen H.ε k′
    invariant-seen {k} {k′} e = ex-≡ (Pair H.ε k) (Pair H.ε k′) (invariant-pair H.ε k) (invariant-pair H.ε k′)
      (λ x p → x , ∧-intro (proj₁ (∧-true _ _ p)) (yes-does (g x FK.≟ k′) (K.trans (does-true (g x FK.≟ k) (proj₂ (∧-true _ _ p))) e)))
      (λ x p → x , ∧-intro (proj₁ (∧-true _ _ p)) (yes-does (g x FK.≟ k) (K.trans (does-true (g x FK.≟ k′) (proj₂ (∧-true _ _ p))) (K.sym e))))

    -- Right translation of K by c⁻¹ preserves sums.
    module R (c : K.Carrier) = Map.Injective FK FK (λ k → k K.∙ c K.⁻¹)
      (λ e → K.∙-cong e K.refl) (λ e → KP.∙-cancelʳ (c K.⁻¹) _ _ e)

    -- Every nonempty fibre of f contributes |g(ker f)|; an empty one contributes 0.
    fibre-contribution : ∀ h → FK.sum (λ k → ind (seen h k)) ≡ ind (ex (over h)) * |g-ker-f|
    fibre-contribution h = by-cases (ex (over h)) refl
      where
      tf : true ≡ false → ⊥
      tf ()

      by-cases : ∀ b → ex (over h) ≡ b → FK.sum (λ k → ind (seen h k)) ≡ ind b * |g-ker-f|
      by-cases true eh with Exists.ex-elim G.setoid FG (over h) eh
      ... | a , pa = trans (FK.sum-cong (λ k → cong ind (translate a h k (does-true (f a FH.≟ h) pa))))
                          (trans (R.preserves (g a) refl (λ k → ind (seen H.ε k)) (λ e → cong ind (invariant-seen e)))
                                 (sym (NP.+-identityʳ _)))
      by-cases false eh = trans (FK.sum-cong none) (total-zero FK.elements)
        where
        none : ∀ k → ind (seen h k) ≡ 0
        none k with seen h k in e
        ... | false = refl
        ... | true with Exists.ex-elim G.setoid FG (Pair h k) e
        ...   | x , px = ⊥-elim (tf (trans (sym (Exists.ex-intro G.setoid FG (over h) (invariant-f h) x (proj₁ (∧-true _ _ px)))) eh))

  -- |im (f,g)| = |im f| · |g(ker f)|.
  successive : |im-fg| ≡ |im-f| * |g-ker-f|
  successive = trans (FH.sum-cong fibre-contribution)
    (total-scale′ |g-ker-f| (λ h → ind (ex (over h))))
    where
    total-scale′ : ∀ c (u : H.Carrier → ℕ) → FH.sum (λ h → u h * c) ≡ FH.sum u * c
    total-scale′ c u = trans (FH.sum-cong (λ h → NP.*-comm (u h) c)) (trans (total-scale c u FH.elements) (NP.*-comm c (FH.sum u)))
