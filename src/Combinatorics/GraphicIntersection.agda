{-# OPTIONS --safe --without-K #-}
-- Easy direction of matroid intersection for two graphic matroids on a common ground list.
--
-- Ground elements are indices `k : K`; `ea k` and `eb k` are the endpoints of k in the graphs A
-- and B on `Fin n`.  A set I is common independent when `map ea I` and `map eb I` are forests.
-- A sublist J of the ground list S is selected by a Boolean predicate p (J = part p S, and its
-- complement is part (not ∘ p) S).
--
--   `common-≤` : I ⊆ S common independent  ⇒  |I| ≤ rank A_J + rank B_{S∖J}.
--
-- This is the inequality  max |I| ≤ min_J (rk A_J + rk B_{S∖J})  of the matroid intersection
-- theorem (Edmonds 1970; Schrijver, Combinatorial Optimization, Thm 41.1).  The reverse
-- inequality (augmenting paths) is not proved here.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_)
module Combinatorics.GraphicIntersection (n : ℕ) {K : Set} (ea eb : K → Fin n × Fin n) where

open import Data.Nat.Base using (ℕ; suc; _+_; _≤_)
open import Data.Nat.Properties using (+-mono-≤; ≤-reflexive; ≤-trans; +-suc)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.List.Properties using (length-map)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false; not)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Combinatorics.GraphicRank n

------------------------------------------------------------------------
-- Sublists selected by a Boolean predicate

keep : Bool → K → List K → List K
keep true x l = x ∷ l
keep false x l = l

part : (K → Bool) → List K → List K
part p [] = []
part p (x ∷ I) = keep (p x) x (part p I)

keep-⊆ : ∀ b x l {i} → i ∈ keep b x l → i ∈ x ∷ l
keep-⊆ true x l m = m
keep-⊆ false x l m = there m

part-⊆ : ∀ p I {i} → i ∈ part p I → i ∈ I
part-⊆ p [] ()
part-⊆ p (x ∷ I) {i} m with keep-⊆ (p x) x (part p I) m
... | here q = here q
... | there m′ = there (part-⊆ p I m′)

keep-here : ∀ b x l {i} → b ≡ true → i ≡ x → i ∈ keep b x l
keep-here true x l refl q = here q
keep-here false x l () q

keep-there : ∀ b x l {i} → i ∈ l → i ∈ keep b x l
keep-there true x l m = there m
keep-there false x l m = m

-- A member of keep b x l is x (with b = true) or a member of l.
keep-sel : ∀ b x l {i} → i ∈ keep b x l → (b ≡ true × i ≡ x) ⊎ i ∈ l
keep-sel true x l (here q) = inj₁ (refl , q)
keep-sel true x l (there m) = inj₂ m
keep-sel false x l m = inj₂ m

-- Membership in part p I implies p = true.
part-sel : ∀ p I {i} → i ∈ part p I → p i ≡ true
part-sel p [] ()
part-sel p (x ∷ I) {i} m = step (keep-sel (p x) x (part p I) m)
  where
  step : (p x ≡ true × i ≡ x) ⊎ i ∈ part p I → p i ≡ true
  step (inj₁ (e , refl)) = e
  step (inj₂ m′) = part-sel p I m′

part-in : ∀ p I {i} → p i ≡ true → i ∈ I → i ∈ part p I
part-in p (x ∷ I) e (here q) = keep-here (p x) x (part p I) (trans (cong p (sym q)) e) q
part-in p (x ∷ I) e (there m) = keep-there (p x) x (part p I) (part-in p I e m)

incl-part : ∀ (f : K → Fin n × Fin n) p I S → (∀ {i} → i ∈ I → i ∈ S)
  → ∀ {e} → e ∈ map f (part p I) → e ∈ map f (part p S)
incl-part f p I S sub m = helper (∈-map⁻ f m)
  where
  helper : ∀ {e} → Σ K (λ i → i ∈ part p I × e ≡ f i) → e ∈ map f (part p S)
  helper (i , mi , refl) = ∈-map⁺ f (part-in p S (part-sel p I mi) (sub (part-⊆ p I mi)))

-- A list is the disjoint union of the two parts.
part-length : ∀ p I → length I ≡ length (part p I) + length (part (λ k → not (p k)) I)
part-length p [] = refl
part-length p (x ∷ I) = go (p x) (part-length p I)
  where
  go : ∀ b → length I ≡ length (part p I) + length (part (λ k → not (p k)) I)
     → suc (length I) ≡ length (keep b x (part p I)) + length (keep (not b) x (part (λ k → not (p k)) I))
  go true ih = cong suc ih
  go false ih = trans (cong suc ih) (sym (+-suc (length (part p I)) _))

------------------------------------------------------------------------
-- Sub-selections of a forest are forests

forest-inv : ∀ {E} e → Forest (e ∷ E) → Forest E × ¬ Conn E e
forest-inv (a , b) (cons .a .b F ne) = F , ne

sub-conn : ∀ {E E′} → (∀ {e} → e ∈ E′ → e ∈ E) → ∀ e → ¬ Conn E e → ¬ Conn E′ e
sub-conn {E} {E′} sub (a , b) ne c =
  ne (rep-refines (rep E) E′ (All.tabulate (λ m → edge-conn (sub m))) a b c)

forest-cons : ∀ {E} e → Forest E → ¬ Conn E e → Forest (e ∷ E)
forest-cons (a , b) F ne = cons a b F ne

map-⊆ : ∀ (f : K → Fin n × Fin n) p I {e} → e ∈ map f (part p I) → e ∈ map f I
map-⊆ f p I m = helper (∈-map⁻ f m)
  where
  helper : ∀ {e} → Σ K (λ i → i ∈ part p I × e ≡ f i) → e ∈ map f I
  helper (i , mi , refl) = ∈-map⁺ f (part-⊆ p I mi)

keep-forest : ∀ (f : K → Fin n × Fin n) p x I
  → Forest (f x ∷ map f I) → Forest (map f (part p I)) → Forest (map f (part p (x ∷ I)))
keep-forest f p x I F F′ = go (p x)
  where
  go : ∀ b → Forest (map f (keep b x (part p I)))
  go true = forest-cons (f x) F′ (sub-conn (map-⊆ f p I) (f x) (proj₂ (forest-inv (f x) F)))
  go false = F′

forest-part : ∀ (f : K → Fin n × Fin n) p I → Forest (map f I) → Forest (map f (part p I))
forest-part f p [] F = nil
forest-part f p (x ∷ I) F = keep-forest f p x I F (forest-part f p I (proj₁ (forest-inv (f x) F)))

------------------------------------------------------------------------
-- Easy direction

-- Common independent sets: forests for both endpoint maps.
Common : List K → Set
Common I = Forest (map ea I) × Forest (map eb I)

common-≤ : ∀ p S I → (∀ {i} → i ∈ I → i ∈ S) → Common I
  → length I ≤ rank (map ea (part p S)) + rank (map eb (part (λ k → not (p k)) S))
common-≤ p S I sub (FA , FB) = ≤-trans (≤-reflexive (part-length p I)) (+-mono-≤ ha hb)
  where
  q = λ k → not (p k)
  ha : length (part p I) ≤ rank (map ea (part p S))
  ha = ≤-trans (≤-reflexive (sym (trans (forest⇒rank≡length (forest-part ea p I FA)) (length-map ea (part p I)))))
         (rank-mono (λ m → incl-part ea p I S sub m))
  hb : length (part q I) ≤ rank (map eb (part q S))
  hb = ≤-trans (≤-reflexive (sym (trans (forest⇒rank≡length (forest-part eb q I FB)) (length-map eb (part q I)))))
         (rank-mono (λ m → incl-part eb q I S sub m))
