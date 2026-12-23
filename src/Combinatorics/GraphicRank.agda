{-# OPTIONS --safe --without-K #-}
-- Rank and forests of a finite graph, by a union-find array.
--
-- A graph on `Fin n` is a list of edges.  A labelling `ρ : Fin n → Fin n` assigns each vertex a
-- component representative (`ρ (ρ v) ≡ ρ v`).  Adding an edge (a , b) relabels the component of b
-- to the component of a (`union`).  Folding over the edge list gives `rep E`, the component
-- labelling of the graph E.
--
-- * `Forest E`: every edge joins two different components of the edges before it (Kruskal step);
--   cycles are unrepresentable.
-- * `rank E`: the number of edges that join different components.
--
-- Theorems:
--   `rank-cnt`        rank E + (number of components of E) ≡ n;
--   `rank-≤-length`, `forest⇔rank≡length`;
--   `rank-≤-connected`  if every edge of E′ lies inside a component of E then rank E′ ≤ rank E;
--   `augment`         forests F, F′ with |F| < |F′|: some edge of F′ extends F to a forest.
-- The last is the augmentation axiom of the graphic matroid (Oxley, Matroid Theory, §1.2 and §1.1
-- Prop. 1.1.x; Kruskal's algorithm in Schrijver, Combinatorial Optimization, §13.4).
open import Data.Nat.Base using (ℕ)
module Combinatorics.GraphicRank (n : ℕ) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (+-suc; +-cancelʳ-≤; +-monoˡ-≤; ≤-trans; ≤-refl; <⇒≱; suc-injective; m≤n+m; n≤1+n; +-mono-≤; ≤-reflexive; +-comm)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; dec-true; dec-false)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Combinatorics.FinCount

------------------------------------------------------------------------
-- Labellings and the union step

Rep : Set
Rep = Fin n → Fin n

Edge : Set
Edge = Fin n × Fin n

Edges : Set
Edges = List Edge

Idem : Rep → Set
Idem ρ = ∀ v → ρ (ρ v) ≡ ρ v

pick : {P : Set} → Dec P → Fin n → Fin n → Fin n
pick (yes _) t e = t
pick (no _) t e = e

-- Relabel the component label y: the class of b joins the class of a.
relabel : Rep → Edge → Fin n → Fin n
relabel ρ (a , b) y = pick (y ≟ ρ b) (ρ a) y

union : Rep → Edge → Rep
union ρ e v = relabel ρ e (ρ v)

rep : Edges → Rep
rep [] v = v
rep (e ∷ E) = union (rep E) e

relabel-yes : ∀ ρ a b y → y ≡ ρ b → relabel ρ (a , b) y ≡ ρ a
relabel-yes ρ a b y p = go (y ≟ ρ b)
  where
  go : (d : Dec (y ≡ ρ b)) → pick d (ρ a) y ≡ ρ a
  go (yes _) = refl
  go (no ¬p) = ⊥-elim (¬p p)

relabel-no : ∀ ρ a b y → ¬ (y ≡ ρ b) → relabel ρ (a , b) y ≡ y
relabel-no ρ a b y q = go (y ≟ ρ b)
  where
  go : (d : Dec (y ≡ ρ b)) → pick d (ρ a) y ≡ y
  go (yes p) = ⊥-elim (q p)
  go (no _) = refl

-- The class of a is untouched.
relabel-a : ∀ ρ a b → relabel ρ (a , b) (ρ a) ≡ ρ a
relabel-a ρ a b = go (ρ a ≟ ρ b)
  where
  go : (d : Dec (ρ a ≡ ρ b)) → pick d (ρ a) (ρ a) ≡ ρ a
  go (yes _) = refl
  go (no _) = refl

-- If a and b are already together, nothing changes.
relabel-trivial : ∀ ρ a b y → ρ a ≡ ρ b → relabel ρ (a , b) y ≡ y
relabel-trivial ρ a b y e = go (y ≟ ρ b)
  where
  go : (d : Dec (y ≡ ρ b)) → pick d (ρ a) y ≡ y
  go (yes p) = trans e (sym p)
  go (no _) = refl

relabel-idem : ∀ ρ a b y → relabel ρ (a , b) (relabel ρ (a , b) y) ≡ relabel ρ (a , b) y
relabel-idem ρ a b y = go (y ≟ ρ b)
  where
  go : (d : Dec (y ≡ ρ b)) → relabel ρ (a , b) (pick d (ρ a) y) ≡ pick d (ρ a) y
  go (yes _) = relabel-a ρ a b
  go (no ¬p) = relabel-no ρ a b y ¬p

-- A label that is a fixed point of ρ stays one.
relabel-fixed : ∀ ρ → Idem ρ → ∀ a b y → ρ y ≡ y → ρ (relabel ρ (a , b) y) ≡ relabel ρ (a , b) y
relabel-fixed ρ idem a b y fy = go (y ≟ ρ b)
  where
  go : (d : Dec (y ≡ ρ b)) → ρ (pick d (ρ a) y) ≡ pick d (ρ a) y
  go (yes _) = idem a
  go (no _) = fy

union-idem : ∀ ρ → Idem ρ → ∀ e → Idem (union ρ e)
union-idem ρ idem (a , b) v =
  trans (cong (relabel ρ (a , b)) (relabel-fixed ρ idem a b (ρ v) (idem v))) (relabel-idem ρ a b (ρ v))

rep-idem : ∀ E → Idem (rep E)
rep-idem [] v = refl
rep-idem (e ∷ E) = union-idem (rep E) (rep-idem E) e

------------------------------------------------------------------------
-- Components: fixed points of the labelling

fixB : Rep → Fin n → Bool
fixB ρ x = does (ρ x ≟ x)

fixB-true : ∀ ρ x → ρ x ≡ x → fixB ρ x ≡ true
fixB-true ρ x p = dec-true (ρ x ≟ x) p

fixB-false : ∀ ρ x → ¬ (ρ x ≡ x) → fixB ρ x ≡ false
fixB-false ρ x p = dec-false (ρ x ≟ x) p

fixB-elim : ∀ ρ x → fixB ρ x ≡ true → ρ x ≡ x
fixB-elim ρ x = go (ρ x ≟ x)
  where
  go : (d : Dec (ρ x ≡ x)) → does d ≡ true → ρ x ≡ x
  go (yes p) _ = p
  go (no _) ()

fixB-cong : ∀ {σ ρ} → (∀ x → σ x ≡ ρ x) → ∀ x → fixB σ x ≡ fixB ρ x
fixB-cong eq x = cong (λ z → does (z ≟ x)) (eq x)

-- Joining two different components lowers the number of components by one.
cnt-union : ∀ ρ → Idem ρ → ∀ a b → ¬ (ρ a ≡ ρ b)
  → cnt (fixB ρ) ≡ suc (cnt (fixB (union ρ (a , b))))
cnt-union ρ idem a b ne =
  trans (cnt-clear (fixB ρ) (ρ b) (fixB-true ρ (ρ b) (idem b)))
        (cong suc (cnt-cong pointwise))
  where
  σ : Rep
  σ = union ρ (a , b)

  at-rb : clear (fixB ρ) (ρ b) (ρ b) ≡ fixB σ (ρ b)
  at-rb = trans (clear-self (fixB ρ) (ρ b)) (sym (fixB-false σ (ρ b) neq))
    where
    σrb : σ (ρ b) ≡ ρ a
    σrb = trans (cong (relabel ρ (a , b)) (idem b)) (relabel-yes ρ a b (ρ b) refl)
    neq : ¬ (σ (ρ b) ≡ ρ b)
    neq p = ne (trans (sym σrb) p)

  off : ∀ x → ¬ (x ≡ ρ b) → fixB ρ x ≡ fixB σ x
  off x nx = go (ρ x ≟ ρ b)
    where
    go : Dec (ρ x ≡ ρ b) → fixB ρ x ≡ fixB σ x
    go (no q) = cong (λ z → does (z ≟ x)) (sym (relabel-no ρ a b (ρ x) q))
    go (yes q) = trans (fixB-false ρ x (λ r → nx (trans (sym r) q)))
                       (sym (fixB-false σ x (λ r → ne (trans (sym (idem a))
                            (trans (cong ρ (trans (sym (relabel-yes ρ a b (ρ x) q)) r)) q)))))

  pointwise : ∀ x → clear (fixB ρ) (ρ b) x ≡ fixB σ x
  pointwise x = go (x ≟ ρ b)
    where
    go : Dec (x ≡ ρ b) → clear (fixB ρ) (ρ b) x ≡ fixB σ x
    go (yes p) = subst (λ z → clear (fixB ρ) (ρ b) z ≡ fixB σ z) (sym p) at-rb
    go (no q) = trans (clear-other (fixB ρ) (ρ b) x (λ r → q (sym r))) (off x q)

------------------------------------------------------------------------
-- Rank and forests

bumpD : {P : Set} → Dec P → ℕ
bumpD (yes _) = 0
bumpD (no _) = 1

-- 1 if the edge joins two components of ρ, else 0.
bump : Rep → Edge → ℕ
bump ρ (a , b) = bumpD (ρ a ≟ ρ b)

rank : Edges → ℕ
rank [] = 0
rank (e ∷ E) = bump (rep E) e + rank E

data Forest : Edges → Set where
  nil : Forest []
  cons : ∀ {E} (a b : Fin n) → Forest E → ¬ (rep E a ≡ rep E b) → Forest ((a , b) ∷ E)

bumpD-≤ : {P : Set} (d : Dec P) → bumpD d ≤ 1
bumpD-≤ (yes _) = z≤n
bumpD-≤ (no _) = s≤s z≤n

rank-≤-length : ∀ E → rank E ≤ length E
rank-≤-length [] = z≤n
rank-≤-length ((a , b) ∷ E) = +-mono-≤ (bumpD-≤ (rep E a ≟ rep E b)) (rank-≤-length E)

-- The number of components is n minus the rank.
rank-step : ∀ ρ → Idem ρ → ∀ a b (d : Dec (ρ a ≡ ρ b)) (r : ℕ)
  → r + cnt (fixB ρ) ≡ n → bumpD d + r + cnt (fixB (union ρ (a , b))) ≡ n
rank-step ρ idem a b (yes p) r h =
  trans (cong (r +_) (cnt-cong {n} {fixB (union ρ (a , b))} {fixB ρ}
                        (fixB-cong {union ρ (a , b)} {ρ} (λ v → relabel-trivial ρ a b (ρ v) p)))) h
rank-step ρ idem a b (no q) r h =
  trans (sym (+-suc r (cnt (fixB (union ρ (a , b))))))
        (trans (cong (r +_) (sym (cnt-union ρ idem a b q))) h)

rank-cnt : ∀ E → rank E + cnt (fixB (rep E)) ≡ n
rank-cnt [] = trans (cong (0 +_) (cnt-cong {n} {fixB (rep [])} {λ _ → true} (λ x → dec-true (x ≟ x) refl))) (cnt-true n)
rank-cnt ((a , b) ∷ E) = rank-step (rep E) (rep-idem E) a b (rep E a ≟ rep E b) (rank E) (rank-cnt E)

forest⇒rank≡length : ∀ {E} → Forest E → rank E ≡ length E
forest⇒rank≡length nil = refl
forest⇒rank≡length (cons {E} a b F ne) = go (rep E a ≟ rep E b)
  where
  go : (d : Dec (rep E a ≡ rep E b)) → bumpD d + rank E ≡ suc (length E)
  go (yes p) = ⊥-elim (ne p)
  go (no _) = cong suc (forest⇒rank≡length F)

-- Decision step: a full-rank extension is a Kruskal step.
step-full : {P : Set} (d : Dec P) (r l : ℕ) → r ≤ l → bumpD d + r ≡ suc l → ¬ P × r ≡ l
step-full (yes _) r l le eq = ⊥-elim (<⇒≱ (s≤s le) (≤-reflexive (sym eq)))
step-full (no q) r l le eq = q , suc-injective eq

rank≡length⇒forest : ∀ E → rank E ≡ length E → Forest E
rank≡length⇒forest [] _ = nil
rank≡length⇒forest ((a , b) ∷ E) eq =
  cons a b (rank≡length⇒forest E (proj₂ r)) (proj₁ r)
  where
  r = step-full (rep E a ≟ rep E b) (rank E) (length E) (rank-≤-length E) eq

------------------------------------------------------------------------
-- Connectivity

Conn : Edges → Edge → Set
Conn E (a , b) = rep E a ≡ rep E b

-- An edge of E joins vertices in one component of E.
edge-conn : ∀ {E e} → e ∈ E → Conn E e
edge-conn {(a , b) ∷ E} (here refl) =
  trans (relabel-a (rep E) a b) (sym (relabel-yes (rep E) a b (rep E b) refl))
edge-conn {(c , d) ∷ E} {(a , b)} (there m) = cong (relabel (rep E) (c , d)) (edge-conn {E} m)

-- σ refines ρ: σ-equal vertices are ρ-equal.
Refines : Rep → Rep → Set
Refines σ ρ = ∀ u v → σ u ≡ σ v → ρ u ≡ ρ v

refines-union : ∀ σ ρ a b → Refines σ ρ → ρ a ≡ ρ b → Refines (union σ (a , b)) ρ
refines-union σ ρ a b R hab u v = go (σ u ≟ σ b) (σ v ≟ σ b)
  where
  go : (du : Dec (σ u ≡ σ b)) (dv : Dec (σ v ≡ σ b))
     → pick du (σ a) (σ u) ≡ pick dv (σ a) (σ v) → ρ u ≡ ρ v
  go (yes pu) (yes pv) _ = R u v (trans pu (sym pv))
  go (yes pu) (no _) e = trans (R u b pu) (trans (sym hab) (R a v e))
  go (no _) (yes pv) e = trans (R u a e) (trans hab (sym (R v b pv)))
  go (no _) (no _) e = R u v e

rep-refines : ∀ (ρ : Rep) E′ → All (λ e → ρ (proj₁ e) ≡ ρ (proj₂ e)) E′ → Refines (rep E′) ρ
rep-refines ρ [] [] u v e = cong ρ e
rep-refines ρ ((a , b) ∷ E′) (h ∷ hs) = refines-union (rep E′) ρ a b (rep-refines ρ E′ hs) h

-- Fewer components cannot be gained: if every edge of E′ lies inside a component of E,
-- then rank E′ ≤ rank E.
rank-≤-connected : ∀ E E′ → All (Conn E) E′ → rank E′ ≤ rank E
rank-≤-connected E E′ hs = +-cancelʳ-≤ (cnt (fixB σ)) (rank E′) (rank E) step
  where
  ρ = rep E
  σ = rep E′
  R : Refines σ ρ
  R = rep-refines ρ E′ hs
  c≤ : cnt (fixB ρ) ≤ cnt (fixB σ)
  c≤ = cnt-≤ (fixB ρ) (fixB σ) σ
         (λ x _ → fixB-true σ (σ x) (rep-idem E′ x))
         (λ x y px py e → trans (sym (fixB-elim ρ x px)) (trans (R x y e) (fixB-elim ρ y py)))
  step : rank E′ + cnt (fixB σ) ≤ rank E + cnt (fixB σ)
  step = subst (λ k → k ≤ rank E + cnt (fixB σ)) (sym (trans (rank-cnt E′) (sym (rank-cnt E)))) refl'
    where
    refl' : rank E + cnt (fixB ρ) ≤ rank E + cnt (fixB σ)
    refl' = +-mono-≤ ≤-refl c≤

------------------------------------------------------------------------
-- Augmentation

data Search (F : Edges) (E′ : Edges) : Set where
  inside : All (Conn F) E′ → Search F E′
  joins : ∀ a b → (a , b) ∈ E′ → ¬ (rep F a ≡ rep F b) → Search F E′

search : ∀ F E′ → Search F E′
search F [] = inside []
search F ((a , b) ∷ E′) = go (rep F a ≟ rep F b) (search F E′)
  where
  go : Dec (rep F a ≡ rep F b) → Search F E′ → Search F ((a , b) ∷ E′)
  go (no q) _ = joins a b (here refl) q
  go (yes p) (inside hs) = inside (p ∷ hs)
  go (yes _) (joins c d m q) = joins c d (there m) q

-- Augmentation axiom of the graphic matroid: a smaller forest F is extended by an edge of any
-- larger forest F′ (the edge (a , b) is in F′ and joins two components of F).
augment : ∀ {F F′} → Forest F → Forest F′ → length F < length F′
  → Σ (Fin n × Fin n) λ e → e ∈ F′ × Forest (e ∷ F)
augment {F} {F′} FF FF′ lt = go (search F F′)
  where
  go : Search F F′ → Σ (Fin n × Fin n) λ e → e ∈ F′ × Forest (e ∷ F)
  go (joins a b m q) = (a , b) , m , cons a b FF q
  go (inside hs) = ⊥-elim (<⇒≱ lt (subst₂ _≤_ (forest⇒rank≡length FF′) (forest⇒rank≡length FF)
                                    (rank-≤-connected F F′ hs)))

-- Rank is monotone for inclusion of edge sets.
rank-mono : ∀ {E E′} → (∀ {e} → e ∈ E → e ∈ E′) → rank E ≤ rank E′
rank-mono {E} {E′} sub = rank-≤-connected E′ E (All.tabulate (λ m → edge-conn (sub m)))
