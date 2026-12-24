{-# OPTIONS --safe --without-K #-}
-- Networks of copy, merge, unit and counit generators, and their evaluation.
--
-- A `Graph n b` has ports Fin n, generator nodes whose ports are named, wires given by pairs of
-- ports, and b boundary ports.  A labelling assigns a letter of Fin q to every port.  The
-- weight of a labelling is the product of the entries of the generators (`Arithmetic.SpiderFrobenius`)
-- and of the wire entries δ(a p, a p′).  The evaluation at boundary letters x sums, over all
-- labellings, the weight times Π_j δ(a (bdry j), x j).  Ports not on the boundary are summed
-- out, so a port on no wire is traced out with ε.
--
-- `weight-links` expresses the weight as a product of δ-entries over the "links" of the graph:
-- the wires, and for each node the pairs of its ports that the Frobenius laws identify
-- (Δ i (j , k) = δ(i,j) δ(i,k) and μ (j , k) i = Δ i (j , k) = δ(i,j) δ(i,k) with i the output).
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SpiderNetwork {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _*_; 1#; refl; sym; trans; *-cong; *-assoc; *-identityˡ; *-identityʳ; *-monoid; semiring)
import Data.List.Relation.Unary.All as All
open import Algebra.FoldMap as FoldMap using (rules)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Matrix.Base semiring using (I)
open import Arithmetic.SpiderFrobenius R using (Δ; μ; η; ε)
open import Arithmetic.SelectorCount R using (svec)

------------------------------------------------------------------------
-- Syntax

data Node (n : ℕ) : Set where
  copy    : (i o₁ o₂ : Fin n) → Node n
  merge   : (i₁ i₂ o : Fin n) → Node n
  unit    : (o : Fin n) → Node n
  counit  : (i : Fin n) → Node n

Wire : ℕ → Set
Wire n = Fin n × Fin n

record Graph (n b : ℕ) : Set where
  constructor graph
  field
    nodes : List (Node n)
    wires : List (Wire n)
    bdry  : Vec (Fin n) b

open Graph public

------------------------------------------------------------------------
-- Products over lists

Prod : ∀ {A : Set} → (A → Carrier) → List A → Carrier
Prod f []       = 1#
Prod f (x ∷ xs) = f x * Prod f xs

private
  Prod-rules : ∀ {A : Set} {f : A → Carrier} → FoldMap.IsFoldMap *-monoid f (Prod f)
  Prod-rules = rules refl λ _ _ → refl

Prod-cong : ∀ {A : Set} {f g : A → Carrier} → (∀ x → f x ≈ g x) → ∀ xs → Prod f xs ≈ Prod g xs
Prod-cong e xs = FoldMap.Laws.cong *-monoid Prod-rules Prod-rules (All.universal e xs)

Prod-++ : ∀ {A : Set} (f : A → Carrier) xs ys → Prod f (xs ++ ys) ≈ Prod f xs * Prod f ys
Prod-++ f = FoldMap.Laws.++-homo *-monoid {h = Prod f} Prod-rules

Prod-concatMap : ∀ {A B : Set} (f : B → Carrier) (g : A → List B) xs →
  Prod f (concatMap g xs) ≈ Prod (λ x → Prod f (g x)) xs
Prod-concatMap f g []       = refl
Prod-concatMap f g (x ∷ xs) = trans (Prod-++ f (g x) _) (*-cong refl (Prod-concatMap f g xs))

------------------------------------------------------------------------
-- Semantics

module _ {q n : ℕ} (a : Fin n → Fin q) where

  nodeW : Node n → Carrier
  nodeW (copy i o₁ o₂)  = Δ (a i) (a o₁ , a o₂)
  nodeW (merge i₁ i₂ o) = μ (a i₁ , a i₂) (a o)
  nodeW (unit o)        = η (a o)
  nodeW (counit i)      = ε (a i)

  wireW : Wire n → Carrier
  wireW (p , p′) = I (a p) (a p′)

  bdryW : ∀ {b} → Vec (Fin n) b → Vec (Fin q) b → Carrier
  bdryW []       []       = 1#
  bdryW (p ∷ ps) (y ∷ ys) = I (a p) y * bdryW ps ys

  weight : ∀ {b} → Graph n b → Carrier
  weight G = Prod nodeW (nodes G) * Prod wireW (wires G)

eval : ∀ {q n b} → Graph n b → Vec (Fin q) b → Carrier
eval {q} {n} G xs = svec {q} n (λ t → weight (lookup t) G * bdryW (lookup t) (bdry G) xs)

------------------------------------------------------------------------
-- Links

-- The pairs of ports forced equal by a node.
nodeLinks : ∀ {n} → Node n → List (Wire n)
nodeLinks (copy i o₁ o₂)  = (i , o₁) ∷ (i , o₂) ∷ []
nodeLinks (merge i₁ i₂ o) = (o , i₁) ∷ (o , i₂) ∷ []
nodeLinks (unit o)        = []
nodeLinks (counit i)      = []

links : ∀ {n b} → Graph n b → List (Wire n)
links G = concatMap nodeLinks (nodes G) ++ wires G

node-links : ∀ {q n} (a : Fin n → Fin q) (nd : Node n) → nodeW a nd ≈ Prod (wireW a) (nodeLinks nd)
node-links a (copy i o₁ o₂)  = *-cong refl (sym (*-identityʳ _))
node-links a (merge i₁ i₂ o) = *-cong refl (sym (*-identityʳ _))
node-links a (unit o)        = refl
node-links a (counit i)      = refl

weight-links : ∀ {q n b} (a : Fin n → Fin q) (G : Graph n b) → weight a G ≈ Prod (wireW a) (links G)
weight-links a G =
  trans (*-cong (trans (Prod-cong (node-links a) (nodes G)) (sym (Prod-concatMap (wireW a) nodeLinks (nodes G)))) refl)
        (sym (Prod-++ (wireW a) (concatMap nodeLinks (nodes G)) (wires G)))
