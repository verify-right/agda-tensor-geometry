{-# OPTIONS --safe --without-K #-}
-- Disjoint unions of networks, and networks as lists of connected components.
--
-- `G ⊔ H` places the ports of H after those of G.  Its evaluation is the product of the
-- evaluations, on concatenated boundary labels (`eval-⊔`): the sum over labellings of the
-- joint port set splits as a double sum (`svec-++`) and the weight is a product.
--
-- A `Network` is a list of connected components, flattened by `⊔`.  With `component-eval`
-- (`Arithmetic.SpiderConnected`), every network of generators evaluates to
--   Π over components of  [all boundary labels of the component are equal]
--   times  q^(number of components with no boundary port)         (`network-eval`),
-- for every commutative semiring and every q.  For q = 0 there are no boundary labels, and the
-- value is the empty product 1# if there are no closed components and 0# otherwise.
-- Not proved: that every finite graph is isomorphic to such a disjoint union of connected
-- components (components are given, not computed).  Nor is it claimed that every tensor
-- transformation is a network of these generators.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SpiderUnion {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _*_; 0#; 1#; refl; sym; trans; *-cong; *-identityˡ; *-identityʳ; semiring; *-commutativeMonoid)
open import Algebra.Solver.CommutativeMonoid *-commutativeMonoid using (solve; _⊕_; _⊜_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.List.Base as List using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup)
open import Data.Vec.Properties using (lookup-++ˡ; lookup-++ʳ)
import Relation.Binary.PropositionalEquality as ≡
open ≡ using (_≡_)
open import Matrix.Base semiring using (I; sum-cong-≋; *-distribˡ-sum; *-distribʳ-sum; sum)
open import Arithmetic.SelectorCount R using (svec; svec-cong)
open import Arithmetic.SpiderNetwork R
open import Arithmetic.SpiderConnected R

------------------------------------------------------------------------
-- Sums over joint labellings

-- A labelling of n₁ + n₂ ports is a pair of labellings.
svec-++ : ∀ {q} n₁ n₂ (F : Vec (Fin q) (n₁ + n₂) → Carrier) →
  svec {q} (n₁ + n₂) F ≈ svec {q} n₁ (λ u → svec {q} n₂ (λ v → F (u Vec.++ v)))
svec-++ zero    n₂ F = refl
svec-++ {q} (suc n₁) n₂ F = sum-cong-≋ {q} (λ x → svec-++ n₁ n₂ (λ t → F (x ∷ t)))

svec-scaleˡ : ∀ {q} n (k : Carrier) (F : Vec (Fin q) n → Carrier) →
  svec {q} n (λ t → k * F t) ≈ k * svec {q} n F
svec-scaleˡ zero    k F = refl
svec-scaleˡ {q} (suc n) k F =
  trans (sum-cong-≋ {q} (λ x → svec-scaleˡ n k (λ t → F (x ∷ t)))) (sym (*-distribˡ-sum {q} k (λ x → svec n (λ t → F (x ∷ t)))))

svec-scaleʳ : ∀ {q} n (k : Carrier) (F : Vec (Fin q) n → Carrier) →
  svec {q} n (λ t → F t * k) ≈ svec {q} n F * k
svec-scaleʳ zero    k F = refl
svec-scaleʳ {q} (suc n) k F =
  trans (sum-cong-≋ {q} (λ x → svec-scaleʳ n k (λ t → F (x ∷ t)))) (sym (*-distribʳ-sum {q} k (λ x → svec n (λ t → F (x ∷ t)))))

svec-product : ∀ {q} n₁ n₂ (F₁ : Vec (Fin q) n₁ → Carrier) (F₂ : Vec (Fin q) n₂ → Carrier) →
  svec {q} n₁ (λ u → svec {q} n₂ (λ v → F₁ u * F₂ v)) ≈ svec {q} n₁ F₁ * svec {q} n₂ F₂
svec-product {q} n₁ n₂ F₁ F₂ =
  trans (svec-cong {q} n₁ (λ u → svec-scaleˡ n₂ (F₁ u) F₂)) (svec-scaleʳ n₁ (svec n₂ F₂) F₁)

------------------------------------------------------------------------
-- Disjoint union

mapNode : ∀ {n n′} → (Fin n → Fin n′) → Node n → Node n′
mapNode f (copy i o₁ o₂)  = copy (f i) (f o₁) (f o₂)
mapNode f (merge i₁ i₂ o) = merge (f i₁) (f i₂) (f o)
mapNode f (unit o)        = unit (f o)
mapNode f (counit i)      = counit (f i)

mapWire : ∀ {n n′} → (Fin n → Fin n′) → Wire n → Wire n′
mapWire f (p , p′) = f p , f p′

infixr 5 _⊔_
_⊔_ : ∀ {n₁ n₂ b₁ b₂} → Graph n₁ b₁ → Graph n₂ b₂ → Graph (n₁ + n₂) (b₁ + b₂)
_⊔_ {n₁} {n₂} G H = graph
  (List.map (mapNode (_↑ˡ n₂)) (nodes G) ++ List.map (mapNode (n₁ ↑ʳ_)) (nodes H))
  (List.map (mapWire (_↑ˡ n₂)) (wires G) ++ List.map (mapWire (n₁ ↑ʳ_)) (wires H))
  (Vec.map (_↑ˡ n₂) (bdry G) Vec.++ Vec.map (n₁ ↑ʳ_) (bdry H))

empty : Graph 0 0
empty = graph [] [] []

module _ {q : ℕ} where

  -- Weights of renamed nodes and wires.
  nodeW-map : ∀ {n n′} (f : Fin n → Fin n′) (a : Fin n′ → Fin q) (a₁ : Fin n → Fin q) →
    (∀ p → a (f p) ≡ a₁ p) → ∀ nd → nodeW a (mapNode f nd) ≈ nodeW a₁ nd
  nodeW-map f a a₁ h (copy i o₁ o₂)  rewrite h i | h o₁ | h o₂ = refl
  nodeW-map f a a₁ h (merge i₁ i₂ o) rewrite h i₁ | h i₂ | h o = refl
  nodeW-map f a a₁ h (unit o)        = refl
  nodeW-map f a a₁ h (counit i)      = refl

  wireW-map : ∀ {n n′} (f : Fin n → Fin n′) (a : Fin n′ → Fin q) (a₁ : Fin n → Fin q) →
    (∀ p → a (f p) ≡ a₁ p) → ∀ w → wireW a (mapWire f w) ≈ wireW a₁ w
  wireW-map f a a₁ h (p , p′) rewrite h p | h p′ = refl

  Prod-map : ∀ {A B : Set} (g : B → Carrier) (f : A → B) xs → Prod g (List.map f xs) ≈ Prod (λ x → g (f x)) xs
  Prod-map g f []       = refl
  Prod-map g f (x ∷ xs) = *-cong refl (Prod-map g f xs)

  -- The weight of a union is the product of the weights.
  weight-⊔ : ∀ {n₁ n₂ b₁ b₂} (G : Graph n₁ b₁) (H : Graph n₂ b₂)
    (a : Fin (n₁ + n₂) → Fin q) (a₁ : Fin n₁ → Fin q) (a₂ : Fin n₂ → Fin q) →
    (∀ p → a (p ↑ˡ n₂) ≡ a₁ p) → (∀ p → a (n₁ ↑ʳ p) ≡ a₂ p) →
    weight a (G ⊔ H) ≈ weight a₁ G * weight a₂ H
  weight-⊔ {n₁} {n₂} G H a a₁ a₂ h₁ h₂ =
    trans (*-cong (Prod-++ (nodeW a) (List.map (mapNode (_↑ˡ n₂)) (nodes G)) (List.map (mapNode (n₁ ↑ʳ_)) (nodes H)))
                  (Prod-++ (wireW a) (List.map (mapWire (_↑ˡ n₂)) (wires G)) (List.map (mapWire (n₁ ↑ʳ_)) (wires H))))
    (trans (*-cong (*-cong (trans (Prod-map (nodeW a) (mapNode (_↑ˡ n₂)) (nodes G)) (Prod-cong (nodeW-map _ a a₁ h₁) (nodes G)))
                           (trans (Prod-map (nodeW a) (mapNode (n₁ ↑ʳ_)) (nodes H)) (Prod-cong (nodeW-map _ a a₂ h₂) (nodes H))))
                   (*-cong (trans (Prod-map (wireW a) (mapWire (_↑ˡ n₂)) (wires G)) (Prod-cong (wireW-map _ a a₁ h₁) (wires G)))
                           (trans (Prod-map (wireW a) (mapWire (n₁ ↑ʳ_)) (wires H)) (Prod-cong (wireW-map _ a a₂ h₂) (wires H)))))
           (solve 4 (λ n₁′ n₂′ w₁ w₂ → (n₁′ ⊕ n₂′) ⊕ (w₁ ⊕ w₂) ⊜ (n₁′ ⊕ w₁) ⊕ (n₂′ ⊕ w₂))
              refl (Prod (nodeW a₁) (nodes G)) (Prod (nodeW a₂) (nodes H)) (Prod (wireW a₁) (wires G)) (Prod (wireW a₂) (wires H))))

  bdryW-++ : ∀ {n b₁ b₂} (a : Fin n → Fin q) (ps : Vec (Fin n) b₁) (ps′ : Vec (Fin n) b₂)
    (xs : Vec (Fin q) b₁) (ys : Vec (Fin q) b₂) →
    bdryW a (ps Vec.++ ps′) (xs Vec.++ ys) ≈ bdryW a ps xs * bdryW a ps′ ys
  bdryW-++ a []       ps′ []       ys = sym (*-identityˡ _)
  bdryW-++ a (p ∷ ps) ps′ (x ∷ xs) ys = trans (*-cong refl (bdryW-++ a ps ps′ xs ys)) (sym (CommutativeSemiring.*-assoc R _ _ _))

  bdryW-map : ∀ {n n′ b} (f : Fin n → Fin n′) (a : Fin n′ → Fin q) (a₁ : Fin n → Fin q) →
    (∀ p → a (f p) ≡ a₁ p) → (ps : Vec (Fin n) b) (xs : Vec (Fin q) b) →
    bdryW a (Vec.map f ps) xs ≈ bdryW a₁ ps xs
  bdryW-map f a a₁ h []       []       = refl
  bdryW-map f a a₁ h (p ∷ ps) (x ∷ xs) = *-cong (cong-I (h p)) (bdryW-map f a a₁ h ps xs)
    where cong-I : ∀ {u v : Fin q} → u ≡ v → I u x ≈ I v x
          cong-I ≡.refl = refl

  -- Evaluation is multiplicative on disjoint unions.
  eval-⊔ : ∀ {n₁ n₂ b₁ b₂} (G : Graph n₁ b₁) (H : Graph n₂ b₂) (x : Vec (Fin q) b₁) (y : Vec (Fin q) b₂) →
    eval (G ⊔ H) (x Vec.++ y) ≈ eval G x * eval H y
  eval-⊔ {n₁} {n₂} G H x y =
    trans (svec-++ n₁ n₂ _)
    (trans (svec-cong {q} n₁ (λ u → svec-cong {q} n₂ (λ v → split u v)))
           (svec-product n₁ n₂ _ _))
    where
      split : ∀ u v → weight (lookup (u Vec.++ v)) (G ⊔ H) * bdryW (lookup (u Vec.++ v)) (bdry (G ⊔ H)) (x Vec.++ y)
        ≈ (weight (lookup u) G * bdryW (lookup u) (bdry G) x) * (weight (lookup v) H * bdryW (lookup v) (bdry H) y)
      split u v =
        trans (*-cong (weight-⊔ G H (lookup (u Vec.++ v)) (lookup u) (lookup v) (lookup-++ˡ u v) (lookup-++ʳ u v))
                      (trans (bdryW-++ (lookup (u Vec.++ v)) (Vec.map (_↑ˡ n₂) (bdry G)) (Vec.map (n₁ ↑ʳ_) (bdry H)) x y)
                             (*-cong (bdryW-map (_↑ˡ n₂) _ (lookup u) (lookup-++ˡ u v) (bdry G) x)
                                     (bdryW-map (n₁ ↑ʳ_) _ (lookup v) (lookup-++ʳ u v) (bdry H) y))))
              (solve 4 (λ w₁ w₂ b₁ b₂ → (w₁ ⊕ w₂) ⊕ (b₁ ⊕ b₂) ⊜ (w₁ ⊕ b₁) ⊕ (w₂ ⊕ b₂))
                 refl (weight (lookup u) G) (weight (lookup v) H) (bdryW (lookup u) (bdry G) x) (bdryW (lookup v) (bdry H) y))

------------------------------------------------------------------------
-- Networks: lists of connected components

data Network : ℕ → ℕ → Set where
  nil : Network 0 0
  _∷∣_ : ∀ {m b n b′} → Component m b → Network n b′ → Network (suc m + n) (b + b′)

flatten : ∀ {n b} → Network n b → Graph n b
flatten nil      = empty
flatten (C ∷∣ N) = net C ⊔ flatten N

-- Boundary letters, one vector per component.
Labels : ∀ {n b} (q : ℕ) → Network n b → Set
Labels q nil                  = ⊤
Labels q (_∷∣_ {b = b} C N) = Vec (Fin q) b × Labels q N

join : ∀ {q n b} {N : Network n b} → Labels q N → Vec (Fin q) b
join {N = nil}    tt       = []
join {N = C ∷∣ N} (x , ls) = x Vec.++ join ls

-- Specification: product over components of [boundary labels equal] · (q if closed).
Spec : ∀ {q n b} (N : Network n b) → Labels q N → Carrier
Spec nil      tt       = 1#
Spec {q} (C ∷∣ N) (x , ls) = (agree x * Qpow q (closedCount x)) * Spec N ls

network-eval : ∀ {q n b} (N : Network n b) (ls : Labels q N) → eval (flatten N) (join ls) ≈ Spec N ls
network-eval nil      tt       = trans (*-cong (*-identityˡ _) refl) (*-identityˡ _)
network-eval (C ∷∣ N) (x , ls) =
  trans (eval-⊔ (net C) (flatten N) x (join ls)) (*-cong (component-eval C x) (network-eval N ls))

------------------------------------------------------------------------
-- The factored form: indicator times q^(number of closed components)

AgreeAll : ∀ {q n b} (N : Network n b) → Labels q N → Carrier
AgreeAll nil      tt       = 1#
AgreeAll (C ∷∣ N) (x , ls) = agree x * AgreeAll N ls

closedTotal : ∀ {q n b} (N : Network n b) → Labels q N → ℕ
closedTotal nil      tt       = 0
closedTotal (C ∷∣ N) (x , ls) = closedCount x + closedTotal N ls

Qpow-+ : ∀ q k l → Qpow q (k + l) ≈ Qpow q k * Qpow q l
Qpow-+ q zero    l = sym (*-identityˡ _)
Qpow-+ q (suc k) l = trans (*-cong refl (Qpow-+ q k l)) (sym (CommutativeSemiring.*-assoc R _ _ _))

spec-factor : ∀ {q n b} (N : Network n b) (ls : Labels q N) →
  Spec N ls ≈ AgreeAll N ls * Qpow q (closedTotal N ls)
spec-factor nil      tt       = sym (*-identityˡ _)
spec-factor {q} (C ∷∣ N) (x , ls) =
  trans (*-cong refl (spec-factor N ls))
  (trans (solve 4 (λ a p r s → (a ⊕ p) ⊕ (r ⊕ s) ⊜ (a ⊕ r) ⊕ (p ⊕ s)) refl
                  (agree x) (Qpow q (closedCount x)) (AgreeAll N ls) (Qpow q (closedTotal N ls)))
         (*-cong refl (sym (Qpow-+ q (closedCount x) (closedTotal N ls)))))

-- Main theorem: the evaluation of a network of generators.
network-eval-factored : ∀ {q n b} (N : Network n b) (ls : Labels q N) →
  eval (flatten N) (join ls) ≈ AgreeAll N ls * Qpow q (closedTotal N ls)
network-eval-factored N ls = trans (network-eval N ls) (spec-factor N ls)

-- q = 0: one closed component forces the value 0#.
Qpow-q0 : ∀ k → Qpow 0 (suc k) ≈ 0#
Qpow-q0 k = CommutativeSemiring.zeroˡ R _
