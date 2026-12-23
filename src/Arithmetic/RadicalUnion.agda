{-# OPTIONS --safe --without-K #-}
-- The union Rad of the multiquadratic fields ℚ(√p₁, …, √pₖ), pᵢ distinct primes.
--
-- Rad = ⋃ₙ Kₙ, where Kₙ = ℚ[√p₁]…[√pₖ] is the radical tower
-- (Arithmetic.RadicalTowerOrder) on the primes p ≤ n, the newest prime being
-- the outermost extension. For n+1 prime, Kₙ → Kₙ₊₁ is a ↦ (a, 0); otherwise
-- Kₙ₊₁ = Kₙ. Every finite set of primes lies below some n, so Rad is the
-- directed union over all finite lists of distinct primes.
--
-- Design. The interfaces of A10Limit (OrderedDomain, Embedding) use
-- propositional equality. Rad is therefore the canonical-representative
-- limit of Arithmetic.DirectLimit applied to this chain, not a setoid of
-- pairs (ps, x). The chain is indexed by ℕ so that the inclusions are the
-- single-step maps `emb` of Arithmetic.RadicalOrderOver; no coherence between
-- different covers of a prime list is needed. The step maps are injective
-- (a ↦ (a,0)) and the image is decidable (b = 0 is decidable in Kₙ).
module Arithmetic.RadicalUnion where

open import Arithmetic.DirectLimit using (Chain; idH; module Limit)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Arithmetic.PrimeRadicands using (Distinct; good-primes)
open import Arithmetic.RadicalLift using (OHom)
open import Arithmetic.RadicalLiftInjective using (Injective)
open import Arithmetic.RadicalIrrStep using (module Step)
open import Arithmetic.RadicalOrderOver using (module Order)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.RadicalTowerOrder using (Level; Pos; Indep; Good; tower; next)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no)

------------------------------------------------------------------------
-- One quadratic step K → K[√p] as a chain link

record StepData (A B : OrderedDomain) (EA : Embedding A) (EB : Embedding B) : Set where
  field
    up     : OHom A B
    up-ι   : ∀ q → OHom.f up (Embedding.ι EA q) ≡ Embedding.ι EB q
    up-inj : Injective A B (OHom.f up)
    split  : ∀ y → Dec (Σ (OrderedDomain.Carrier A) λ x → OHom.f up x ≡ y)

id-step : ∀ (A : OrderedDomain) (E : Embedding A) → StepData A A E E
id-step A E = record
  { up = idH A ; up-ι = λ q → refl ; up-inj = λ x y h → h
  ; split = λ y → yes (y , refl) }

-- K ↪ K[√p], a ↦ (a, 0).
module Ext {ps} (L : Level ps) (p : _) (pos : Pos p) (Ip : Indep ps p) where
  open Level L
  open Embedding embedding
  open OrderedDomain K using (0#)
  open Lemmas K using (_<_; ≤-trans; ≤-reflexive)
  q = ι p
  0<q : 0# < q
  0<q = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (proj₁ pos)) , λ e → proj₂ pos (sym (ι-inj0 (sym e)))
  module S = Step K q 0<q (irr p Ip)
  open S.E using (emb; emb-⊕; emb-⊗; emb-≤)

  ext-step : StepData K (Level.K (next L p pos Ip)) embedding (Level.embedding (next L p pos Ip))
  ext-step = record
    { up = record { f = emb ; f-0 = refl ; f-1 = refl ; f-+ = λ x y → sym (emb-⊕ x y)
                  ; f-* = λ x y → sym (emb-⊗ x y) ; f-≤ = emb-≤ }
    ; up-ι = λ x → refl
    ; up-inj = λ x y h → cong proj₁ h
    ; split = λ { (a , b) → go a b (Lemmas._≟_ K b 0#) } }
    where
    go : ∀ a b → Dec (b ≡ 0#) → Dec (Σ (OrderedDomain.Carrier K) λ x → emb x ≡ (a , b))
    go a b (yes e) = yes (a , cong (a ,_) (sym e))
    go a b (no ne) = no (λ { (x , h) → ne (sym (cong proj₂ h)) })

ext-step′ : ∀ {ps} p (G : Good (p ∷ ps)) →
  StepData (Level.K (tower ps (proj₁ G))) (Level.K (tower (p ∷ ps) G))
           (Level.embedding (tower ps (proj₁ G))) (Level.embedding (tower (p ∷ ps) G))
ext-step′ {ps} p (G , pos , Ip) = Ext.ext-step (tower ps G) p pos Ip

------------------------------------------------------------------------
-- The primes up to n

Inv : ℕ → List ℕ → Set
Inv n ps = Distinct ps × All Prime ps × All (_≤ n) ps

step : ∀ n → Dec (Prime (suc n)) → List ℕ → List ℕ
step n (yes _) ps = suc n ∷ ps
step n (no _) ps = ps

-- primes up to n, largest first
P : ℕ → List ℕ
P zero = []
P (suc n) = step n (prime? (suc n)) (P n)

Inv-step : ∀ n (d : Dec (Prime (suc n))) ps → Inv n ps → Inv (suc n) (step n d ps)
Inv-step n (yes pf) ps (dist , pr , bd) =
  (All.map (λ {r} r≤n e → ℕP.<-irrefl (sym e) (s≤s r≤n)) bd , dist) , pf ∷ pr , ℕP.≤-refl ∷ All.map (λ h → ℕP.≤-trans h (ℕP.n≤1+n n)) bd
Inv-step n (no _) ps (dist , pr , bd) = dist , pr , All.map (λ h → ℕP.≤-trans h (ℕP.n≤1+n n)) bd

inv : ∀ n → Inv n (P n)
inv zero = tt , [] , []
inv (suc n) = Inv-step n (prime? (suc n)) (P n) (inv n)

Lvl : ∀ n → Level (map ℕ→ℚ (P n))
Lvl n = tower _ (good-primes (P n) (proj₁ (inv n)) (proj₁ (proj₂ (inv n))))

Gd : ∀ n d → Good (map ℕ→ℚ (step n d (P n)))
Gd n d = good-primes (step n d (P n)) (proj₁ (Inv-step n d (P n) (inv n))) (proj₁ (proj₂ (Inv-step n d (P n) (inv n))))

Lvl′ : ∀ n d → Level (map ℕ→ℚ (step n d (P n)))
Lvl′ n d = tower _ (Gd n d)

stepData : ∀ n d → StepData (Level.K (Lvl n)) (Level.K (Lvl′ n d)) (Level.embedding (Lvl n)) (Level.embedding (Lvl′ n d))
stepData n (yes pf) = ext-step′ {map ℕ→ℚ (P n)} (ℕ→ℚ (suc n)) (Gd n (yes pf))
stepData n (no _) = id-step _ _

chain : Chain
chain = record
  { D = λ n → Level.K (Lvl n)
  ; E = λ n → Level.embedding (Lvl n)
  ; up = λ n → StepData.up (stepData n (prime? (suc n)))
  ; up-ι = λ n → StepData.up-ι (stepData n (prime? (suc n)))
  ; up-inj = λ n → StepData.up-inj (stepData n (prime? (suc n)))
  ; split = λ n → StepData.split (stepData n (prime? (suc n))) }

------------------------------------------------------------------------
-- The union

module Union = Limit chain

Rad : OrderedDomain
Rad = Union.Lim-domain

Rad-embedding : Embedding Rad
Rad-embedding = Union.Lim-embedding
