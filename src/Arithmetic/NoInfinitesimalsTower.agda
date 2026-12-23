{-# OPTIONS --safe --without-K #-}
-- NoInfinitesimals for the radical tower ℚ[√p₁]…[√pₖ].
--
-- Let K be an ordered domain with ℚ embedded by ι, in which every element is
-- bounded above by some ι M (`Bounded`) and `NoInfinitesimals` holds. Then
-- both properties hold for K[√p] (Arithmetic.RadicalOrderOver), where
-- p > 0 is not a square in K.
--
-- Bounded. For x = a + b√p choose A, P, B with a ≤ ι A, p ≤ ι P, b² ≤ ι B and
-- put W = 1 + P₀B₀, C = A + W, where P₀ ≥ max(P,0), B₀ ≥ max(B,0). Then
-- ι C − a ≥ ι W ≥ 0 and p b² ≤ ι(P₀B₀) ≤ (ι W)² ≤ (ι C − a)², which is the
-- nonnegativity test T1 for ι C − x.
--
-- NoInfinitesimals. Let x ≥ 0 lie below ι q for all q > 0, and let y ≥ 0 be
-- x̄ = a − b√p or −x̄, bounded by ι M. Then x y = ± N with N = a² − p b² in K,
-- 0 ≤ x y ≤ ι ε · ι M for every ε > 0, hence N = 0 by NoInfinitesimals of K,
-- so x = 0 or y = 0, and y = 0 forces x = 0. No division in K is used; the
-- only division is q/M in ℚ.
module Arithmetic.NoInfinitesimalsTower where

open import Arithmetic.NoInfinitesimals using (NoInfinitesimals; ℚ-group; ℚ-noinf)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.RadicalOrderOver using (module Order)
open import Arithmetic.RadicalTowerOrder using (Level; Pos; Indep; Good; base; next; tower)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Arithmetic.RationalSquareOrder using () renaming (mul⁺ to ℚ-mul⁺)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; Positive) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Rational arithmetic

private
  -- a nonnegative upper bound
  nb : ∀ x → Σ[ r ∈ ℚ ] (0ℚ ≤ℚ r × x ≤ℚ r)
  nb x with Q.≤-total x 0ℚ
  ... | inj₁ x≤0 = 0ℚ , Q.≤-refl , x≤0
  ... | inj₂ 0≤x = x , 0≤x , Q.≤-refl

  0≤1 : 0ℚ ≤ℚ 1ℚ
  0≤1 = Q.nonNegative⁻¹ 1ℚ

  ww-id : ∀ t → (1ℚ +ℚ t) *ℚ (1ℚ +ℚ t) ≡ (1ℚ +ℚ t) +ℚ (1ℚ +ℚ t) *ℚ t
  ww-id = solve-∀

  -- T ≤ (1 + T)² for T ≥ 0
  t≤ww : ∀ t → 0ℚ ≤ℚ t → t ≤ℚ (1ℚ +ℚ t) *ℚ (1ℚ +ℚ t)
  t≤ww t 0≤t = Q.≤-trans t≤w (Q.≤-trans w≤w+ (Q.≤-reflexive (sym (ww-id t))))
    where
    t≤w : t ≤ℚ 1ℚ +ℚ t
    t≤w = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ t))) (Q.+-monoˡ-≤ t 0≤1)
    0≤w : 0ℚ ≤ℚ 1ℚ +ℚ t
    0≤w = Q.≤-trans 0≤t t≤w
    w≤w+ : 1ℚ +ℚ t ≤ℚ (1ℚ +ℚ t) +ℚ (1ℚ +ℚ t) *ℚ t
    w≤w+ = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (1ℚ +ℚ t)))) (Q.+-monoʳ-≤ (1ℚ +ℚ t) (ℚ-mul⁺ 0≤w 0≤t))

  -- q = ε M with ε > 0
  scale : ∀ M q → 0ℚ <ℚ M → 0ℚ <ℚ q → Σ[ ε ∈ ℚ ] (0ℚ <ℚ ε × ε *ℚ M ≡ q)
  scale M q 0<M 0<q = ε , Q.positive⁻¹ ε {{pε}} , eq
    where
    instance
      pM : Positive M
      pM = ℚ.positive 0<M
      pq : Positive q
      pq = ℚ.positive 0<q
      nzM : ℚ.NonZero M
      nzM = Q.pos⇒nonZero M
      p1/M : Positive (ℚ.1/ M)
      p1/M = Q.1/pos⇒pos M
    ε : ℚ
    ε = q *ℚ ℚ.1/ M
    pε : Positive ε
    pε = Q.pos*pos⇒pos q (ℚ.1/ M)
    eq : ε *ℚ M ≡ q
    eq = trans (Q.*-assoc q (ℚ.1/ M) M) (trans (cong (q *ℚ_) (Q.*-inverseˡ M)) (Q.*-identityʳ q))

------------------------------------------------------------------------
-- The step K ↦ K[√p]

Bounded : (K : OrderedDomain) → (ℚ → OrderedDomain.Carrier K) → Set
Bounded K ι = ∀ x → Σ[ M ∈ ℚ ] (x ≤ ι M)
  where open OrderedDomain K using (_≤_)

module Step (K : OrderedDomain) (E : Embedding K) (p : OrderedDomain.Carrier K)
  (0<p : Lemmas._<_ K (OrderedDomain.0# K) p)
  (irr : ∀ a b → OrderedDomain._*_ K a a ≡ OrderedDomain._*_ K p (OrderedDomain._*_ K b b) →
         a ≡ OrderedDomain.0# K × b ≡ OrderedDomain.0# K)
  where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open S using (solve; _:+_; _:*_; :-_; _:=_)
  module X = Order K
  module Ex = X.Ext p 0<p irr
  L : OrderedDomain
  L = Ex.extension
  module LL = Lemmas L
  open Ex using (R; _⊗_; _⊕_; ⊖_; emb; zeroR; emb-⊗; emb-⊖; emb-≤; _≤R_)

  ι′ : ℚ → R
  ι′ q = emb (ι q)

  nonneg-ι : ∀ {r} → 0ℚ ≤ℚ r → 0# ≤ ι r
  nonneg-ι h = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ h)

  emb-reflect : ∀ {m n} → emb m ≤R emb n → m ≤ n
  emb-reflect {m} {n} h with ≤-total m n
  ... | inj₁ m≤n = m≤n
  ... | inj₂ n≤m = ≤-reflexive (cong proj₁ (LL.≤-antisym {emb m} {emb n} h (emb-≤ n≤m)))

  neg-zero : ∀ {u} → - u ≡ 0# → u ≡ 0#
  neg-zero {u} h = trans (sym (+-identityʳ u)) (trans (cong (u +_) (sym h)) (+-inverseʳ u))

  ----------------------------------------------------------------
  -- Bounded

  bounded-core : ∀ a b A P B → a ≤ ι A → p ≤ ι P → b * b ≤ ι B →
    Σ[ C ∈ ℚ ] ((a , b) ≤R ι′ C)
  bounded-core a b A P B ha hp hb = C , inj₁ (0≤u , subst (λ t → p * t ≤ u * u) (sym bb) hsq)
    where
    P₀ = proj₁ (nb P)
    B₀ = proj₁ (nb B)
    T : ℚ
    T = P₀ *ℚ B₀
    W C : ℚ
    W = 1ℚ +ℚ T
    C = A +ℚ W
    0≤T : 0ℚ ≤ℚ T
    0≤T = ℚ-mul⁺ (proj₁ (proj₂ (nb P))) (proj₁ (proj₂ (nb B)))
    0≤W : 0ℚ ≤ℚ W
    0≤W = Q.≤-trans 0≤T (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ T))) (Q.+-monoˡ-≤ T (Q.nonNegative⁻¹ 1ℚ)))
    u : Carrier
    u = ι C + - a
    0≤ιW : 0# ≤ ι W
    0≤ιW = nonneg-ι 0≤W
    uid : u ≡ (ι A + - a) + ι W
    uid = trans (cong (_+ - a) (ι-+ A W)) (solve 3 (λ x y z → ((x :+ y) :+ (:- z)) := ((x :+ (:- z)) :+ y)) refl (ι A) (ι W) a)
    hu : ι W ≤ u
    hu = ≤-trans (≤-reflexive (sym (+-identityˡ (ι W)))) (≤-trans (+-monoˡ-≤ (ι W) (sub-nonneg ha)) (≤-reflexive (sym uid)))
    0≤u : 0# ≤ u
    0≤u = ≤-trans 0≤ιW hu
    p≤ : p ≤ ι P₀
    p≤ = ≤-trans hp (ι-≤ (proj₂ (proj₂ (nb P))))
    b≤ : b * b ≤ ι B₀
    b≤ = ≤-trans hb (ι-≤ (proj₂ (proj₂ (nb B))))
    hsq : p * (b * b) ≤ u * u
    hsq = ≤-trans (mul-mono (<⇒≤ 0<p) (square≥0 b) p≤ b≤)
      (≤-trans (≤-reflexive (sym (ι-* P₀ B₀)))
        (≤-trans (ι-≤ (t≤ww T 0≤T))
          (≤-trans (≤-reflexive (ι-* W W)) (sq-le 0≤ιW hu))))
    bb : (0# + - b) * (0# + - b) ≡ b * b
    bb = trans (cong (λ t → t * t) (+-identityˡ (- b))) (sq-neg b)

  bounded-ext : Bounded K ι → Bounded L ι′
  bounded-ext Bd (a , b) =
    bounded-core a b (proj₁ (Bd a)) (proj₁ (Bd p)) (proj₁ (Bd (b * b)))
      (proj₂ (Bd a)) (proj₂ (Bd p)) (proj₂ (Bd (b * b)))

  ----------------------------------------------------------------
  -- NoInfinitesimals

  -- x ≥ 0 below every ι′ q, y ≥ 0 below ι′ M, x y = emb n  ⟹  x y = 0.
  product-zero : (∀ x → (∀ q → 0ℚ <ℚ q → x ≤ ι q) → x ≤ 0#) →
    ∀ x y n M → 0ℚ <ℚ M → (∀ q → 0ℚ <ℚ q → x ≤R ι′ q) →
    zeroR ≤R x → zeroR ≤R y → y ≤R ι′ M → x ⊗ y ≡ emb n → x ⊗ y ≡ zeroR
  product-zero NI x y n M 0<M h 0≤x 0≤y y≤M e = LL.≤-antisym x⊗y≤0 0≤x⊗y
    where
    0≤x⊗y : zeroR ≤R (x ⊗ y)
    0≤x⊗y = OrderedDomain.mul⁺ L {x} {y} 0≤x 0≤y
    go : ∀ q ε → 0ℚ <ℚ ε → ε *ℚ M ≡ q → n ≤ ι q
    go q ε 0<ε εM = emb-reflect {n} {ι q} (subst (λ t → emb n ≤R emb t) (trans (sym (ι-* ε M)) (cong ι εM))
      (subst (_≤R_ (emb n)) (emb-⊗ (ι ε) (ι M)) (subst (λ t → t ≤R (ι′ ε ⊗ ι′ M)) e s1)))
      where
      s1 : (x ⊗ y) ≤R (ι′ ε ⊗ ι′ M)
      s1 = LL.mul-mono {x} {ι′ ε} {y} {ι′ M} 0≤x 0≤y (h ε 0<ε) y≤M
    n≤q : ∀ q → 0ℚ <ℚ q → n ≤ ι q
    n≤q q 0<q = go q (proj₁ sc) (proj₁ (proj₂ sc)) (proj₂ (proj₂ sc))
      where
      sc : Σ[ ε ∈ ℚ ] (0ℚ <ℚ ε × ε *ℚ M ≡ q)
      sc = scale M q 0<M 0<q
    x⊗y≤0 : (x ⊗ y) ≤R zeroR
    x⊗y≤0 = subst (_≤R zeroR) (sym e) (emb-≤ (NI n n≤q))

  conj : ∀ a b → (a , b) ⊗ (a , - b) ≡ emb (a * a + - (p * (b * b)))
  conj a b = cong₂ _,_
    (solve 3 (λ p a b → ((a :* a) :+ (p :* (b :* (:- b))))  := ((a :* a) :+ (:- (p :* (b :* b))))) refl p a b)
    (trans (solve 2 (λ a b → ((a :* (:- b)) :+ (b :* a)) := (a :+ (:- a))) refl a b) (+-inverseʳ a))

  conj⁻ : ∀ a b → (a , b) ⊗ ⊖ (a , - b) ≡ emb (- (a * a + - (p * (b * b))))
  conj⁻ a b = cong₂ _,_
    (solve 3 (λ p a b → ((a :* (:- a)) :+ (p :* (b :* (:- (:- b))))) := (:- ((a :* a) :+ (:- (p :* (b :* b)))))) refl p a b)
    (trans (solve 2 (λ a b → ((a :* (:- (:- b))) :+ (b :* (:- a))) := (a :+ (:- a))) refl a b) (+-inverseʳ a))

  noinf-ext : (∀ x → (∀ q → 0ℚ <ℚ q → x ≤ ι q) → x ≤ 0#) → Bounded K ι →
    ∀ x → (∀ q → 0ℚ <ℚ q → x ≤R ι′ q) → x ≤R zeroR
  noinf-ext NI Bd x@(a , b) h with LL.≤-total x zeroR
  ... | inj₁ x≤0 = x≤0
  ... | inj₂ 0≤x = split (LL.≤-total zeroR (a , - b))
    where
    from-prod : ∀ y n → (y ≡ zeroR → x ≡ zeroR) → zeroR ≤R y → x ⊗ y ≡ emb n → x ≤R zeroR
    from-prod y n ky 0≤y e = pick (product-zero NI x y n M′ 0<M′ h 0≤x 0≤y hM e)
      where
      Cy = bounded-ext Bd y
      C₀ = proj₁ (nb (proj₁ Cy))
      M′ : ℚ
      M′ = C₀ +ℚ 1ℚ
      0≤C₀ = proj₁ (proj₂ (nb (proj₁ Cy)))
      0<M′ : 0ℚ <ℚ M′
      0<M′ = Q.<-≤-trans (Q.positive⁻¹ 1ℚ) (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 1ℚ))) (Q.+-monoˡ-≤ 1ℚ 0≤C₀))
      C≤M′ : proj₁ Cy ≤ℚ M′
      C≤M′ = Q.≤-trans (proj₂ (proj₂ (nb (proj₁ Cy)))) (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ C₀))) (Q.+-monoʳ-≤ C₀ (Q.nonNegative⁻¹ 1ℚ)))
      hM : y ≤R ι′ M′
      hM = LL.≤-trans {y} {ι′ (proj₁ Cy)} {ι′ M′} (proj₂ Cy) (emb-≤ (ι-≤ C≤M′))
      pick : x ⊗ y ≡ zeroR → x ≤R zeroR
      pick z = pick′ (OrderedDomain.no-zero-divisors L {x} {y} z)
        where
        pick′ : x ≡ zeroR ⊎ y ≡ zeroR → x ≤R zeroR
        pick′ (inj₁ x0) = LL.≤-reflexive {x} {zeroR} x0
        pick′ (inj₂ y0) = LL.≤-reflexive {x} {zeroR} (ky y0)
    split : (zeroR ≤R (a , - b)) ⊎ ((a , - b) ≤R zeroR) → x ≤R zeroR
    split (inj₁ 0≤y) = from-prod (a , - b) _ k₁ 0≤y (conj a b)
      where
      k₁ : (a , - b) ≡ zeroR → x ≡ zeroR
      k₁ z = cong₂ _,_ (cong proj₁ z) (neg-zero (cong proj₂ z))
    split (inj₂ y≤0) = from-prod (⊖ (a , - b)) _ k₂ (LL.neg-nonneg {a , - b} y≤0) (conj⁻ a b)
      where
      k₂ : ⊖ (a , - b) ≡ zeroR → x ≡ zeroR
      k₂ z = cong₂ _,_ (neg-zero (cong proj₁ z)) (neg-zero (neg-zero (cong proj₂ z)))

------------------------------------------------------------------------
-- Induction along the tower

NB : ∀ {ps} → Level ps → Set
NB L = (∀ x → (∀ q → 0ℚ <ℚ q → x ≤ ι q) → x ≤ 0#) × Bounded K ι
  where
  open Level L using (K; embedding)
  open Embedding embedding using (ι)
  open OrderedDomain K using (_≤_; 0#)

base-NB : NB base
base-NB = ℚ-noinf , (λ x → x , Q.≤-refl)

next-NB : ∀ {ps} (L : Level ps) p (pos : Pos p) (Ip : Indep ps p) → NB L → NB (next L p pos Ip)
next-NB {ps} L p pos Ip (NI , Bd) = Step.noinf-ext K embedding q 0<q (irr p Ip) NI Bd , Step.bounded-ext K embedding q 0<q (irr p Ip) Bd
  where
  open Level L
  open Embedding embedding
  open OrderedDomain K using (0#)
  open Lemmas K using (_<_; ≤-trans; ≤-reflexive)
  q = ι p
  0<q : 0# < q
  0<q = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (proj₁ pos)) , λ e → proj₂ pos (sym (ι-inj0 (sym e)))

tower-NB : ∀ ps (G : Good ps) → NB (tower ps G)
tower-NB []       _             = base-NB
tower-NB (p ∷ ps) (G , pos , Ip) = next-NB (tower ps G) p pos Ip (tower-NB ps G)

-- Every tower level satisfies NoInfinitesimals and is bounded by rationals.
radical-noinf : ∀ ps (G : Good ps) →
  NoInfinitesimals (Lengths.group (Level.K (tower ps G)) (Level.embedding (tower ps G)))
                   (Embedding.ι (Level.embedding (tower ps G)))
radical-noinf ps G = proj₁ (tower-NB ps G)

radical-bounded : ∀ ps (G : Good ps) → Bounded (Level.K (tower ps G)) (Embedding.ι (Level.embedding (tower ps G)))
radical-bounded ps G = proj₂ (tower-NB ps G)
