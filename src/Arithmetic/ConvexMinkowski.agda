{-# OPTIONS --safe --without-K #-}
-- Minkowski sums of convex hulls, zonotopes and support functions, in any
-- rational module.
--
-- With  Sum A B = { a ⊕ b | a ∈ A, b ∈ B }  :
--
--   conv-sum⁺ / conv-sum⁻   conv A + conv B = conv (A + B)      (product weights
--                           are avoided: translate each generator of A by a
--                           combination of B, then flatten)
--   zono→conv / conv→zono   Σᵢ [0, eᵢ] = conv (subset sums of e₁,…,e_m)
--                           where Σ is the iterated Minkowski sum of segments
--   sup-*                   support values (maximum of a function h on a set)
--                           of images, Minkowski sums, hulls and inclusions
--
-- Standard: Schneider, Convex Bodies: The Brunn–Minkowski Theory, Thm 1.7.1
-- (the hull of a sum) and Section 3.5 (zonotopes).
module Arithmetic.ConvexMinkowski where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexClipTransport using (QModule; Linear)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

module Mink (M : QModule) where
  open QModule M
  open Calc M

  Sum : (P → Set) → (P → Set) → P → Set
  Sum A B z = Σ P λ a → Σ P λ b → A a × B b × a ⊕ b ≡ z

  ---------------------------------------------------------------------
  -- conv A + conv B ⊆ conv (A + B)

  conv-sum⁺ : ∀ {A B x y} → Conv A x → Conv B y → Conv (Sum A B) (x ⊕ y)
  conv-sum⁺ {A} {B} {x} {y} cx cy =
    subst (Conv (Sum A B)) (⊕-comm y x) (conv-bind (y ⊕_) (translate-law y) h cx)
    where
    h : ∀ {p} → A p → Conv (Sum A B) (y ⊕ p)
    h {p} ap = subst (Conv (Sum A B)) (⊕-comm p y)
      (conv-mono (λ { {z} (q , mb , e) → p , q , ap , mb , e }) (conv-translate p cy))

  ---------------------------------------------------------------------
  -- conv (A + B) ⊆ conv A + conv B

  private
    pa : ∀ {A B} → List (Item (Sum A B)) → List (Item A)
    pa [] = []
    pa (item s n p (a , b , ma , mb , e) ∷ r) = item s n a ma ∷ pa r

    pb : ∀ {A B} → List (Item (Sum A B)) → List (Item B)
    pb [] = []
    pb (item s n p (a , b , ma , mb , e) ∷ r) = item s n b mb ∷ pb r

    mass-pa : ∀ {A B} (ws : List (Item (Sum A B))) → mass (pa ws) ≡ mass ws
    mass-pa [] = refl
    mass-pa (item s n p (a , b , ma , mb , e) ∷ r) = cong (s +_) (mass-pa r)

    mass-pb : ∀ {A B} (ws : List (Item (Sum A B))) → mass (pb ws) ≡ mass ws
    mass-pb [] = refl
    mass-pb (item s n p (a , b , ma , mb , e) ∷ r) = cong (s +_) (mass-pb r)

    ⟦pa⟧⊕⟦pb⟧ : ∀ {A B} (ws : List (Item (Sum A B))) → ⟦ pa ws ⟧ ⊕ ⟦ pb ws ⟧ ≡ ⟦ ws ⟧
    ⟦pa⟧⊕⟦pb⟧ [] = ⊕-identityˡ 𝟎
    ⟦pa⟧⊕⟦pb⟧ (item s n p (a , b , ma , mb , e) ∷ r) =
      trans (interchange (s ⊙ a) ⟦ pa r ⟧ (s ⊙ b) ⟦ pb r ⟧)
        (cong₂ _⊕_ (trans (sym (⊙-distribˡ s a b)) (cong (s ⊙_) e)) (⟦pa⟧⊕⟦pb⟧ r))

  conv-sum⁻ : ∀ {A B z} → Conv (Sum A B) z →
    Σ P λ x → Σ P λ y → Conv A x × Conv B y × x ⊕ y ≡ z
  conv-sum⁻ (ws , m , e) =
    ⟦ pa ws ⟧ , ⟦ pb ws ⟧ , (pa ws , trans (mass-pa ws) m , refl) , (pb ws , trans (mass-pb ws) m , refl)
    , trans (⟦pa⟧⊕⟦pb⟧ ws) e

  ---------------------------------------------------------------------
  -- Zonotopes

  Pair : P → P → Set
  Pair e z = z ≡ 𝟎 ⊎ z ≡ e

  -- Σ [0, eᵢ], iterated Minkowski sum of segments
  Zono : List P → P → Set
  Zono [] z = z ≡ 𝟎
  Zono (e ∷ es) = Sum (Conv (Pair e)) (Zono es)

  subsetSums : List P → List P
  subsetSums [] = 𝟎 ∷ []
  subsetSums (e ∷ es) = subsetSums es ++ map (e ⊕_) (subsetSums es)

  SS : List P → P → Set
  SS es z = z ∈ subsetSums es

  private
    incl⁺ : ∀ e es {z} → Sum (Pair e) (SS es) z → SS (e ∷ es) z
    incl⁺ e es (a , b , inj₁ a0 , b∈ , eq) =
      ∈-++⁺ˡ (subst (_∈ subsetSums es) (sym (trans (sym eq) (trans (cong (_⊕ b) a0) (⊕-identityˡ b)))) b∈)
    incl⁺ e es (a , b , inj₂ ae , b∈ , eq) =
      ∈-++⁺ʳ _ (subst (_∈ map (e ⊕_) (subsetSums es)) (sym (trans (sym eq) (cong (_⊕ b) ae)))
                      (∈-map⁺ (e ⊕_) b∈))

    incl⁻ : ∀ e es {z} → SS (e ∷ es) z → Sum (Pair e) (SS es) z
    incl⁻ e es {z} m with ∈-++⁻ (subsetSums es) m
    ... | inj₁ z∈ = 𝟎 , z , inj₁ refl , z∈ , ⊕-identityˡ z
    ... | inj₂ z∈ with ∈-map⁻ (e ⊕_) z∈
    ...   | s , s∈ , eq = e , s , inj₂ refl , s∈ , sym eq

  -- The hull of a single point is that point.
  conv-point : ∀ {W c z} → (∀ {p} → W p → p ≡ c) → Conv W z → z ≡ c
  conv-point {W} {c} h (ws , m , e) = trans (sym e) (trans (all-c ws) (trans (cong (_⊙ c) m) (⊙-one c)))
    where
    all-c : ∀ (ws : List (Item W)) → ⟦ ws ⟧ ≡ mass ws ⊙ c
    all-c [] = sym (⊙-zero c)
    all-c (i ∷ r) = trans (cong₂ _⊕_ (cong (w i ⊙_) (h (mem i))) (all-c r)) (sym (⊙-distribʳ (w i) (mass r) c))

  -- Theorem. Σ [0, eᵢ] ⊆ conv (subset sums).
  zono→conv : ∀ es {z} → Zono es z → Conv (SS es) z
  zono→conv [] {z} e = gen (here e)
  zono→conv (e ∷ es) (x , y , cx , cy , eq) =
    subst (Conv (SS (e ∷ es))) eq (conv-mono (incl⁺ e es) (conv-sum⁺ cx (zono→conv es cy)))

  -- Theorem. conv (subset sums) ⊆ Σ [0, eᵢ].
  conv→zono : ∀ es {z} → Conv (SS es) z → Zono es z
  conv→zono [] c = conv-point (λ { (here eq) → eq }) c
  conv→zono (e ∷ es) c with conv-sum⁻ (conv-mono (incl⁻ e es) c)
  ... | x , y , cx , cy , eq = x , y , cx , conv→zono es cy , eq

  ---------------------------------------------------------------------
  -- Support values.  IsSup W h c : c is the maximum of h on W.

  IsSup : (P → Set) → (P → ℚ) → ℚ → Set
  IsSup W h c = (∀ {p} → W p → h p ≤ c) × Σ P λ p → W p × h p ≡ c

  -- images: the support of g[W] for h is the support of W for h ∘ g.
  -- (Translation, scaling and reflection are instances of g.)
  sup-image : ∀ {W h c} (g : P → P) → IsSup W (λ p → h (g p)) c → IsSup (Image g W) h c
  sup-image g (ub , p , m , e) =
    (λ { (q , mq , refl) → ub mq }) , g p , (p , m , refl) , e

  sup-image⁻ : ∀ {W h c} (g : P → P) → IsSup (Image g W) h c → IsSup W (λ p → h (g p)) c
  sup-image⁻ g (ub , z , (p , m , refl) , e) = (λ {q} mq → ub (q , mq , refl)) , p , m , e

  -- Minkowski sums add support values of additive h.
  sup-sum : ∀ {A B h c d} → (∀ a b → h (a ⊕ b) ≡ h a + h b) →
    IsSup A h c → IsSup B h d → IsSup (Sum A B) h (c + d)
  sup-sum {h = h} add (uba , a , ma , ea) (ubb , b , mb , eb) =
    (λ { (a′ , b′ , ma′ , mb′ , refl) → Q.≤-trans (Q.≤-reflexive (add a′ b′)) (Q.+-mono-≤ (uba ma′) (ubb mb′)) })
    , a ⊕ b , (a , b , ma , mb , refl) , trans (add a b) (cong₂ _+_ ea eb)

  -- monotonicity in the set
  sup-mono : ∀ {W V h c d} → (∀ {p} → W p → V p) → IsSup W h c → IsSup V h d → c ≤ d
  sup-mono sub (_ , p , m , e) (ubv , _) = Q.≤-trans (Q.≤-reflexive (sym e)) (ubv (sub m))

  -- a linear function has the same support value on a set and on its hull
  module Hull (L : Linear M) where
    open Linear L

    ℓ-bound : ∀ {W c} → (∀ {p} → W p → ℓ p ≤ c) → ∀ ws → mass ws ≡ 1ℚ → ℓ ⟦ ws ⟧ ≤ c
    ℓ-bound {W} {c} ub ws m1 = Q.≤-trans (go ws) (Q.≤-reflexive (trans (cong (c *_) m1) (Q.*-identityʳ c)))
      where
      go : ∀ (ws : List (Item W)) → ℓ ⟦ ws ⟧ ≤ c * mass ws
      go [] = Q.≤-reflexive (trans ℓ-𝟎 (sym (Q.*-zeroʳ c)))
      go (i ∷ r) = Q.≤-trans (Q.≤-reflexive (trans (ℓ-⊕ _ _) (cong₂ _+_ (ℓ-⊙ (w i) (pt i)) refl)))
        (Q.≤-trans (Q.+-mono-≤ (Q.*-monoˡ-≤-nonNeg (w i) {{nonNegative (nn i)}} (ub (mem i))) (go r))
                   (Q.≤-reflexive (lem (w i) c (mass r))))
        where
        lem : ∀ s c m → s * c + c * m ≡ c * (s + m)
        lem = solve-∀

    sup-conv : ∀ {W c} → IsSup W ℓ c → IsSup (Conv W) ℓ c
    sup-conv (ub , p , m , e) =
      (λ { (ws , m1 , refl) → ℓ-bound ub ws m1 }) , p , gen m , e
