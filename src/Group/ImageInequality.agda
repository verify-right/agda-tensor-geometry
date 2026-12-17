{-# OPTIONS --safe --without-K #-}

module Group.ImageInequality where

open import Level using (0ℓ)
open import Algebra.Bundles using (Group)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Nat.Base using (ℕ; _*_; _≤_; z≤n)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
import Data.List.Relation.Unary.Any as Any
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.Finite using
  (Finite; module Map; does-true; same-does; total-swap; total-mono; total-scaleʳ; count-absent; total-zero)
open import Probability.FixedWeight using (count-total)
import Probability.FiniteGroupHomomorphism as FiniteHom
open import Group.SuccessiveObservations using (module Exists; module Observe)

private
  ind : Bool → ℕ
  ind x = if x then 1 else 0

  true-of : ∀ {ℓ} {P : Set ℓ} (p : Dec P) → P → does p ≡ true
  true-of (yes _) _ = refl
  true-of (no n) p = ⊥-elim (n p)

  both : ∀ {p q} → p ≡ true → q ≡ true → p ∧ q ≡ true
  both refl refl = refl

  separate : ∀ p q → p ∧ q ≡ true → p ≡ true × q ≡ true
  separate true true _ = refl , refl

  ind-mono : ∀ p q → (p ≡ true → q ≡ true) → ind p ≤ ind q
  ind-mono false q _ = z≤n
  ind-mono true q implication rewrite implication refl = ℕ.≤-refl

module ImageKernel {ℓ ℓ′}
  (A : Group 0ℓ ℓ) (B : Group 0ℓ ℓ′)
  (FA : Finite (Group.setoid A)) (FB : Finite (Group.setoid B))
  (f : Group.Carrier A → Group.Carrier B)
  (f-cong : ∀ {x y} → Group._≈_ A x y → Group._≈_ B (f x) (f y))
  (f-hom : ∀ x y → Group._≈_ B (f (Group._∙_ A x y)) (Group._∙_ B (f x) (f y))) where

  private
    module A = Group A
    module B = Group B
    module FA = Finite FA
    module FB = Finite FB
    module E = Exists A.setoid FA
    module H = FiniteHom.Hom A B FA FB f f-cong f-hom
    module F = Map FA FB f

  over : B.Carrier → A.Carrier → Bool
  over b a = does (f a FB.≟ b)

  over-invariant : ∀ b → E.Invariant (over b)
  over-invariant b {x} {y} e = same-does
    (λ h → B.trans (B.sym (f-cong e)) h) (λ h → B.trans (f-cong e) h)
    (f x FB.≟ b) (f y FB.≟ b)

  imageSize kernelSize : ℕ
  imageSize = FB.sum (λ b → ind (E.ex (over b)))
  kernelSize = F.fibre B.ε

  image-kernel : imageSize * kernelSize ≡ FA.size
  image-kernel = trans (sym (total-scaleʳ kernelSize (λ b → ind (E.ex (over b))) FB.elements))
    (trans (FB.sum-cong (λ b → sym (fibre-size b))) F.fibres-total)
    where
    fibre-size : ∀ b → F.fibre b ≡ ind (E.ex (over b)) * kernelSize
    fibre-size b with E.ex (over b) in seen
    ... | true with E.ex-elim (over b) seen
    ...   | x , x-seen =
      trans (sym (F.fibre-respects (does-true (f x FB.≟ b) x-seen)))
        (trans (H.fibre-image x) (sym (ℕ.*-identityˡ kernelSize)))
    fibre-size b | false = count-absent (λ x → f x FB.≟ b) FA.elements λ found →
      absent (E.any⇒pos (over b) FA.elements (Any.map
        (λ {x} h → true-of (f x FB.≟ b) h) found))
      where
      absent : E.ex (over b) ≡ true → ⊥
      absent p with trans (sym seen) p
      ... | ()

module Composition {ℓA ℓB ℓC}
  (A : Group 0ℓ ℓA) (B : Group 0ℓ ℓB) (C : Group 0ℓ ℓC)
  (FA : Finite (Group.setoid A)) (FB : Finite (Group.setoid B)) (FC : Finite (Group.setoid C))
  (f : Group.Carrier A → Group.Carrier B)
  (f-cong : ∀ {x y} → Group._≈_ A x y → Group._≈_ B (f x) (f y))
  (f-hom : ∀ x y → Group._≈_ B (f (Group._∙_ A x y)) (Group._∙_ B (f x) (f y)))
  (g : Group.Carrier B → Group.Carrier C)
  (g-cong : ∀ {x y} → Group._≈_ B x y → Group._≈_ C (g x) (g y))
  (g-hom : ∀ x y → Group._≈_ C (g (Group._∙_ B x y)) (Group._∙_ C (g x) (g y))) where

  private
    module A = Group A
    module B = Group B
    module C = Group C
    module FB = Finite FB
    module FC = Finite FC
    module E = Exists A.setoid FA
    module F = ImageKernel A B FA FB f f-cong f-hom
    module G = ImageKernel B C FB FC g g-cong g-hom

    composite : A.Carrier → C.Carrier
    composite x = g (f x)
    composite-cong : ∀ {x y} → x A.≈ y → composite x C.≈ composite y
    composite-cong e = g-cong (f-cong e)
    composite-hom : ∀ x y → composite (x A.∙ y) C.≈ (composite x C.∙ composite y)
    composite-hom x y = C.trans (g-cong (f-hom x y)) (g-hom (f x) (f y))

    module Pair = Observe A C B FA FC FB composite composite-cong composite-hom f f-cong f-hom

    pair-invariant : ∀ c b → E.Invariant (Pair.Pair c b)
    pair-invariant c b {x} {y} e = cong₂ _∧_
      (same-does (λ p → C.trans (C.sym (composite-cong e)) p) (λ p → C.trans (composite-cong e) p)
        (composite x FC.≟ c) (composite y FC.≟ c))
      (F.over-invariant b e)

    image-f : B.Carrier → Bool
    image-f b = E.ex (F.over b)

    seen-graph : ∀ c b → Pair.seen c b ≡ (image-f b ∧ does (g b FC.≟ c))
    seen-graph c b = boolean-ext _ _ forward backward
      where
      boolean-ext : ∀ p q → (p ≡ true → q ≡ true) → (q ≡ true → p ≡ true) → p ≡ q
      boolean-ext true q forward _ = sym (forward refl)
      boolean-ext false true _ backward with backward refl
      ... | ()
      boolean-ext false false _ _ = refl

      forward : Pair.seen c b ≡ true → image-f b ∧ does (g b FC.≟ c) ≡ true
      forward s with E.ex-elim (Pair.Pair c b) s
      ... | x , p =
        let gc , fb = separate (does (composite x FC.≟ c)) (F.over b x) p
        in both (E.ex-intro (F.over b) (F.over-invariant b) x fb)
          (true-of (g b FC.≟ c) (C.trans (C.sym (g-cong (does-true (f x FB.≟ b) fb)))
            (does-true (composite x FC.≟ c) gc)))

      backward : image-f b ∧ does (g b FC.≟ c) ≡ true → Pair.seen c b ≡ true
      backward p with separate (image-f b) (does (g b FC.≟ c)) p
      ... | im , gc with E.ex-elim (F.over b) im
      ...   | x , fb = E.ex-intro (Pair.Pair c b) (pair-invariant c b) x (both
        (true-of (composite x FC.≟ c) (C.trans (g-cong (does-true (f x FB.≟ b) fb))
          (does-true (g b FC.≟ c) gc))) fb)

    graph-cardinality : Pair.|im-fg| ≡ F.imageSize
    graph-cardinality =
      trans (total-swap (λ c b → ind (Pair.seen c b)) FC.elements FB.elements)
        (FB.sum-cong (λ b → trans (FC.sum-cong (λ c → cong ind (seen-graph c b))) (pick-one b)))
      where
      pick-one : ∀ b → FC.sum (λ c → ind (image-f b ∧ does (g b FC.≟ c))) ≡ ind (image-f b)
      pick-one b with image-f b
      ... | true = FC.pick (λ _ → 1) (λ _ → refl) (g b)
      ... | false = total-zero FC.elements

    restricted-kernel-bound : Pair.|g-ker-f| ≤ G.kernelSize
    restricted-kernel-bound = subst (Pair.|g-ker-f| ≤_) (sym (count-total (λ b → does (g b FC.≟ C.ε)) FB.elements))
      (total-mono point FB.elements)
      where
      point : ∀ b → ind (Pair.seen C.ε b) ≤ ind (does (g b FC.≟ C.ε))
      point b = ind-mono _ _ λ p → proj₂ (separate _ _ (trans (sym (seen-graph C.ε b)) p))

  image-factors : F.imageSize ≡ Pair.|im-f| * Pair.|g-ker-f|
  image-factors = trans (sym graph-cardinality) Pair.successive

  image-inequality : G.imageSize * F.imageSize ≤ FB.size * Pair.|im-f|
  image-inequality =
    subst₂≤ (sym (trans (cong (G.imageSize *_) image-factors) (reorder Pair.|g-ker-f|)))
      (cong (_* Pair.|im-f|) G.image-kernel)
      (ℕ.*-mono-≤ (ℕ.*-monoʳ-≤ G.imageSize restricted-kernel-bound) ℕ.≤-refl)
    where
    reorder : ∀ k → G.imageSize * (Pair.|im-f| * k) ≡ (G.imageSize * k) * Pair.|im-f|
    reorder k = trans (cong (G.imageSize *_) (ℕ.*-comm Pair.|im-f| k)) (sym (ℕ.*-assoc G.imageSize k Pair.|im-f|))

    subst₂≤ : ∀ {a b c d} → a ≡ c → b ≡ d → a ≤ b → c ≤ d
    subst₂≤ refl refl p = p
