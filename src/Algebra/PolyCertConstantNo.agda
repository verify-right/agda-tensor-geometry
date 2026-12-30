{-# OPTIONS --safe --without-K #-}
-- A cone cannot represent a negative natural.
--
-- If a cone element is −⟨d⟩ for d ≥ 1, `PolyCertEval.cone-rep` supplies L and Z with
-- Z ≲ L and (L , Z) equal in the Grothendieck ring to (0 , ⟨d⟩). The slack s of that
-- equality gives Z + s ≈ L + ⟨d⟩ + s. Then W = Z + s satisfies W + ⟨d⟩ ≲ W, and by
-- induction W + ⟨n d⟩ ≲ W. Zero is least and `bounded` supplies W ≲ ⟨M⟩. Taking
-- n = M + 1 contradicts `natCast-reflects`, because ⟨M+1⟩ ≲ ⟨M⟩.
-- The query row ι V − ι U is not used. A constant right-hand side is impossible;
-- a refutation that moves a positive class from V to U is a different identity.
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast)
open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _*_; z≤n; nonZero)
open import Data.Nat.Properties using (1+n≰n; m≤m*n; *-zeroˡ)
open import Data.Empty using (⊥)
open import Data.Product.Base using (proj₁; proj₂; _,_)
open import Level using (_⊔_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (cong; subst) renaming (sym to ≡-sym)

module Algebra.PolyCertConstantNo {c ℓ ℓ′} (R : CommutativeSemiring c ℓ)
  {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
  (S : IsStrassenPreorder R _≲_)
  (zero-least : ∀ a → CommutativeSemiring.0# R ≲ a) where

open CommutativeSemiring R
open IsStrassenPreorder S
nat = natCast R
open import Algebra.AsymptoticComparison using (natCast-+)
open import Relation.Binary.Reasoning.Setoid setoid

import Algebra.PolyCertEval as PCE
-- The evaluation module is unparameterized. Its anonymous section is lifted, so each
-- name takes R, the preorder and, for a cone, the variable supply.
G = PCE.G R S
_≈ᴳ_ = PCE._≈ᴳ_ R S
-ᴳ_ = PCE.-ᴳ_ R S
natG = PCE.natG R S
≈ᴳ-sym = PCE.≈ᴳ-sym R S
≈ᴳ-trans = PCE.≈ᴳ-trans R S
neg-cong = PCE.neg-cong R S
ι-nat = PCE.ι-nat R S
ConeG = PCE.ConeG R S {I = ⊥} (λ ()) (λ ())
Rep = PCE.Rep R S
cone-rep = PCE.cone-rep R S {I = ⊥} (λ ()) (λ ())

-- No cone over the empty supply of variables represents −⟨suc d⟩.
no-constant-neg : ∀ {d} {Γ : G → Set (c ⊔ ℓ ⊔ ℓ′)} {g}
                → ConeG Γ g
                → (∀ {p} → Γ p → Rep p)
                → g ≈ᴳ (-ᴳ natG (suc d))
                → ⊥
no-constant-neg {d} cone rows g≈ =
  1+n≰n {M} (natCast-reflects {n = suc M} {m = M} step)
  where
  open PCE.Rep (cone-rep rows cone)
  nd = nat (suc d)
  neg≈ : (-ᴳ natG (suc d)) ≈ᴳ (0# , nd)
  neg≈ = neg-cong (ι-nat (suc d))
  pair≈ : (L , Z) ≈ᴳ (0# , nd)
  pair≈ = ≈ᴳ-trans (≈ᴳ-sym eq) (≈ᴳ-trans g≈ neg≈)
  s = proj₁ pair≈
  raw = proj₂ pair≈
  Zs≈ : (Z + s) ≈ ((L + nd) + s)
  Zs≈ = begin
    Z + s            ≈⟨ sym (+-congʳ (+-identityˡ Z)) ⟩
    (0# + Z) + s     ≈⟨ sym raw ⟩
    (L + nd) + s     ∎
  W = Z + s
  W+d≲W : (W + nd) ≲ W
  W+d≲W = ≲-trans (≲-reflexive shift) (≲-trans (add-mono (add-mono Z≲L ≲-refl) ≲-refl) (≲-reflexive (sym Zs≈)))
    where
    shift : (W + nd) ≈ ((Z + nd) + s)
    shift = begin
      (Z + s) + nd   ≈⟨ +-assoc Z s nd ⟩
      Z + (s + nd)   ≈⟨ +-congˡ (+-comm s nd) ⟩
      Z + (nd + s)   ≈⟨ sym (+-assoc Z nd s) ⟩
      (Z + nd) + s   ∎
  mul≲ : ∀ n → (W + nat (n ℕ.* suc d)) ≲ W
  mul≲ ℕ.zero = subst (λ n → (W + nat n) ≲ W) (≡-sym (*-zeroˡ (suc d))) (≲-reflexive (+-identityʳ W))
  mul≲ (suc n) = ≲-trans (≲-reflexive (re n)) (≲-trans (add-mono W+d≲W ≲-refl) (mul≲ n))
    where
    re : ∀ n → (W + nat (suc n ℕ.* suc d)) ≈ ((W + nd) + nat (n ℕ.* suc d))
    re n = begin
      W + nat (suc d ℕ.+ n ℕ.* suc d) ≈⟨ +-congˡ (natCast-+ R (suc d) (n ℕ.* suc d)) ⟩
      W + (nd + nat (n ℕ.* suc d))    ≈⟨ sym (+-assoc W nd (nat (n ℕ.* suc d))) ⟩
      (W + nd) + nat (n ℕ.* suc d)    ∎
  M = proj₁ (bounded W)
  W≲M : W ≲ nat M
  W≲M = proj₂ (bounded W)
  nat≲W+ : ∀ n → nat n ≲ (W + nat n)
  nat≲W+ n = ≲-trans (≲-reflexive (sym (+-identityˡ (nat n)))) (add-mono (zero-least W) ≲-refl)
  k = suc M ℕ.* suc d
  k≥ : suc M ℕ.≤ k
  k≥ = m≤m*n (suc M) (suc d) {{nonZero}}
  step : nat (suc M) ≲ nat M
  step = ≲-trans (nat≲W+ (suc M))
       (≲-trans (add-mono ≲-refl (natCast-monotone k≥))
       (≲-trans (mul≲ (suc M)) W≲M))
