{-# OPTIONS --safe --without-K #-}
-- Subdivide each rational interval [1,M] into b equal parts, using the
-- integral endpoints b + j(M−1) in scaled coordinates. The leaf callback
-- receives the corner and proofs of both box inequalities in the current
-- cone. PolyCertTree.run eliminates all temporary rows bottom up.
module Algebra.PolyCertSubdivision where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.StrassenPreorder using (natCast)
open import Algebra.AsymptoticComparison using (natCast-*)
open import Algebra.PolyCertCone using (Cone; Ref; old; new; row; add; mulN; resp; nn-nat)
open import Algebra.PolyCertGrid using (cut-neg)
open import Algebra.PolyCertLeaf using (nat-in)
open import Algebra.PolyCertTree using (Tree; cut; leaf; run; Cone-mono)
open import Data.Nat.Base using (ℕ; suc; _≤_; _∸_) renaming (zero to z; _+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as N
import Data.Fin.Base as F
open import Data.Sum.Base using (_⊎_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Level using (_⊔_)
open import Relation.Binary.PropositionalEquality.Core as P using (_≡_)

module _ {c ℓ p} (K : CommutativeRing c ℓ) {I : Set}
         (xv : I → CommutativeRing.Carrier K) (Pt : Set p) where
  open CommutativeRing K
  open import Algebra.Properties.Ring ring using (x[y-z]≈xy-xz)
  private
    nat = natCast commutativeSemiring
    Rows = Carrier → Set (c ⊔ ℓ)
    C = Cone K xv
    Tr = Tree K xv Pt
    cast : ∀ {i j} → i ≡ j → nat i ≈ nat j
    cast P.refl = refl

    -- Peel one interval at a time. The endpoint stays fixed while the
    -- remaining number of intervals decreases from suc n to n.
    strip : ∀ {Γ : Rows} (y : Carrier) b h e t n → b ≤ t →
      t +ₙ suc n *ₙ h ≡ e → C Γ (y - nat t) → C Γ (nat e - y) →
      (∀ {Δ : Rows} → (∀ {g} → Γ g → Δ g) → ∀ u → b ≤ u → u ≤ e →
        C Δ (y - nat u) → C Δ (nat (u +ₙ h) - y) → Tr Δ) → Tr Γ
    strip y b h e t z lb end lo hi next =
      next (λ r → r) t lb (N.≤-trans (N.m≤m+n t h) (N.≤-reflexive eq)) lo
        (resp (+-congʳ (sym (cast eq))) hi)
      where
      eq : t +ₙ h ≡ e
      eq = P.trans (P.cong (t +ₙ_) (P.sym (N.+-identityʳ h))) end
    strip y b h e t (suc n) lb end lo hi next =
      cut (y - nat u)
        (strip y b h e u n (N.≤-trans lb (N.m≤m+n t h)) eq
          (row (new refl)) (Cone-mono K xv Pt old hi)
          (λ inc → next (λ r → inc (old r))))
        (next old t lb (N.≤-trans (N.m≤m+n t _) (N.≤-reflexive end))
          (Cone-mono K xv Pt old lo) (row (new (sym (cut-neg K xv Pt y u)))))
      where
      u = t +ₙ h
      eq : u +ₙ suc n *ₙ h ≡ e
      eq = P.trans (N.+-assoc t h (suc n *ₙ h)) end

    grid : ∀ {Γ : Rows} (y : I → Carrier) b h e → 1 ≤ b → b +ₙ b *ₙ h ≡ e →
      (∀ i → C Γ (y i - nat b)) → (∀ i → C Γ (nat e - y i)) →
      ∀ {n} (is : Vec I n) →
      (∀ {Δ : Rows} → (∀ {g} → Γ g → Δ g) → (T : Vec ℕ n) →
        (∀ j → b ≤ lookup T j) → (∀ j → lookup T j ≤ e) →
        (∀ j → C Δ (y (lookup is j) - nat (lookup T j))) →
        (∀ j → C Δ (nat (lookup T j +ₙ h) - y (lookup is j))) →
        Pt ⊎ Ref K xv Δ) → Tr Γ
    grid y b h e pos end lo hi [] finish =
      leaf (finish (λ r → r) [] (λ ()) (λ ()) (λ ()) (λ ()))
    grid y (suc k) h e pos end lo hi (i ∷ is) finish =
      strip (y i) (suc k) h e (suc k) k N.≤-refl end (lo i) (hi i)
        λ inc u lb ub lower upper →
        grid y (suc k) h e pos end
          (λ j → Cone-mono K xv Pt inc (lo j)) (λ j → Cone-mono K xv Pt inc (hi j)) is
          λ ext T lbs ubs lowers uppers →
          finish (λ r → ext (inc r)) (u ∷ T)
            (λ { F.zero → lb ; (F.suc j) → lbs j })
            (λ { F.zero → ub ; (F.suc j) → ubs j })
            (λ { F.zero → Cone-mono K xv Pt ext lower ; (F.suc j) → lowers j })
            (λ { F.zero → Cone-mono K xv Pt ext upper ; (F.suc j) → uppers j })

    endpoint : ∀ b M → 1 ≤ M → b +ₙ b *ₙ (M ∸ 1) ≡ b *ₙ M
    endpoint b (suc m) pos = P.sym (N.*-suc b m)

  -- The continuation is polymorphic in the current rows, so no client
  -- needs to know the order in which the thresholds were introduced.
  Cells : ∀ (Γ : Rows) (y : I → Carrier) b M {n} → Vec I n → Set (Level.suc (c ⊔ ℓ) ⊔ p)
  Cells Γ y b M {n} is =
    ∀ {Δ : Rows} → (∀ {g} → Γ g → Δ g) → (T : Vec ℕ n) →
      (∀ j → b ≤ lookup T j) → (∀ j → lookup T j ≤ b *ₙ M) →
      (∀ j → C Δ (y (lookup is j) - nat (lookup T j))) →
      (∀ j → C Δ (nat (lookup T j +ₙ (M ∸ 1)) - y (lookup is j))) →
      Pt ⊎ Ref K xv Δ

  subdivide : ∀ {Γ : Rows} b M → 1 ≤ b → 1 ≤ M →
    (∀ i → C Γ (xv i - 1#)) → (∀ i → C Γ (nat M - xv i)) →
    ∀ {n} (is : Vec I n) → Cells Γ (λ i → nat b * xv i) b M is → Pt ⊎ Ref K xv Γ
  subdivide b M bp mp low high is finish = run K xv Pt low
    (grid (λ i → nat b * xv i) b (M ∸ 1) (b *ₙ M) bp (endpoint b M mp)
      (λ i → resp (trans (x[y-z]≈xy-xz (nat b) (xv i) 1#)
                     (+-congˡ (-‿cong (*-identityʳ (nat b)))))
                  (mulN (nn-nat b) (low i)))
      (λ i → resp (trans (x[y-z]≈xy-xz (nat b) (nat M) (xv i))
                     (+-congʳ (sym (natCast-* commutativeSemiring b M))))
                  (mulN (nn-nat b) (high i)))
      is finish)

  subdivide-scaled : ∀ {Γ : Rows} b M → 1 ≤ b → 1 ≤ M →
    (∀ i → C Γ (xv i - nat b)) → (∀ i → C Γ (nat (b *ₙ M) - xv i)) →
    ∀ {n} (is : Vec I n) → Cells Γ xv b M is → Pt ⊎ Ref K xv Γ
  subdivide-scaled {Γ} (suc k) M bp mp low high is finish =
    run K xv Pt unit-low
      (grid xv (suc k) (M ∸ 1) (suc k *ₙ M) bp (endpoint (suc k) M mp) low high is finish)
    where
    unit-low : ∀ i → C Γ (xv i - 1#)
    unit-low i = resp (trans (+-assoc (xv i) (- nat (suc k)) (nat k)) (+-congˡ cancel))
      (add (low i) (nat-in K xv k))
      where
      open import Algebra.Properties.Ring ring using (-‿anti-homo-+)
      cancel : - nat (suc k) + nat k ≈ - 1#
      cancel = trans (+-congʳ (-‿anti-homo-+ 1# (nat k)))
        (trans (+-congʳ (+-comm (- nat k) (- 1#)))
          (trans (+-assoc (- 1#) (- nat k) (nat k))
            (trans (+-congˡ (-‿inverseˡ (nat k))) (+-identityʳ (- 1#)))))
