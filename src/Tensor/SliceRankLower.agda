{-# OPTIONS --safe --without-K #-}
-- Lower bound srk(Δ_d) ≥ d for the slice rank over a field.
--
-- Statement (`diagonal-lower`): if the diagonal tensor Δ_d is a sum of s slices, then d ≤ s.
-- Together with `diagonal≤` of Tensor.SliceRank, srk(Δ_d) = d.
--
-- Proof by induction on s, eliminating one slice at a time (a variant of the argument of
-- Tao–Sawin, "Notes on the slice rank of tensors", Lemma 1, which uses a kernel subspace in
-- echelon form).  Rotating the axes makes the first slice an x-slice f(x)·g(y,z).
-- If f = 0 the slice is dropped.  Otherwise f(x₀) is invertible for some x₀; subtract
-- f(x)/f(x₀) times the row x₀ from every row x.  This kills the slice, and sends every other
-- slice to a slice of the same kind.  The rows and columns x₀ are then deleted
-- (`restrict-slice`): what remains is Δ_{d-1}, a sum of s−1 slices.
-- Assumptions: commutative ring with decidable zero test, inverses of nonzero elements, 1 ≠ 0.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
module Tensor.SliceRankLower {c ℓ} (CR : CommutativeRing c ℓ)
  (dec0 : ∀ x → Dec (CommutativeRing._≈_ CR x (CommutativeRing.0# CR)))
  (inv : ∀ x → ¬ (CommutativeRing._≈_ CR x (CommutativeRing.0# CR))
       → Σ (CommutativeRing.Carrier CR) λ y → CommutativeRing._≈_ CR (CommutativeRing._*_ CR x y) (CommutativeRing.1# CR))
  (nt : ¬ (CommutativeRing._≈_ CR (CommutativeRing.1# CR) (CommutativeRing.0# CR))) where

open import Level using (_⊔_)
open import Function.Base using (_∘_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-step; ≤-trans)
open import Data.Fin.Base using (Fin; punchIn) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_; punchIn-injective; punchInᵢ≢i; all?; ¬∀⟶∃¬)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Data.Maybe.Base using (nothing)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_) renaming (refl to ≡-refl)
open import Tactic.RingSolver using (solve-∀)
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing; AlmostCommutativeRing)
import Relation.Binary.Reasoning.Setoid as Reasoning
open CommutativeRing CR renaming (Carrier to C)
open import Tensor.SliceRank semiring
open import Algebra.Properties.Ring (CommutativeRing.ring CR) using (-‿distribˡ-*; -‿distribʳ-*; -‿involutive)
open Reasoning setoid

private
  L1 : ∀ a b c₀ g → ((a + (b * c₀)) * g) ≈ a * g + (b * (c₀ * g))
  L1 a b c₀ g = trans (distribʳ g a (b * c₀)) (+-cong refl (*-assoc b c₀ g))

  L2 : ∀ a g b h → a * (g + (b * h)) ≈ a * g + (b * (a * h))
  L2 a g b h = trans (distribˡ a g (b * h))
    (+-cong refl (trans (sym (*-assoc a b h)) (trans (*-cong (*-comm a b) refl) (*-assoc b a h))))

  L3 : ∀ a b c₀ a₀ b₀ → (a + (c₀ * a₀)) + (b + (c₀ * b₀)) ≈ (a + b) + (c₀ * (a₀ + b₀))
  L3 a b c₀ a₀ b₀ = begin
    (a + c₀ * a₀) + (b + c₀ * b₀) ≈⟨ +-assoc a (c₀ * a₀) (b + c₀ * b₀) ⟩
    a + (c₀ * a₀ + (b + c₀ * b₀)) ≈⟨ +-cong refl (sym (+-assoc (c₀ * a₀) b (c₀ * b₀))) ⟩
    a + ((c₀ * a₀ + b) + c₀ * b₀) ≈⟨ +-cong refl (+-cong (+-comm (c₀ * a₀) b) refl) ⟩
    a + ((b + c₀ * a₀) + c₀ * b₀) ≈⟨ +-cong refl (+-assoc b (c₀ * a₀) (c₀ * b₀)) ⟩
    a + (b + (c₀ * a₀ + c₀ * b₀)) ≈⟨ sym (+-assoc a b _) ⟩
    (a + b) + (c₀ * a₀ + c₀ * b₀) ≈⟨ +-cong refl (sym (distribˡ c₀ a₀ b₀)) ⟩
    (a + b) + c₀ * (a₀ + b₀) ∎

  L0 : ∀ c₀ → 0# ≈ 0# + (c₀ * 0#)
  L0 c₀ = trans (sym (+-identityˡ 0#)) (+-cong refl (sym (zeroʳ c₀)))

  L5 : ∀ F u F₀ G → (F * u) * (F₀ * G) ≈ F * ((F₀ * u) * G)
  L5 F u F₀ G = trans (*-assoc F u (F₀ * G))
    (*-cong refl (trans (sym (*-assoc u F₀ G)) (*-cong (*-comm u F₀) refl)))

------------------------------------------------------------------------
-- Row operation: subtract c x times row x₀ from row x

module _ {n : ℕ} (c₁ : Fin n → C) (x₀ : Fin n) where

  tr-slice : Slice n n n → Slice n n n
  tr-slice (sx f g) = sx (λ x → f x + c₁ x * f x₀) g
  tr-slice (sy f g) = sy f (λ x z → g x z + c₁ x * g x₀ z)
  tr-slice (sz f g) = sz f (λ x y → g x y + c₁ x * g x₀ y)

  val-tr : ∀ s x y z → val (tr-slice s) x y z ≈ val s x y z + c₁ x * val s x₀ y z
  val-tr (sx f g) x y z = L1 (f x) (c₁ x) (f x₀) (g y z)
  val-tr (sy f g) x y z = L2 (f y) (g x z) (c₁ x) (g x₀ z)
  val-tr (sz f g) x y z = L2 (f z) (g x y) (c₁ x) (g x₀ y)

  total-tr : ∀ {r} (ss : Vec (Slice n n n) r) x y z
    → total (map tr-slice ss) x y z ≈ total ss x y z + c₁ x * total ss x₀ y z
  total-tr [] x y z = L0 (c₁ x)
  total-tr (s ∷ ss) x y z =
    trans (+-cong (val-tr s x y z) (total-tr ss x y z)) (L3 _ _ (c₁ x) _ _)

------------------------------------------------------------------------
-- Kronecker delta on Fin

δ-yes : ∀ {n} (x : Fin n) → δ x x ≈ 1#
δ-yes fz = refl
δ-yes (fs x) = δ-yes x

δ-no : ∀ {n} {x y : Fin n} → x ≢ y → δ x y ≈ 0#
δ-no {x = fz} {fz} ne = ⊥-elim (ne ≡-refl)
δ-no {x = fz} {fs y} ne = refl
δ-no {x = fs x} {fz} ne = refl
δ-no {x = fs x} {fs y} ne = δ-no (λ e → ne (cong fs e))
  where open import Relation.Binary.PropositionalEquality using (cong)

δ-punch-aux : ∀ {m} (i : Fin (suc m)) (a b : Fin m) → Dec (a ≡ b) → δ (punchIn i a) (punchIn i b) ≈ δ a b
δ-punch-aux i a .a (yes ≡-refl) = trans (δ-yes (punchIn i a)) (sym (δ-yes a))
δ-punch-aux i a b (no ne) = trans (δ-no (ne ∘ punchIn-injective i a b)) (sym (δ-no ne))

δ-punch : ∀ {m} (i : Fin (suc m)) (a b : Fin m) → δ (punchIn i a) (punchIn i b) ≈ δ a b
δ-punch i a b = δ-punch-aux i a b (a ≟ b)

Δ-punch : ∀ {m} (i : Fin (suc m)) (a b c₀ : Fin m)
  → Δ (suc m) (punchIn i a) (punchIn i b) (punchIn i c₀) ≈ Δ m a b c₀
Δ-punch i a b c₀ = *-cong (δ-punch i a b) (δ-punch i b c₀)

Δ-row0 : ∀ {m} (i : Fin (suc m)) (b c₀ : Fin m) → Δ (suc m) i (punchIn i b) (punchIn i c₀) ≈ 0#
Δ-row0 i b c₀ = trans (*-cong (δ-no (λ e → punchInᵢ≢i i b (≡-sym e))) refl) (zeroˡ _)
  where open import Relation.Binary.PropositionalEquality using () renaming (sym to ≡-sym)

Δ-one : ∀ {n} (x : Fin n) → Δ n x x x ≈ 1#
Δ-one x = trans (*-cong (δ-yes x) (δ-yes x)) (*-identityˡ 1#)

Δ-zero1 : ∀ {n} {x y : Fin n} (z : Fin n) → x ≢ y → Δ n x y z ≈ 0#
Δ-zero1 z ne = trans (*-cong (δ-no ne) refl) (zeroˡ _)

Δ-zero2 : ∀ {n} (x : Fin n) {y z : Fin n} → y ≢ z → Δ n x y z ≈ 0#
Δ-zero2 x ne = trans (*-cong refl (δ-no ne)) (zeroʳ _)

------------------------------------------------------------------------
-- Rotation of the axes

rot-slice : ∀ {n} → Slice n n n → Slice n n n
rot-slice (sx f g) = sz f g
rot-slice (sy f g) = sx f (λ b c₀ → g c₀ b)
rot-slice (sz f g) = sy f (λ a c₀ → g c₀ a)

val-rot : ∀ {n} (s : Slice n n n) a b c₀ → val (rot-slice s) a b c₀ ≡ val s c₀ a b
val-rot (sx f g) a b c₀ = ≡-refl
val-rot (sy f g) a b c₀ = ≡-refl
val-rot (sz f g) a b c₀ = ≡-refl

total-rot : ∀ {n r} (ss : Vec (Slice n n n) r) a b c₀ → total (map rot-slice ss) a b c₀ ≈ total ss c₀ a b
total-rot [] a b c₀ = refl
total-rot (s ∷ ss) a b c₀ = +-cong (reflexive (val-rot s a b c₀)) (total-rot ss a b c₀)

rotΔ-aux : ∀ {n} (a b c₀ : Fin n) → Dec (a ≡ b) → Dec (b ≡ c₀) → Δ n c₀ a b ≈ Δ n a b c₀
rotΔ-aux a .a .a (yes ≡-refl) (yes ≡-refl) = trans (Δ-one a) (sym (Δ-one a))
rotΔ-aux a b c₀ (no ab) _ = trans (Δ-zero2 c₀ ab) (sym (Δ-zero1 c₀ ab))
rotΔ-aux a .a c₀ (yes ≡-refl) (no bc) =
  trans (Δ-zero1 a (λ e → bc (≡-sym e))) (sym (Δ-zero2 a bc))
  where open import Relation.Binary.PropositionalEquality using () renaming (sym to ≡-sym)

rotΔ : ∀ {n} (a b c₀ : Fin n) → Δ n c₀ a b ≈ Δ n a b c₀
rotΔ a b c₀ = rotΔ-aux a b c₀ (a ≟ b) (b ≟ c₀)

rot-step : ∀ {n r} (s₀ : Slice n n n) (ss : Vec (Slice n n n) r)
  → (∀ x y z → Δ n x y z ≈ val s₀ x y z + total ss x y z)
  → ∀ a b c₀ → Δ n a b c₀ ≈ val (rot-slice s₀) a b c₀ + total (map rot-slice ss) a b c₀
rot-step s₀ ss e a b c₀ =
  trans (sym (rotΔ a b c₀))
    (trans (e c₀ a b) (+-cong (reflexive (≡-sym (val-rot s₀ a b c₀))) (sym (total-rot ss a b c₀))))
  where open import Relation.Binary.PropositionalEquality using () renaming (sym to ≡-sym)

------------------------------------------------------------------------
-- Eliminating an x-slice

-- With c = - (F u):  A + c B = F G + A  when F₀ u = 1 and F₀ G + B = 0.
key : ∀ A F F₀ u G B → F₀ * u ≈ 1# → F₀ * G + B ≈ 0# → A + (- (F * u)) * B ≈ F * G + A
key A F F₀ u G B fu hB =
  trans (+-cong refl cB) (trans (+-comm A _) (+-cong fG refl))
  where
  hB′ : B ≈ - (F₀ * G)
  hB′ = trans (sym (+-identityˡ B))
    (trans (+-cong (sym (-‿inverseˡ (F₀ * G))) refl)
      (trans (+-assoc _ _ _) (trans (+-cong refl hB) (+-identityʳ _))))
  cB : (- (F * u)) * B ≈ F * G
  cB = trans (*-cong refl hB′)
        (trans (sym (-‿distribʳ-* (- (F * u)) (F₀ * G)))
         (trans (-‿cong (sym (-‿distribˡ-* (F * u) (F₀ * G))))
          (trans (-‿involutive ((F * u) * (F₀ * G)))
           (trans (L5 F u F₀ G) (*-cong refl (trans (*-cong fu refl) (*-identityˡ G)))))))
  fG : F * G ≈ F * G
  fG = refl

core-x : ∀ {s m} → (∀ n → SliceRank≤ (Δ n) s → n ≤ s)
  → (f : Fin (suc m) → C) (g : Fin (suc m) → Fin (suc m) → C) (ss : Vec (Slice (suc m) (suc m) (suc m)) s)
  → (∀ x y z → Δ (suc m) x y z ≈ val (sx f g) x y z + total ss x y z) → suc m ≤ suc s
core-x {s} {m} IH f g ss e with all? (λ x → dec0 (f x))
... | yes f0 = ≤-step (IH (suc m) (ss , λ x y z →
      trans (e x y z) (trans (+-cong (trans (*-cong (f0 x) refl) (zeroˡ _)) refl) (+-identityˡ _))))
... | no nf = elim (¬∀⟶∃¬ (suc m) (λ x → f x ≈ 0#) (λ x → dec0 (f x)) nf)
  where
  elim : Σ (Fin (suc m)) (λ x → ¬ (f x ≈ 0#)) → suc m ≤ suc s
  elim (x₀ , nz) = s≤s (IH m (ss′ , λ i j k → chain i j k))
    where
    u = proj₁ (inv (f x₀) nz)
    fu = proj₂ (inv (f x₀) nz)
    c₁ : Fin (suc m) → C
    c₁ x = - (f x * u)
    P = punchIn x₀
    ss′ = map (map-slice P P P) (map (tr-slice c₁ x₀) ss)
    chain : ∀ i j k → Δ m i j k ≈ total ss′ i j k
    chain i j k = begin
      Δ m i j k ≈⟨ sym (Δ-punch x₀ i j k) ⟩
      Δ (suc m) (P i) (P j) (P k) ≈⟨ e (P i) (P j) (P k) ⟩
      f (P i) * g (P j) (P k) + total ss (P i) (P j) (P k) ≈⟨ sym (key _ (f (P i)) (f x₀) u (g (P j) (P k)) (total ss x₀ (P j) (P k)) fu hB) ⟩
      total ss (P i) (P j) (P k) + c₁ (P i) * total ss x₀ (P j) (P k) ≈⟨ sym (total-tr c₁ x₀ ss (P i) (P j) (P k)) ⟩
      total (map (tr-slice c₁ x₀) ss) (P i) (P j) (P k) ≈⟨ sym (total-map P P P (map (tr-slice c₁ x₀) ss) i j k) ⟩
      total ss′ i j k ∎
      where
      hB : f x₀ * g (P j) (P k) + total ss x₀ (P j) (P k) ≈ 0#
      hB = trans (sym (e x₀ (P j) (P k))) (Δ-row0 x₀ j k)

diagonal-lower : ∀ s n → SliceRank≤ (Δ n) s → n ≤ s
diagonal-lower zero zero _ = z≤n
diagonal-lower zero (suc m) r = ⊥-elim (nt (trans (sym (Δ-one {suc m} fz)) (slice≤0 {suc m} {suc m} {suc m} {Δ (suc m)} r fz fz fz)))
diagonal-lower (suc s) zero _ = z≤n
diagonal-lower (suc s) (suc m) (sx f g ∷ ss , e) = core-x (diagonal-lower s) f g ss e
diagonal-lower (suc s) (suc m) (sy f g ∷ ss , e) =
  core-x (diagonal-lower s) _ _ (map rot-slice ss) (rot-step (sy f g) ss e)
diagonal-lower (suc s) (suc m) (sz f g ∷ ss , e) =
  core-x (diagonal-lower s) _ _ (map rot-slice (map rot-slice ss))
    (rot-step (rot-slice (sz f g)) (map rot-slice ss) (rot-step (sz f g) ss e))
