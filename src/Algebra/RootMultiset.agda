{-# OPTIONS --safe --without-K #-}
-- Power sums determine the root multiset (Newton–Girard, NW-2).
--
-- For xs = [x₁,…,x_r] let Pm xs be the coefficient sequence of the monic polynomial
-- ∏(t − xᵢ), built by repeated multiplication by a linear factor (`lin`).  Then
--
--   Pm xs j  ≈  (−1)ᵏ e_k(xs)   whenever  j + k = r                 (`Pm-coeff`),
--
-- so by `Algebra.NewtonRecovery.recover` the power sums p₁,…,p_r determine Pm xs over a
-- torsion-free ring.  Cancelling one linear factor (`cancel-lin`, no hypothesis on the ring)
-- and finding a root of the other side (`root-in`, needs `NoZeroDivisors`) gives
--
--   `roots-from-power-sums`:  Torsionfree, NoZeroDivisors, |xs| = |ys| = r and
--   p_i(xs) ≈ p_i(ys) for 1 ≤ i ≤ r   ⇒   xs ↭ ys  (permutation up to ≈).
--
-- No decidable equality is needed: roots are located by the zero-product property.
-- Sources: Macdonald, Symmetric Functions and Hall Polynomials, I (2.11'), (2.14).
-- Lean statements are only loosely related and non-constructive (hint only):
--   google-deepmind-formal-papers/PaperLib/NumberTheory/LFunctions/MultiplicativeShiftSum/
--   PowerRootAmplification.lean, `MultiplicativeShiftSum.newton_girard_range`;
--   `ModularSymbols.RankinEdge.EisensteinWitness.newtonGirard_geom`; Mathlib
--   `MvPolynomial.psum` and its Newton identities (non-constructive, hints only).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.RootMultiset {c ℓ} (CR : CommutativeRing c ℓ) where

open CommutativeRing CR renaming (Carrier to R)
open import Algebra.NewtonGirard CR
open import Algebra.NewtonRecovery CR
open import Algebra.Properties.Ring ring using (-1*x≈-x; +-cancelʳ)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Binary.Permutation.Setoid setoid using (_↭_; ↭-refl; ↭-sym; ↭-trans; ↭-prep; prep)
open import Data.List.Relation.Binary.Permutation.Setoid.Properties setoid using (↭-shift) renaming (shift to perm-shift)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Properties using (≰⇒>; m≤n⇒∃[o]m+o≡n; m≤n+m; _≤?_)
open import Data.Unit.Base using (⊤)
open import Relation.Nullary using (yes; no)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Base using () renaming (_+_ to _+ℕ_)
open import Data.Nat.Properties using (suc-injective; ≤-trans; ≤-refl; n≤1+n; +-suc; m≤m+n; ≤-reflexive)
open import Data.Nat.Properties using () renaming (+-identityʳ to +ℕ-identityʳ)
open import Data.Product.Base using (Σ; _×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Level using (_⊔_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)
open import Tactic.RingSolver.NonReflective (fromCommutativeRing CR (λ _ → nothing))

NoZeroDivisors : Set (c ⊔ ℓ)
NoZeroDivisors = ∀ {a b} → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#

------------------------------------------------------------------------
-- Multiplication by (t + y) on coefficient sequences, and the polynomial ∏(t − xᵢ)

lin : R → Seq → Seq
lin y f zero = y * f 0
lin y f (suc n) = f n + y * f (suc n)

unit : Seq
unit zero = 1#
unit (suc _) = 0#

Pm : List R → Seq
Pm [] = unit
Pm (x ∷ xs) = lin (- x) (Pm xs)

Bounded : ℕ → Seq → Set ℓ
Bounded d f = ∀ j → d < j → f j ≈ 0#

lin-bound : ∀ {d f} y → Bounded d f → Bounded (suc d) (lin y f)
lin-bound y hf zero ()
lin-bound y hf (suc n) (s≤s d<n) =
  trans (+-cong (hf n d<n) (trans (*-congˡ (hf (suc n) (s≤s (≤-trans (n≤1+n _) d<n)))) (zeroʳ y))) (+-identityˡ 0#)

Pm-bound : ∀ xs → Bounded (length xs) (Pm xs)
Pm-bound [] zero ()
Pm-bound [] (suc j) _ = refl
Pm-bound (x ∷ xs) = lin-bound (- x) (Pm-bound xs)

e-bound : ∀ xs k → length xs < k → e xs k ≈ 0#
e-bound [] (suc k) _ = refl
e-bound (x ∷ xs) (suc k) (s≤s l<k) =
  trans (+-cong (e-bound xs (suc k) (≤-trans l<k (n≤1+n k)))
                (trans (*-congˡ (e-bound xs k l<k)) (zeroʳ x))) (+-identityˡ 0#)

-- Coefficients of ∏(t − xᵢ) are (−1)ᵏ e_k, indexed by j + k = |xs|.
Pm-coeff : ∀ xs j k → j +ℕ k P.≡ length xs → Pm xs j ≈ pw (- 1#) k * e xs k
Pm-coeff [] zero zero P.refl = sym (*-identityˡ 1#)
Pm-coeff (x ∷ xs) zero .(suc (length xs)) P.refl = begin
  (- x) * Pm xs 0
    ≈⟨ *-congˡ (Pm-coeff xs 0 (length xs) P.refl) ⟩
  (- x) * (a * E)
    ≈⟨ *-congʳ (sym (-1*x≈-x x)) ⟩
  (m * x) * (a * E)
    ≈⟨ solve 4 (λ m x a E → ((m ⊗ x) ⊗ (a ⊗ E)) ⊜ ((m ⊗ a) ⊗ (x ⊗ E))) refl m x a E ⟩
  (m * a) * (x * E)
    ≈⟨ *-congˡ (sym (trans (+-congʳ (e-bound xs (suc (length xs)) ≤-refl)) (+-identityˡ _))) ⟩
  (m * a) * (e xs (suc (length xs)) + x * E) ∎
  where m = - 1#
        a = pw m (length xs)
        E = e xs (length xs)
Pm-coeff (x ∷ xs) (suc j) zero eq = begin
  Pm xs j + (- x) * Pm xs (suc j)
    ≈⟨ +-cong (Pm-coeff xs j 0 j+0≡L) (trans (*-congˡ bnd) (zeroʳ _)) ⟩
  pw m 0 * e xs 0 + 0#
    ≈⟨ +-identityʳ _ ⟩
  pw m 0 * e xs 0
    ≈⟨ *-congˡ (sym (trans (+-congˡ (zeroʳ x)) (+-identityʳ _))) ⟩
  pw m 0 * (e xs 0 + x * 0#) ∎
  where m = - 1#
        j+0≡L = suc-injective eq
        bnd = Pm-bound xs (suc j)
          (P.subst (λ n → suc n ≤ suc j) j+0≡L (s≤s (≤-reflexive (+ℕ-identityʳ j))))
Pm-coeff (x ∷ xs) (suc j) (suc k) eq = begin
  Pm xs j + (- x) * Pm xs (suc j)
    ≈⟨ +-cong (Pm-coeff xs j (suc k) (suc-injective eq))
              (*-congˡ (Pm-coeff xs (suc j) k (P.trans (P.sym (+-suc j k)) (suc-injective eq)))) ⟩
  (m * a) * F + (- x) * (a * E)
    ≈⟨ +-congˡ (*-congʳ (sym (-1*x≈-x x))) ⟩
  (m * a) * F + (m * x) * (a * E)
    ≈⟨ solve 5 (λ m a F x E → ((m ⊗ a) ⊗ F ⊕ (m ⊗ x) ⊗ (a ⊗ E)) ⊜ ((m ⊗ a) ⊗ (F ⊕ x ⊗ E))) refl m a F x E ⟩
  (m * a) * (F + x * E) ∎
  where m = - 1#
        a = pw m k
        F = e xs (suc k)
        E = e xs k

------------------------------------------------------------------------
-- Cancelling a linear factor (no hypothesis on the ring)

private
  cancelʳ : ∀ {a b t} → a + t ≈ b + t → a ≈ b
  cancelʳ h = +-cancelʳ _ _ _ h

lin-cong : ∀ {y f g} → (∀ j → f j ≈ g j) → ∀ j → lin y f j ≈ lin y g j
lin-cong {y} hf zero = *-congˡ (hf 0)
lin-cong {y} hf (suc n) = +-cong (hf n) (*-congˡ (hf (suc n)))

cancel-lin : ∀ {d f g} y → Bounded d f → Bounded d g →
             (∀ n → lin y f (suc n) ≈ lin y g (suc n)) → ∀ n → f n ≈ g n
cancel-lin {d} {f} {g} y bf bg h n = go (suc d) n (s≤s (m≤m+n d n))
  where
    go : ∀ m n → d < m +ℕ n → f n ≈ g n
    go zero n d<n = trans (bf n d<n) (sym (bg n d<n))
    go (suc m) n d<m+n =
      let ih = go m (suc n) (P.subst (d <_) (P.sym (+-suc m n)) d<m+n)
      in cancelʳ {t = y * f (suc n)}
           (trans (h n) (+-cong refl (*-congˡ (sym ih))))

------------------------------------------------------------------------
-- Evaluation (Horner scheme) and the product of linear factors

ev : ℕ → Seq → R → R
ev zero f t = f 0
ev (suc d) f t = f 0 + t * ev d (λ n → f (suc n)) t

prod : R → List R → R
prod t [] = 1#
prod t (x ∷ xs) = (t + - x) * prod t xs

ev-cong : ∀ d {f g} t → (∀ j → f j ≈ g j) → ev d f t ≈ ev d g t
ev-cong zero t h = h 0
ev-cong (suc d) t h = +-cong (h 0) (*-congˡ (ev-cong d t (λ j → h (suc j))))

ev-lc : ∀ d f g y t → ev d (λ n → f n + y * g n) t ≈ ev d f t + y * ev d g t
ev-lc zero f g y t = refl
ev-lc (suc d) f g y t = begin
  (f 0 + y * g 0) + t * ev d (λ n → f (suc n) + y * g (suc n)) t
    ≈⟨ +-cong refl (*-congˡ (ev-lc d (λ n → f (suc n)) (λ n → g (suc n)) y t)) ⟩
  (f 0 + y * g 0) + t * (A + y * B)
    ≈⟨ solve 6 (λ f g y t A B → ((f ⊕ y ⊗ g) ⊕ t ⊗ (A ⊕ y ⊗ B)) ⊜ ((f ⊕ t ⊗ A) ⊕ y ⊗ (g ⊕ t ⊗ B))) refl (f 0) (g 0) y t A B ⟩
  (f 0 + t * A) + y * (g 0 + t * B) ∎
  where A = ev d (λ n → f (suc n)) t
        B = ev d (λ n → g (suc n)) t

ev-extend : ∀ d {g} t → Bounded d g → ev (suc d) g t ≈ ev d g t
ev-extend zero t bg = trans (+-cong refl (trans (*-congˡ (bg 1 (s≤s z≤n))) (zeroʳ t))) (+-identityʳ _)
ev-extend (suc d) t bg = +-cong refl (*-congˡ (ev-extend d t (λ j d<j → bg (suc j) (s≤s d<j))))

ev-lin : ∀ d {f} y t → Bounded d f → ev (suc d) (lin y f) t ≈ (t + y) * ev d f t
ev-lin d {f} y t bf = begin
  y * f 0 + t * ev d (λ n → f n + y * f (suc n)) t
    ≈⟨ +-cong refl (*-congˡ (ev-lc d f (λ n → f (suc n)) y t)) ⟩
  y * f 0 + t * (ev d f t + y * B)
    ≈⟨ solve 5 (λ y f0 t E B → (y ⊗ f0 ⊕ t ⊗ (E ⊕ y ⊗ B)) ⊜ (y ⊗ (f0 ⊕ t ⊗ B) ⊕ t ⊗ E)) refl y (f 0) t (ev d f t) B ⟩
  y * (f 0 + t * B) + t * ev d f t
    ≈⟨ +-cong (*-congˡ (ev-extend d t bf)) refl ⟩
  y * ev d f t + t * ev d f t
    ≈⟨ solve 3 (λ y t E → (y ⊗ E ⊕ t ⊗ E) ⊜ ((t ⊕ y) ⊗ E)) refl y t (ev d f t) ⟩
  (t + y) * ev d f t ∎
  where B = ev d (λ n → f (suc n)) t

ev-Pm : ∀ xs t → ev (length xs) (Pm xs) t ≈ prod t xs
ev-Pm [] t = refl
ev-Pm (x ∷ xs) t = trans (ev-lin (length xs) (- x) t (Pm-bound xs)) (*-congˡ (ev-Pm xs t))

------------------------------------------------------------------------
-- Removing one root

lin-comm : ∀ a b f j → lin a (lin b f) j ≈ lin b (lin a f) j
lin-comm a b f zero = solve 3 (λ a b f → a ⊗ (b ⊗ f) ⊜ b ⊗ (a ⊗ f)) refl a b (f 0)
lin-comm a b f (suc zero) =
  solve 4 (λ a b f0 f1 → (b ⊗ f0 ⊕ a ⊗ (f0 ⊕ b ⊗ f1)) ⊜ (a ⊗ f0 ⊕ b ⊗ (f0 ⊕ a ⊗ f1))) refl a b (f 0) (f 1)
lin-comm a b f (suc (suc n)) =
  solve 5 (λ a b f0 f1 f2 → ((f0 ⊕ b ⊗ f1) ⊕ a ⊗ (f1 ⊕ b ⊗ f2)) ⊜ ((f0 ⊕ a ⊗ f1) ⊕ b ⊗ (f1 ⊕ a ⊗ f2)))
    refl a b (f n) (f (suc n)) (f (suc (suc n)))

Pm-shift : ∀ zs y ws j → Pm (zs ++ y ∷ ws) j ≈ lin (- y) (Pm (zs ++ ws)) j
Pm-shift [] y ws j = refl
Pm-shift (z ∷ zs) y ws j =
  trans (lin-cong (Pm-shift zs y ws) j) (lin-comm (- z) (- y) (Pm (zs ++ ws)) j)

lin-congʸ : ∀ {y y′} f → y ≈ y′ → ∀ j → lin y f j ≈ lin y′ f j
lin-congʸ f h zero = *-congʳ h
lin-congʸ f h (suc n) = +-cong refl (*-congʳ h)

sub-zero : ∀ {x y} → x + - y ≈ 0# → x ≈ y
sub-zero {x} {y} h = begin
  x                    ≈⟨ sym (+-identityʳ x) ⟩
  x + 0#               ≈⟨ +-cong refl (sym (-‿inverseˡ y)) ⟩
  x + (- y + y)        ≈⟨ sym (+-assoc x (- y) y) ⟩
  (x + - y) + y        ≈⟨ +-cong h refl ⟩
  0# + y               ≈⟨ +-identityˡ y ⟩
  y                    ∎

-- A root of ∏(t − yᵢ) over a ring without zero divisors is one of the yᵢ.
Root : R → List R → Set (c ⊔ ℓ)
Root x ys = Σ (List R) λ zs → Σ R λ y → Σ (List R) λ ws → (ys P.≡ zs ++ y ∷ ws) × x ≈ y

root-in : NoZeroDivisors → ∀ x y ys → prod x (y ∷ ys) ≈ 0# → Root x (y ∷ ys)
root-in nzd x y [] h with nzd {x + - y} {1#} h
... | inj₁ d = [] , y , [] , P.refl , sub-zero d
... | inj₂ one0 = [] , y , [] , P.refl , sub-zero (trans (sym (*-identityʳ _)) (trans (*-congˡ one0) (zeroʳ _)))
root-in nzd x y (y′ ∷ ys) h with nzd h
... | inj₁ d = [] , y , y′ ∷ ys , P.refl , sub-zero d
... | inj₂ r with root-in nzd x y′ ys r
...   | zs , w , ws , eq , xw = y ∷ zs , w , ws , P.cong (y ∷_) eq , xw

ev-d : ∀ {d e} f t → d P.≡ e → ev d f t ≈ ev e f t
ev-d f t P.refl = refl

length-++ : ∀ (zs : List R) (y : R) ws → length (zs ++ y ∷ ws) P.≡ suc (length (zs ++ ws))
length-++ [] y ws = P.refl
length-++ (z ∷ zs) y ws = P.cong suc (length-++ zs y ws)

fin : ∀ x xs ys zs y ws → x ≈ y → ys P.≡ zs ++ y ∷ ws →
      length (x ∷ xs) P.≡ length ys → (∀ j → Pm (x ∷ xs) j ≈ Pm ys j) →
      (∀ ys′ → length xs P.≡ length ys′ → (∀ j → Pm xs j ≈ Pm ys′ j) → xs ↭ ys′) →
      x ∷ xs ↭ ys
fin x xs _ zs y ws xy P.refl hl0 hp ih = ↭-trans (prep refl rec) (↭-sym (perm-shift (sym xy) zs ws))
  where
    hl : length xs P.≡ length (zs ++ ws)
    hl = suc-injective (P.trans hl0 (length-++ zs y ws))
    hb : Bounded (length xs) (Pm (zs ++ ws))
    hb j l<j = Pm-bound (zs ++ ws) j (P.subst (_< j) hl l<j)
    h1 : ∀ n → lin (- x) (Pm xs) (suc n) ≈ lin (- x) (Pm (zs ++ ws)) (suc n)
    h1 n = trans (hp (suc n))
             (trans (Pm-shift zs y ws (suc n))
               (lin-congʸ (Pm (zs ++ ws)) (-‿cong (sym xy)) (suc n)))
    rec = ih (zs ++ ws) hl (cancel-lin (- x) (Pm-bound xs) hb h1)

perm-from-Pm : NoZeroDivisors → ∀ xs ys → length xs P.≡ length ys →
               (∀ j → Pm xs j ≈ Pm ys j) → xs ↭ ys
perm-from-Pm nzd [] [] _ _ = ↭-refl
perm-from-Pm nzd [] (_ ∷ _) () _
perm-from-Pm nzd (_ ∷ _) [] () _
perm-from-Pm nzd (x ∷ xs) (y ∷ ys) hl hp with root-in nzd x y ys pz
  where
    X = x ∷ xs
    Y = y ∷ ys
    pz : prod x Y ≈ 0#
    pz = begin
      prod x Y ≈⟨ sym (ev-Pm Y x) ⟩
      ev (length Y) (Pm Y) x ≈⟨ ev-d (Pm Y) x (P.sym hl) ⟩
      ev (length X) (Pm Y) x ≈⟨ ev-cong (length X) x (λ j → sym (hp j)) ⟩
      ev (length X) (Pm X) x ≈⟨ ev-Pm X x ⟩
      prod x X ≈⟨ trans (*-congʳ (-‿inverseʳ x)) (zeroˡ _) ⟩
      0# ∎
... | zs , y′ , ws , eq , xy =
  fin x xs (y ∷ ys) zs y′ ws xy eq hl hp (perm-from-Pm nzd xs)

roots-from-power-sums : Torsionfree → NoZeroDivisors → ∀ xs ys → length xs P.≡ length ys →
  (∀ i → i < length xs → p xs (suc i) ≈ p ys (suc i)) → xs ↭ ys
roots-from-power-sums tf nzd xs ys hl hp = perm-from-Pm nzd xs ys hl Pm≈
  where
    he : UpTo (length xs) (e xs) (e ys)
    he = recover tf {xs} {ys} (length xs) hp
    Pm≈ : ∀ j → Pm xs j ≈ Pm ys j
    Pm≈ j with j ≤? length xs
    ... | no ¬j≤ = trans (Pm-bound xs j (≰⇒> ¬j≤)) (sym (Pm-bound ys j (P.subst (_< j) hl (≰⇒> ¬j≤))))
    ... | yes j≤ with m≤n⇒∃[o]m+o≡n j≤
    ...   | k , jk = trans (Pm-coeff xs j k jk)
                      (trans (*-congˡ (he k (P.subst (k ≤_) jk (m≤n+m k j)))) (sym (Pm-coeff ys j k (P.trans jk hl))))
