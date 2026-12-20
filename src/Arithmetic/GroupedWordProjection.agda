{-# OPTIONS --safe --without-K #-}
-- The degree-k blocks of a tensor power of a direct sum, as a restriction.
--
-- Let X = S ⊕ T on legs with alphabets d + e (S : Tensor (d ∷ ds), T : Tensor (e ∷ es)).
-- For a binary word w of length n, the block of X^{⊗n} selected by w is
-- S^{⊗ones w} ⊗ T^{⊗zeros w} (`Arithmetic.WordShuffleProduct.shuffle-entry`).  On one leg
-- the coordinates of the block embed into those of X^{⊗n} by `emb w`: read the S-letters
-- and T-letters of the block coordinate in order and interleave them according to w.
--
-- Results.
--   `word-restricts`   X^{⊗n} restricts to S^{⊗ones w} ⊗ T^{⊗zeros w} by the local
--                      projections `emb w` (coordinate selections);
--   `sync-restricts`   a general criterion: if copy-indexed coordinate selections F i
--                      reproduce B, and every index whose copy labels disagree is sent to a
--                      zero of A, then A restricts to ⟨m⟩ ⊗ B;
--   `words-restrict`   for m pairwise distinct words with ones = k and zeros = l,
--                      X^{⊗n} restricts to ⟨m⟩ ⊗ S^{⊗k} ⊗ T^{⊗l};
--   `grouped-word-projection`
--                      X^{⊗n} restricts to ⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n−k)}, one synchronized
--                      copy for each word of degree k (`FermionBasis.decode`).
-- Disagreeing copy labels select different words on two legs, and the entry vanishes by
-- `Arithmetic.WordTagDelta.tagged-zero`.
--
-- Direction. `Arithmetic.BinomialGrouping.fixed-degree-restricts` shows that the degree-k
-- part of X^{⊗n} is a restriction of ⟨C(n,k)⟩ ⊗ U; here ⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n−k)} is a
-- restriction of X^{⊗n}.  Together they compare X^{⊗n} with ⊕_k ⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n−k)}
-- in both directions.
--
-- Assumptions. R is a commutative semiring. S and T have at least one leg; on zero legs
-- ⟨m⟩ = m and the copies cannot be separated.
--
-- Source. The binomial decomposition (S ⊕ T)^{⊗n} = ⊕_k ⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n−k)} is
-- standard in Strassen's theory (V. Strassen, The asymptotic spectrum of tensors, J. Reine
-- Angew. Math. 384 (1988), 102–152, https://doi.org/10.1515/crll.1988.384.102; Christandl,
-- Vrana, Zuiddam, "Universal points in the asymptotic spectrum of tensors", J. Amer. Math.
-- Soc. 36 (2023), §2, https://arxiv.org/abs/1709.07851).  Elementary formalization of the
-- restriction ⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n−k)} ≤ (S ⊕ T)^{⊗n}, not a port of a formal source.
open import Algebra.Bundles using (CommutativeSemiring)

module Arithmetic.GroupedWordProjection {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Level using (0ℓ)
open import Data.Nat.Base as N using (ℕ; zero; suc; _^_; _∸_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
open import Data.Nat.Properties using (+-suc; m+n∸m≡n)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot; splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (remQuot-combine; splitAt-↑ˡ; splitAt-↑ʳ; _≟_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Vec.Base using (Vec; []; _∷_) renaming (map to vmap)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)
open import Tensor.Legwise using (Zip; end; leg; power-step; unpair)
open import Tensor.Finite R using (Tensor; Index; Shape; Maps; []; _∷_; act; tail-at; I; delta-left; sum-cong-≋)
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.Decomposition R using (value)
open Tensor.Legwise.Ops R using (kron; direct; power)
open import Arithmetic.WordCoordinates using (ones; zeros; merge)
open import Arithmetic.DirectEntry R using (inl; inr)
open import Arithmetic.WordTagDelta R using (side; word; tagged-zero)
open import Arithmetic.WordShuffleProduct R using (unpower; prodE; power-entry; shuffle-entry; ones≡degree)
open import Arithmetic.CopyRestriction R using (copies; unit; diagonal; unit-entry; ⟨_⟩⊗_)
open import Arithmetic.FermionBasis using (choose; decode; weight; unique)

------------------------------------------------------------------------
-- Coordinate selections

-- One map Fin g → Fin f per leg.
Sel : Shape → Shape → Set
Sel []       []       = ⊤
Sel (g ∷ gs) (f ∷ fs) = (Fin g → Fin f) × Sel gs fs
Sel _        _        = ⊥

selI : ∀ {gs fs} → Sel gs fs → Index gs → Index fs
selI {[]}     {[]}     _       _        = tt
selI {g ∷ gs} {f ∷ fs} (σ , s) (y , ys) = σ y , selI s ys

-- The selection as 0/1 matrices: row y has its 1 at column σ y.
selMaps : ∀ {gs fs} → Sel gs fs → Maps gs fs
selMaps {[]}     {[]}     _       = []
selMaps {g ∷ gs} {f ∷ fs} (σ , s) = (λ y → I (σ y)) ∷ selMaps s

act-sel : ∀ {gs fs} (s : Sel gs fs) (A : Tensor fs) y → act (selMaps s) A y ≈ A (selI s y)
act-sel {[]}     {[]}     _       A tt       = refl
act-sel {g ∷ gs} {f ∷ fs} (σ , s) A (y , ys) =
  trans (sum-cong-≋ (λ x → *-cong refl (act-sel s (tail-at A x) ys)))
        (delta-left (σ y) (λ x → A (x , selI s ys)))

select-restricts : ∀ {gs fs} (s : Sel gs fs) (A : Tensor fs) (B : Tensor gs) →
  (∀ y → A (selI s y) ≈ B y) → Restricts A B
select-restricts s A B e = restricts (selMaps s) (λ y → trans (act-sel s A y) (e y))

------------------------------------------------------------------------
-- One leg: block coordinates inside the coordinates of (d + e)^n

module _ {d e : ℕ} where
  emb : ∀ {n} (w : Vec Bool n) → Fin (d ^ ones w *ₙ e ^ zeros w) → Fin ((d +ₙ e) ^ n)
  emb []          x = x
  emb {suc n} (true ∷ w) x =
    let p = proj₁ (remQuot {d *ₙ d ^ ones w} (e ^ zeros w) x)
        r = proj₂ (remQuot {d *ₙ d ^ ones w} (e ^ zeros w) x)
    in combine {d +ₙ e} {(d +ₙ e) ^ n} (proj₁ (remQuot {d} (d ^ ones w) p) ↑ˡ e)
                                        (emb w (combine (proj₂ (remQuot {d} (d ^ ones w) p)) r))
  emb {suc n} (false ∷ w) x =
    let p = proj₁ (remQuot {d ^ ones w} (e *ₙ e ^ zeros w) x)
        r = proj₂ (remQuot {d ^ ones w} (e *ₙ e ^ zeros w) x)
    in combine {d +ₙ e} {(d +ₙ e) ^ n} (d ↑ʳ proj₁ (remQuot {e} (e ^ zeros w) r))
                                        (emb w (combine p (proj₂ (remQuot {e} (e ^ zeros w) r))))

  -- Tag word of one leg coordinate of the n-th power.
  wordLeg : ∀ n → Fin ((d +ₙ e) ^ n) → Vec Bool n
  wordLeg zero    _ = []
  wordLeg (suc n) x = side (splitAt d (proj₁ (remQuot {d +ₙ e} ((d +ₙ e) ^ n) x)))
                    ∷ wordLeg n (proj₂ (remQuot {d +ₙ e} ((d +ₙ e) ^ n) x))

  wordLeg-combine : ∀ n (h : Fin (d +ₙ e)) (r : Fin ((d +ₙ e) ^ n)) →
    wordLeg (suc n) (combine h r) ≡ side (splitAt d h) ∷ wordLeg n r
  wordLeg-combine n h r =
    P.cong (λ q → side (splitAt d (proj₁ q)) ∷ wordLeg n (proj₂ q)) (remQuot-combine {k = (d +ₙ e) ^ n} h r)

  emb-word : ∀ {n} (w : Vec Bool n) x → wordLeg n (emb w x) ≡ w
  emb-word []                  x = P.refl
  emb-word {suc n} (true ∷ w)  x =
    P.trans (wordLeg-combine n _ _) (P.cong₂ _∷_ (P.cong side (splitAt-↑ˡ d _ e)) (emb-word w _))
  emb-word {suc n} (false ∷ w) x =
    P.trans (wordLeg-combine n _ _) (P.cong₂ _∷_ (P.cong side (splitAt-↑ʳ d e _)) (emb-word w _))

------------------------------------------------------------------------
-- All legs: the block S^{⊗a} ⊗ T^{⊗b}

blockShape : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → ℕ → ℕ → Shape
blockShape end                 a b = []
blockShape (leg {d = d} {e} z) a b = d ^ a *ₙ e ^ b ∷ blockShape z a b

blockZip : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) a b →
  Zip _*ₙ_ (map (_^ a) ds) (map (_^ b) es) (blockShape z a b)
blockZip end     a b = end
blockZip (leg z) a b = leg (blockZip z a b)

block : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → Tensor ds → Tensor es → ∀ a b → Tensor (blockShape z a b)
block z S T a b = kron (blockZip z a b) (power S a) (power T b)

embSel : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) (w : Vec Bool n) →
  Sel (blockShape z (ones w) (zeros w)) (map (_^ n) fs)
embSel end     w = tt
embSel (leg z) w = emb w , embSel z w

private
  -- Remove the first factor of a word-tagged block index.
  dropL : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) a b →
    Index (blockShape z (suc a) b) → Index (blockShape z a b)
  dropL end                 a b tt       = tt
  dropL (leg {d = d} {e} z) a b (x , xs) =
    combine (proj₂ (remQuot {d} (d ^ a) (proj₁ (remQuot {d *ₙ d ^ a} (e ^ b) x)))) (proj₂ (remQuot {d *ₙ d ^ a} (e ^ b) x)) , dropL z a b xs

  dropR : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) a b →
    Index (blockShape z a (suc b)) → Index (blockShape z a b)
  dropR end                 a b tt       = tt
  dropR (leg {d = d} {e} z) a b (x , xs) =
    combine (proj₁ (remQuot {d ^ a} (e *ₙ e ^ b) x)) (proj₂ (remQuot {e} (e ^ b) (proj₂ (remQuot {d ^ a} (e *ₙ e ^ b) x)))) , dropR z a b xs

  pairs : ∀ {A B C D : Set} {p q : A × B} {r s : C × D} → p ≡ q → r ≡ s →
    ((proj₁ p , proj₁ r) , (proj₂ p , proj₂ r)) ≡ ((proj₁ q , proj₁ s) , (proj₂ q , proj₂ s))
  pairs P.refl P.refl = P.refl

  unpair-true : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) (w : Vec Bool n) y →
    let l = proj₁ (unpair (blockZip z (suc (ones w)) (zeros w)) y) in
    unpair (power-step fs n) (selI (embSel z (true ∷ w)) y)
      ≡ (inl z (proj₁ (unpair (power-step ds (ones w)) l)) , selI (embSel z w) (dropL z (ones w) (zeros w) y))
  unpair-true end w tt = P.refl
  unpair-true {n = n} (leg {d = d} {e} z) w (x , xs) =
    pairs (remQuot-combine {k = (d +ₙ e) ^ n} _ _) (unpair-true z w xs)

  unpair-false : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) (w : Vec Bool n) y →
    let r = proj₂ (unpair (blockZip z (ones w) (suc (zeros w))) y) in
    unpair (power-step fs n) (selI (embSel z (false ∷ w)) y)
      ≡ (inr z (proj₁ (unpair (power-step es (zeros w)) r)) , selI (embSel z w) (dropR z (ones w) (zeros w) y))
  unpair-false end w tt = P.refl
  unpair-false {n = n} (leg {d = d} {e} z) w (x , xs) =
    pairs (remQuot-combine {k = (d +ₙ e) ^ n} _ _) (unpair-false z w xs)

  block-dropL : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) a b y →
    unpair (blockZip z a b) (dropL z a b y)
      ≡ (proj₂ (unpair (power-step ds a) (proj₁ (unpair (blockZip z (suc a) b) y))) , proj₂ (unpair (blockZip z (suc a) b) y))
  block-dropL end a b tt = P.refl
  block-dropL (leg {d = d} {e} z) a b (x , xs) = pairs (remQuot-combine {k = e ^ b} _ _) (block-dropL z a b xs)

  block-dropR : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) a b y →
    unpair (blockZip z a b) (dropR z a b y)
      ≡ (proj₁ (unpair (blockZip z a (suc b)) y) , proj₂ (unpair (power-step es b) (proj₂ (unpair (blockZip z a (suc b)) y))))
  block-dropR end a b tt = P.refl
  block-dropR (leg {d = d} {e} z) a b (x , xs) = pairs (remQuot-combine {k = e ^ b} _ _) (block-dropR z a b xs)

-- The factor list of an embedded block index is the interleaving of its S- and T-factors.
emb-unpower : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) (w : Vec Bool n) y →
  unpower n (selI (embSel z w) y)
    ≡ merge w (vmap (inl z) (unpower (ones w) (proj₁ (unpair (blockZip z (ones w) (zeros w)) y))))
              (vmap (inr z) (unpower (zeros w) (proj₂ (unpair (blockZip z (ones w) (zeros w)) y))))
emb-unpower z []          y = P.refl
emb-unpower {ds} {es} {fs} {suc n} z (true ∷ w) y =
  P.cong₂ _∷_ (P.cong proj₁ (unpair-true z w y))
    (P.trans (P.cong (λ q → unpower n (proj₂ q)) (unpair-true z w y))
    (P.trans (emb-unpower z w (dropL z (ones w) (zeros w) y))
             (P.cong (λ q → merge w (vmap (inl z) (unpower (ones w) (proj₁ q))) (vmap (inr z) (unpower (zeros w) (proj₂ q))))
                     (block-dropL z (ones w) (zeros w) y))))
emb-unpower {ds} {es} {fs} {suc n} z (false ∷ w) y =
  P.cong₂ _∷_ (P.cong proj₁ (unpair-false z w y))
    (P.trans (P.cong (λ q → unpower n (proj₂ q)) (unpair-false z w y))
    (P.trans (emb-unpower z w (dropR z (ones w) (zeros w) y))
             (P.cong (λ q → merge w (vmap (inl z) (unpower (ones w) (proj₁ q))) (vmap (inr z) (unpower (zeros w) (proj₂ q))))
                     (block-dropR z (ones w) (zeros w) y))))

module _ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d ∷ ds)) (T : Tensor (e ∷ es)) where
  private
    Z = leg {d = d} {e = e} z

  -- The entry of X^{⊗n} at an embedded block index is the block entry.
  word-entry : ∀ {n} (w : Vec Bool n) y →
    power (direct Z S T) n (selI (embSel Z w) y) ≈ block Z S T (ones w) (zeros w) y
  word-entry {n} w y =
    trans (shuffle-entry z S T w ls rs (selI (embSel Z w) y) (emb-unpower Z w y))
          (*-cong (sym (power-entry S (ones w) l)) (sym (power-entry T (zeros w) r)))
    where
    l = proj₁ (unpair (blockZip Z (ones w) (zeros w)) y)
    r = proj₂ (unpair (blockZip Z (ones w) (zeros w)) y)
    ls = unpower (ones w) l
    rs = unpower (zeros w) r

  word-restricts : ∀ {n} (w : Vec Bool n) →
    Restricts (power (direct Z S T) n) (block Z S T (ones w) (zeros w))
  word-restricts w = select-restricts (embSel Z w) _ _ (word-entry w)

------------------------------------------------------------------------
-- Synchronized copies

-- Leg-length correspondence, needed to build a selection when there are no copies.
data Legs : Shape → Shape → Set where
  []  : Legs [] []
  next : ∀ {g f gs fs} → Legs gs fs → Legs (g ∷ gs) (f ∷ fs)

-- Leg v of ⟨m⟩ ⊗ B carries (i_v, t_v); copy i_v selects with F i_v.
copySel : ∀ {m gs fs} → Legs gs fs → (Fin m → Sel gs fs) → Sel (map (m *ₙ_) gs) fs
copySel []                      F = tt
copySel {m} (next {g = g} L) F =
  (λ y → proj₁ (F (proj₁ (remQuot {m} g y))) (proj₂ (remQuot {m} g y))) , copySel L (λ i → proj₂ (F i))

-- Some copy label differs from i₀.
data Off {m} (i₀ : Fin m) : ∀ {gs} → Index (map (m *ₙ_) gs) → Set where
  here  : ∀ {g gs y} {ys : Index (map (m *ₙ_) gs)} → proj₁ (remQuot {m} g y) ≢ i₀ → Off i₀ {g ∷ gs} (y , ys)
  there : ∀ {g gs y} {ys : Index (map (m *ₙ_) gs)} → Off i₀ ys → Off i₀ {g ∷ gs} (y , ys)

private
  I-diag : ∀ {n} (a : Fin n) → I a a ≈ 1#
  I-diag zero    = refl
  I-diag (suc a) = I-diag a

  I-off : ∀ {n} {a b : Fin n} → a ≢ b → I a b ≈ 0#
  I-off {a = zero}  {zero}  ne = ⊥-elim (ne P.refl)
  I-off {a = zero}  {suc b} ne = refl
  I-off {a = suc a} {zero}  ne = refl
  I-off {a = suc a} {suc b} ne = I-off (λ eq → ne (P.cong suc eq))

  labelsOf : ∀ {m} gs → Index (map (m *ₙ_) gs) → Index (map (λ _ → m) gs)
  labelsOf gs ys = proj₁ (unpair (copies _ gs) ys)

  off-zero : ∀ {m gs} (i₀ : Fin m) {ys : Index (map (m *ₙ_) gs)} → Off i₀ ys →
    value (diagonal gs i₀) (labelsOf gs ys) ≈ 0#
  off-zero i₀ (here ne)  = trans (*-cong (I-off (λ eq → ne (P.sym eq))) refl) (zeroˡ _)
  off-zero i₀ (there o)  = trans (*-cong refl (off-zero i₀ o)) (zeroʳ _)

  same-or-off : ∀ {m gs fs} (L : Legs gs fs) (i₀ : Fin m) (G : Fin m → Sel gs fs) ys →
    Off i₀ ys ⊎ (value (diagonal gs i₀) (labelsOf gs ys) ≈ 1#
                 × selI (copySel L G) ys ≡ selI (G i₀) (proj₂ (unpair (copies m gs) ys)))
  same-or-off []                    i₀ G tt = inj₂ (refl , P.refl)
  same-or-off {m} (next {g = g} L) i₀ G (y , ys) with proj₁ (remQuot {m} g y) ≟ i₀
  ... | no ne = inj₁ (here ne)
  ... | yes eq with same-or-off L i₀ (λ i → proj₂ (G i)) ys
  ...   | inj₁ o = inj₁ (there o)
  ...   | inj₂ (one , sel) =
    inj₂ ( trans (*-cong (trans (reflexive (P.cong (λ j → I i₀ j) eq)) (I-diag i₀)) one) (*-identityˡ 1#)
         , P.cong₂ _,_ (P.cong (λ j → proj₁ (G j) (proj₂ (remQuot {m} g y))) eq) sel)

-- If each copy reproduces B and disagreeing labels give zeros of A, A restricts to ⟨m⟩ ⊗ B.
sync-restricts : ∀ {m g gs f fs} (L : Legs (g ∷ gs) (f ∷ fs)) (A : Tensor (f ∷ fs)) (B : Tensor (g ∷ gs))
  (F : Fin m → Sel (g ∷ gs) (f ∷ fs)) →
  (∀ i t → A (selI (F i) t) ≈ B t) →
  (∀ y ys → Off (proj₁ (remQuot {m} g y)) ys → A (selI (copySel L F) (y , ys)) ≈ 0#) →
  Restricts A (⟨ m ⟩⊗ B)
sync-restricts {m} {g} {gs} L@(next L′) A B F on off = select-restricts (copySel L F) A (⟨ m ⟩⊗ B) entry
  where
  entry : ∀ y → A (selI (copySel L F) y) ≈ (⟨ m ⟩⊗ B) y
  entry (y , ys) with same-or-off L′ (proj₁ (remQuot {m} g y)) (λ i → proj₂ (F i)) ys
  ... | inj₁ o = trans (off y ys o) (sym (trans (*-cong (trans (unit-entry {m} {g} {gs} i₀ (labelsOf gs ys)) (off-zero i₀ o)) refl) (zeroˡ _)))
    where i₀ = proj₁ (remQuot {m} g y)
  ... | inj₂ (one , sel) =
    trans (reflexive (P.cong (λ ts → A (proj₁ (F i₀) (proj₂ (remQuot {m} g y)) , ts)) sel))
    (trans (on i₀ (proj₂ (unpair (copies m (g ∷ gs)) (y , ys))))
           (sym (trans (*-cong (trans (unit-entry {m} {g} {gs} i₀ (labelsOf gs ys)) one) refl) (*-identityˡ _))))
    where i₀ = proj₁ (remQuot {m} g y)

------------------------------------------------------------------------
-- Words of degree k

-- Every leg of an embedded index carries the tag word w.
Tagged : ∀ {ds es fs gs n} → Zip _+ₙ_ ds es fs → Sel gs (map (_^ n) fs) → Vec Bool n → Set
Tagged {gs = []}     end                 _       w = ⊤
Tagged {gs = _ ∷ _}  end                 ()      w
Tagged {gs = []}     (leg z)             ()      w
Tagged {gs = _ ∷ _} {n} (leg {d = d} {e} z) (σ , s) w = (∀ t → wordLeg {d} {e} n (σ t) ≡ w) × Tagged z s w

private
  embAt : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) a b (w : Vec Bool n) → ones w ≡ a → zeros w ≡ b →
    Sel (blockShape z a b) (map (_^ n) fs)
  embAt z _ _ w P.refl P.refl = embSel z w

  tagged-emb : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) (w : Vec Bool n) → Tagged z (embSel z w) w
  tagged-emb end                 w = tt
  tagged-emb (leg {d = d} {e} z) w = emb-word {d} {e} w , tagged-emb z w

  tagged-at : ∀ {ds es fs n} (z : Zip _+ₙ_ ds es fs) a b (w : Vec Bool n) p q → Tagged z (embAt z a b w p q) w
  tagged-at z _ _ w P.refl P.refl = tagged-emb z w

  legs : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) a b n → Legs (blockShape z a b) (map (_^ n) fs)
  legs end     a b n = []
  legs (leg z) a b n = next (legs z a b n)

  word-zero : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) k x xs →
    word (leg {d = d} {e} z) k (x , xs) zero ≡ wordLeg {d} {e} k x
  word-zero z zero    x xs = P.refl
  word-zero {fs = fs} z (suc k) x xs =
    P.cong₂ _∷_ P.refl (word-zero z k _ (proj₂ (unpair (power-step fs k) xs)))

  word-suc : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) k x xs a →
    word (leg {d = d} {e} z) k (x , xs) (suc a) ≡ word z k xs a
  word-suc z zero    x xs a = P.refl
  word-suc {fs = fs} z (suc k) x xs a =
    P.cong₂ _∷_ P.refl (word-suc z k _ (proj₂ (unpair (power-step fs k) xs)) a)

  -- A disagreeing copy label is a leg whose tag word differs from W i₀.
  off-word : ∀ {ds es fs gs m n} (z : Zip _+ₙ_ ds es fs) (L : Legs gs (map (_^ n) fs))
    (W : Fin m → Vec Bool n) (inj : ∀ i j → W i ≡ W j → i ≡ j)
    (F : Fin m → Sel gs (map (_^ n) fs)) (tg : ∀ i → Tagged z (F i) (W i)) (i₀ : Fin m) ys →
    Off i₀ ys → Σ (Fin (length fs)) (λ a → word z n (selI (copySel L F) ys) a ≢ W i₀)
  off-word end () W inj F tg i₀ ys (here _)
  off-word {m = m} {n} (leg z) (next {g = g} L) W inj F tg i₀ (y , ys) (here ne) =
    zero , λ eq → ne (inj _ _ (P.trans (P.sym (proj₁ (tg j) t))
                               (P.trans (P.sym (word-zero z n _ (selI (copySel L (λ i → proj₂ (F i))) ys))) eq)))
    where j = proj₁ (remQuot {m} g y)
          t = proj₂ (remQuot {m} g y)
  off-word {m = m} {n} (leg z) (next {g = g} L) W inj F tg i₀ (y , ys) (there o)
    with off-word z L W inj (λ i → proj₂ (F i)) (λ i → proj₂ (tg i)) i₀ ys o
  ... | a , ne = suc a , λ eq → ne (P.trans (P.sym (word-suc z n _ _ a)) eq)

module _ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) (S : Tensor (d ∷ ds)) (T : Tensor (e ∷ es)) where
  private
    Z = leg {d = d} {e = e} z

    entry-at : ∀ {n} k l (w : Vec Bool n) p q t →
      power (direct Z S T) n (selI (embAt Z k l w p q) t) ≈ block Z S T k l t
    entry-at _ _ w P.refl P.refl t = word-entry z S T w t

  -- m distinct words with k ones and l zeros give m synchronized copies of S^{⊗k} ⊗ T^{⊗l}.
  words-restrict : ∀ {m n} k l (W : Fin m → Vec Bool n) (inj : ∀ i j → W i ≡ W j → i ≡ j)
    (p : ∀ i → ones (W i) ≡ k) (q : ∀ i → zeros (W i) ≡ l) →
    Restricts (power (direct Z S T) n) (⟨ m ⟩⊗ block Z S T k l)
  words-restrict {m} {n} k l W inj p q =
    sync-restricts L (power (direct Z S T) n) (block Z S T k l) F
      (λ i → entry-at k l (W i) (p i) (q i))
      off
    where
    F : Fin m → Sel (blockShape Z k l) (map (_^ n) (d +ₙ e ∷ fs))
    F i = embAt Z k l (W i) (p i) (q i)
    L = legs Z k l n
    tg : ∀ i → Tagged Z (F i) (W i)
    tg i = tagged-at Z k l (W i) (p i) (q i)
    off : ∀ y ys → Off (proj₁ (remQuot {m} (d ^ k *ₙ e ^ l) y)) ys →
      power (direct Z S T) n (selI (copySel L F) (y , ys)) ≈ 0#
    off y ys o with off-word z (legs z k l n) W inj (λ i → proj₂ (F i)) (λ i → proj₂ (tg i)) i₀ ys o
      where i₀ = proj₁ (remQuot {m} (d ^ k *ₙ e ^ l) y)
    ... | a , ne = tagged-zero Z S T n (selI (copySel L F) (y , ys)) zero (suc a)
      λ eq → ne (P.trans (P.sym (word-suc z n _ _ a))
                 (P.trans (P.sym eq) (P.trans (word-zero z n _ _) (proj₁ (tg i₀) t))))
      where i₀ = proj₁ (remQuot {m} (d ^ k *ₙ e ^ l) y)
            t  = proj₂ (remQuot {m} (d ^ k *ₙ e ^ l) y)

  private
    ones+zeros : ∀ {n} (w : Vec Bool n) → ones w +ₙ zeros w ≡ n
    ones+zeros []          = P.refl
    ones+zeros (true  ∷ w) = P.cong suc (ones+zeros w)
    ones+zeros {suc n} (false ∷ w) = P.trans (+-suc (ones w) (zeros w)) (P.cong suc (ones+zeros w))

  -- (S ⊕ T)^{⊗n} restricts to C(n,k) synchronized copies of S^{⊗k} ⊗ T^{⊗(n−k)}.
  grouped-word-projection : ∀ n k →
    Restricts (power (direct Z S T) n) (⟨ choose n k ⟩⊗ block Z S T k (n ∸ k))
  grouped-word-projection n k =
    words-restrict k (n ∸ k) (decode {n} {k}) unique ones-k zeros-k
    where
    ones-k : ∀ i → ones (decode {n} {k} i) ≡ k
    ones-k i = P.trans (ones≡degree (decode {n} {k} i)) (weight i)
    zeros-k : ∀ i → zeros (decode {n} {k} i) ≡ n ∸ k
    zeros-k i = P.trans (P.sym (m+n∸m≡n k (zeros (decode {n} {k} i))))
                        (P.cong (_∸ k) (P.trans (P.cong (_+ₙ zeros (decode {n} {k} i)) (P.sym (ones-k i)))
                                                (ones+zeros (decode {n} {k} i))))
