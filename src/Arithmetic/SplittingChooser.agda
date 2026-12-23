{-# OPTIONS --safe --without-K #-}
-- The splitting-line chooser for the cut tree of Eto's Lemma A.9.
--
-- Sites are the indices of `pts : Vec Point n` and Z ⊆ Fin n.  A
-- `SplitWitness` is a line through two distinct sites i, j of Z with sites
-- u, v of Z strictly on its two sides.
--
--   split-complete  if pts is injective on Z, |Z| ≥ 4 and Z has a
--                   non-collinear triple, a witness exists (Lemma A.7(a)):
--                   a fourth site d of Z exists by counting, and
--                   Arithmetic.SplittingLine.split4 splits the quadruple.
--   choose          decides by exhaustive search whether a witness exists,
--                   returning it (`nothing` otherwise).
--   cutOf           the witness gives a `Cut Z` of Arithmetic.CutTree for
--                   any seam mask E with |E| ≤ 2: the sign of orient at each
--                   site, with the counts 2 ≤ |Z ∩ line|, 1 ≤ |Z ∩ side±|.
--
-- Choosing E as the extremes of the seam Z ∩ line is a separate step.
module Arithmetic.SplittingChooser where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)
open import Arithmetic.CutTreeMeasure
open import Arithmetic.Orientation
open import Arithmetic.SplittingLine
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; any?)
open import Data.Fin.Subset using (Subset; _∈_; _∉_; _⊆_; _⊂_; ⁅_⁆; _∪_; _∩_; ∣_∣) renaming (⊥ to ∅)
open import Data.Fin.Subset.Properties
  using (_∈?_; ⊥⊆; ∉⊥; ∣⊥∣≡0; ∣⁅x⁆∣≡1; x∈⁅x⁆; x∈⁅y⁆⇒x≡y; x∈p∩q⁺; x∈p∩q⁻; p⊂q⇒∣p∣<∣q∣; p⊆q⇒∣p∣≤∣q∣; x∈p∪q⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _≤_; _+_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup; tabulate; map)
open import Data.Vec.Properties using (lookup∘tabulate; lookup-map; lookup⇒[]=; []=⇒lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; _×?_; ¬?)
open import Relation.Nullary.Negation.Core using (¬_)

module _ {n : ℕ} (pts : Vec Point n) where
  open import Arithmetic.CutTree {n}

  P : Fin n → Point
  P = lookup pts

  SplitWitness : Subset n → Set
  SplitWitness Z = Σ (Fin n) λ i → Σ (Fin n) λ j → Σ (Fin n) λ u → Σ (Fin n) λ v →
    (i ∈ Z × (j ∈ Z × (u ∈ Z × v ∈ Z))) × i ≢ j × 0ℚ < orient (P i) (P j) (P u) × orient (P i) (P j) (P v) < 0ℚ

  ------------------------------------------------------------------
  -- Decision by exhaustive search

  split? : ∀ (Z : Subset n) → Dec (SplitWitness Z)
  split? Z = any? λ i → any? λ j → any? λ u → any? λ v →
    ((i ∈? Z) ×? ((j ∈? Z) ×? ((u ∈? Z) ×? (v ∈? Z)))) ×?
    (¬? (i ≟ j) ×? ((0ℚ Q.<? orient (P i) (P j) (P u)) ×? (orient (P i) (P j) (P v) Q.<? 0ℚ)))

  -- The executable chooser.
  choose : ∀ (Z : Subset n) → Maybe (SplitWitness Z)
  choose Z with split? Z
  ... | yes w = just w
  ... | no _ = nothing

  choose-complete : ∀ (Z : Subset n) → SplitWitness Z → Σ (SplitWitness Z) λ w → choose Z ≡ just w
  choose-complete Z w with split? Z
  ... | yes w′ = w′ , refl
  ... | no ¬w = ⊥-elim (¬w w)

  ------------------------------------------------------------------
  -- Completeness (Lemma A.7(a))

  Injective-on : Subset n → Set
  Injective-on Z = ∀ {i j} → i ∈ Z → j ∈ Z → P i ≡ P j → i ≡ j

  NonCollinear : Subset n → Set
  NonCollinear Z = Σ (Fin n) λ a → Σ (Fin n) λ b → Σ (Fin n) λ c →
    a ∈ Z × (b ∈ Z × (c ∈ Z × ¬ orient (P a) (P b) (P c) ≡ 0ℚ))

  private
    3-set : Fin n → Fin n → Fin n → Subset n
    3-set a b c = ⁅ a ⁆ ∪ (⁅ b ⁆ ∪ ⁅ c ⁆)

    size3 : ∀ a b c → ∣ 3-set a b c ∣ ≤ 3
    size3 a b c = N.≤-trans (size-∪ ⁅ a ⁆ (⁅ b ⁆ ∪ ⁅ c ⁆))
      (N.≤-trans (N.+-monoʳ-≤ _ (size-pair b c)) (N.≤-reflexive (cong (λ k → k + 2) (∣⁅x⁆∣≡1 a))))

    ∈⁅_⁆ : ∀ {x : Fin n} (y : Fin n) → x ≡ y → x ∈ ⁅ y ⁆
    ∈⁅ y ⁆ e = subst (_∈ ⁅ y ⁆) (sym e) (x∈⁅x⁆ y)

  -- a fourth site of Z
  fourth : ∀ (Z : Subset n) (a b c : Fin n) → 4 ≤ ∣ Z ∣ → Σ (Fin n) λ d → d ∈ Z × (d ≢ a × (d ≢ b × d ≢ c))
  fourth Z a b c 4≤ with any? (λ d → (d ∈? Z) ×? (¬? (d ≟ a) ×? (¬? (d ≟ b) ×? ¬? (d ≟ c))))
  ... | yes w = w
  ... | no ¬w = ⊥-elim (N.<⇒≱ 4≤ (N.≤-trans (p⊆q⇒∣p∣≤∣q∣ sub) (size3 a b c)))
    where
    sub : Z ⊆ 3-set a b c
    sub {x} x∈Z with x ≟ a | x ≟ b | x ≟ c
    ... | yes e | _ | _ = x∈p∪q⁺ (inj₁ (∈⁅ a ⁆ e))
    ... | no _ | yes e | _ = x∈p∪q⁺ (inj₂ (x∈p∪q⁺ (inj₁ (∈⁅ b ⁆ e))))
    ... | no _ | no _ | yes e = x∈p∪q⁺ (inj₂ (x∈p∪q⁺ (inj₂ (∈⁅ c ⁆ e))))
    ... | no na | no nb | no nc = ⊥-elim (¬w (x , x∈Z , na , nb , nc))

  private
    idx : Fin n → Fin n → Fin n → Fin n → Data.Fin.Base.Fin 4 → Fin n
    idx a b c d zero = a
    idx a b c d (suc zero) = b
    idx a b c d (suc (suc zero)) = c
    idx a b c d (suc (suc (suc zero))) = d

    idx∈ : ∀ {Z a b c d} → a ∈ Z → b ∈ Z → c ∈ Z → d ∈ Z → ∀ m → idx a b c d m ∈ Z
    idx∈ a∈ b∈ c∈ d∈ zero = a∈
    idx∈ a∈ b∈ c∈ d∈ (suc zero) = b∈
    idx∈ a∈ b∈ c∈ d∈ (suc (suc zero)) = c∈
    idx∈ a∈ b∈ c∈ d∈ (suc (suc (suc zero))) = d∈

    eq : ∀ a b c d m → quad (P a) (P b) (P c) (P d) m ≡ P (idx a b c d m)
    eq a b c d zero = refl
    eq a b c d (suc zero) = refl
    eq a b c d (suc (suc zero)) = refl
    eq a b c d (suc (suc (suc zero))) = refl

    ret : ∀ {p q r p′ q′ r′} → p ≡ p′ → q ≡ q′ → r ≡ r′ → orient p q r ≡ orient p′ q′ r′
    ret refl refl refl = refl

  split-complete : ∀ (Z : Subset n) → Injective-on Z → 4 ≤ ∣ Z ∣ → NonCollinear Z → SplitWitness Z
  split-complete Z inj 4≤ (a , b , c , a∈ , b∈ , c∈ , nz) with fourth Z a b c 4≤
  ... | d , d∈ , da , db , dc with split4 (P a) (P b) (P c) (P d) nz
        (λ e → da (inj d∈ a∈ e)) (λ e → db (inj d∈ b∈ e)) (λ e → dc (inj d∈ c∈ e))
  ...   | splitLine i j k l i≢j pos neg =
    I i , I j , I k , I l , (m i , m j , m k , m l) , ne , pos′ , neg′
    where
    I = idx a b c d
    m = idx∈ {Z} a∈ b∈ c∈ d∈
    pos′ : 0ℚ < orient (P (I i)) (P (I j)) (P (I k))
    pos′ = subst (0ℚ <_) (ret (eq a b c d i) (eq a b c d j) (eq a b c d k)) pos
    neg′ : orient (P (I i)) (P (I j)) (P (I l)) < 0ℚ
    neg′ = subst (_< 0ℚ) (ret (eq a b c d i) (eq a b c d j) (eq a b c d l)) neg
    ne : I i ≢ I j
    ne e = Q.<-irrefl (sym (trans (cong (λ t → orient (P (I i)) (P t) (P (I k))) (sym e)) (orient-same₁ (P (I i)) (P (I k))))) pos′

  ------------------------------------------------------------------
  -- The cut of Z determined by a witness

  private
    signOf : ∀ {p q r} → Orientation p q r → Sign
    signOf (ccw _) = ⊕
    signOf (collinear _) = 0s
    signOf (cw _) = ⊖

    sign-pos : ∀ {p q r} (o : Orientation p q r) → 0ℚ < orient p q r → signOf o ≡ ⊕
    sign-pos (ccw _) _ = refl
    sign-pos (collinear z) pos = ⊥-elim (Q.<-irrefl (sym z) pos)
    sign-pos (cw ng) pos = ⊥-elim (Q.<-asym pos ng)

    sign-neg : ∀ {p q r} (o : Orientation p q r) → orient p q r < 0ℚ → signOf o ≡ ⊖
    sign-neg (ccw ps) ng = ⊥-elim (Q.<-asym ps ng)
    sign-neg (collinear z) ng = ⊥-elim (Q.<-irrefl z ng)
    sign-neg (cw _) _ = refl

    sign-zero : ∀ {p q r} (o : Orientation p q r) → orient p q r ≡ 0ℚ → signOf o ≡ 0s
    sign-zero (ccw ps) z = ⊥-elim (Q.<-irrefl (sym z) ps)
    sign-zero (collinear _) _ = refl
    sign-zero (cw ng) z = ⊥-elim (Q.<-irrefl z ng)

    ssOf : Fin n → Fin n → Vec Sign n
    ssOf i j = tabulate λ k → signOf (orientation (P i) (P j) (P k))

    isSide-self : ∀ s → isSide s s ≡ Data.Fin.Subset.inside
    isSide-self ⊕ = refl
    isSide-self 0s = refl
    isSide-self ⊖ = refl

    in-part : ∀ s (ss : Vec Sign n) Z k → k ∈ Z → lookup ss k ≡ s → k ∈ part s ss Z
    in-part s ss Z k k∈ e = x∈p∩q⁺ (k∈ , lookup⇒[]=  k (map (isSide s) ss)
      (trans (lookup-map k (isSide s) ss) (trans (cong (isSide s) e) (isSide-self s))))

    nonempty : ∀ {S : Subset n} {x} → x ∈ S → 1 ≤ ∣ S ∣
    nonempty {S} {x} x∈S = subst (λ k → Data.Nat.Base.suc k ≤ ∣ S ∣) (∣⊥∣≡0 n) (p⊂q⇒∣p∣<∣q∣ (⊥⊆ , x , x∈S , ∉⊥))

    two : ∀ {S : Subset n} {i j} → i ≢ j → i ∈ S → j ∈ S → 2 ≤ ∣ S ∣
    two {S} {i} {j} i≢j i∈S j∈S = subst (λ k → Data.Nat.Base.suc k ≤ ∣ S ∣) (∣⁅x⁆∣≡1 i)
      (p⊂q⇒∣p∣<∣q∣ ((λ {x} x∈ → subst (_∈ S) (sym (x∈⁅y⁆⇒x≡y i x∈)) i∈S) , j , j∈S , λ j∈ → i≢j (sym (x∈⁅y⁆⇒x≡y i j∈))))

    look : ∀ i j k → lookup (ssOf i j) k ≡ signOf (orientation (P i) (P j) (P k))
    look i j k = lookup∘tabulate (λ k → signOf (orientation (P i) (P j) (P k))) k

  cutOf : ∀ {Z} → SplitWitness Z → (E : Subset n) → ∣ E ∣ ≤ 2 → Cut Z
  cutOf {Z} (i , j , u , v , (i∈ , j∈ , u∈ , v∈) , i≢j , pos , neg) E E≤2 = record
    { ss = ssOf i j
    ; E = E
    ; E≤2 = E≤2
    ; line≥2 = two i≢j (in-part 0s (ssOf i j) Z i i∈ iz) (in-part 0s (ssOf i j) Z j j∈ jz)
    ; side⁺≥1 = nonempty (in-part ⊕ (ssOf i j) Z u u∈ (trans (look i j u) (sign-pos (orientation _ _ _) pos)))
    ; side⁻≥1 = nonempty (in-part ⊖ (ssOf i j) Z v v∈ (trans (look i j v) (sign-neg (orientation _ _ _) neg)))
    }
    where
    iz : lookup (ssOf i j) i ≡ 0s
    iz = trans (look i j i) (sign-zero (orientation _ _ _) (orient-same₂ (P i) (P j)))
    jz : lookup (ssOf i j) j ≡ 0s
    jz = trans (look i j j) (sign-zero (orientation _ _ _) (orient-same₃ (P i) (P j)))

  ------------------------------------------------------------------
  -- The seam of the cut: Z ∩ line, read back from the signs

  -- The sign vector of the cut of the witness (i, j, …).
  seamSigns : Fin n → Fin n → Vec Sign n
  seamSigns = ssOf

  cutOf-ss : ∀ {Z} (w : SplitWitness Z) E h → Cut.ss (cutOf w E h) ≡ seamSigns (proj₁ w) (proj₁ (proj₂ w))
  cutOf-ss (i , j , _) E h = refl

  private
    isSide⇒ : ∀ s t → isSide s t ≡ Data.Fin.Subset.inside → t ≡ s
    isSide⇒ ⊕ ⊕ _ = refl
    isSide⇒ 0s 0s _ = refl
    isSide⇒ ⊖ ⊖ _ = refl
    isSide⇒ ⊕ 0s ()
    isSide⇒ ⊕ ⊖ ()
    isSide⇒ 0s ⊕ ()
    isSide⇒ 0s ⊖ ()
    isSide⇒ ⊖ ⊕ ()
    isSide⇒ ⊖ 0s ()

    zero-sign : ∀ {p q r} (o : Orientation p q r) → signOf o ≡ 0s → orient p q r ≡ 0ℚ
    zero-sign (ccw _) ()
    zero-sign (collinear z) _ = z
    zero-sign (cw _) ()

  -- k lies on the line of the cut exactly when k ∈ Z and orient (P i) (P j) (P k) = 0.
  online⇒ : ∀ i j Z k → k ∈ online (seamSigns i j) Z → k ∈ Z × orient (P i) (P j) (P k) ≡ 0ℚ
  online⇒ i j Z k m with x∈p∩q⁻ _ _ m
  ... | k∈Z , k∈side = k∈Z , zero-sign (orientation (P i) (P j) (P k))
    (trans (sym (look i j k)) (isSide⇒ 0s _ (trans (sym (lookup-map k (isSide 0s) (ssOf i j))) ([]=⇒lookup k∈side))))

  ⇒online : ∀ i j Z k → k ∈ Z → orient (P i) (P j) (P k) ≡ 0ℚ → k ∈ online (seamSigns i j) Z
  ⇒online i j Z k k∈ z = in-part 0s (ssOf i j) Z k k∈ (trans (look i j k) (sign-zero (orientation _ _ _) z))

  -- The strict sides of the cut contain the witnesses u and v.
  open⁺∋ : ∀ i j Z u → u ∈ Z → 0ℚ < orient (P i) (P j) (P u) → u ∈ open⁺ (seamSigns i j) Z
  open⁺∋ i j Z u u∈ pos = in-part ⊕ (ssOf i j) Z u u∈ (trans (look i j u) (sign-pos (orientation _ _ _) pos))

  open⁻∋ : ∀ i j Z v → v ∈ Z → orient (P i) (P j) (P v) < 0ℚ → v ∈ open⁻ (seamSigns i j) Z
  open⁻∋ i j Z v v∈ neg = in-part ⊖ (ssOf i j) Z v v∈ (trans (look i j v) (sign-neg (orientation _ _ _) neg))

  -- The chooser of cuts, for a given choice of seam masks.
  chooseCut : (seam : ∀ Z → SplitWitness Z → Σ (Subset n) λ E → ∣ E ∣ ≤ 2) → ∀ Z → Maybe (Cut Z)
  chooseCut seam Z with choose Z
  ... | nothing = nothing
  ... | just w = just (cutOf w (proj₁ (seam Z w)) (proj₂ (seam Z w)))
