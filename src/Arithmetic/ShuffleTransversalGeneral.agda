{-# OPTIONS --safe --without-K #-}

-- The coset hypothesis of Garnir vanishing for the Young subgroup S_a × S_b ⊂ S_{a+b}.
--
-- R₀ = the shuffles Sh(a,b): permutations of Fin (a+b) increasing on {i < a} and on {i ≥ a};
-- H₀ = the Young subgroup: permutations preserving {i < a}.  Both are decidable filters of
-- `allSPerms (a+b)`.  By Arithmetic.ShuffleFactorisation every permutation is r ∘ h with r ∈ R₀,
-- h ∈ H₀, uniquely, so the product list R₀ ⋆ H₀ has no repetitions (`shuffle-unique-general`)
-- and the members of allSPerms (a+b) (`shuffle-members-general`).  `coset-general` is the `coset`
-- field of Arithmetic.GarnirCosetReduction.coset-from-bag.  For a = 1 compare
-- Arithmetic.ShuffleTransversal (explicit cycles).
-- References: Sagan, The Symmetric Group, 2nd ed., §1.1, §2.9; Stanley, EC1, Prop. 1.3.17.

module Arithmetic.ShuffleTransversalGeneral where

open import Data.Bool.Base using (Bool; true; false; _xor_)
import Data.Bool.Properties as BoolP
open import Data.Nat.Base as ℕ using (ℕ; _+_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; toℕ; _<_)
import Data.Fin.Properties as FinP
import Data.Fin.Permutation as FP
open import Data.List.Base using (List; []; _∷_; map; concatMap; _++_; filter)
import Data.List.Relation.Binary.Permutation.Setoid as Perm
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
import Data.List.Relation.Unary.Unique.Setoid.Properties as UniqueSP
import Data.List.Membership.Setoid as Membership
import Data.List.Membership.Setoid.Properties as MemP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.Any as Any
import Data.List.Relation.Unary.Any.Properties as AnyP
import Data.List.Relation.Unary.AllPairs.Properties as APP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Nullary using (¬_; Dec)
open import Relation.Nullary.Decidable using (_→?_; _×?_; ¬?)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)

open import Arithmetic.SignedPermutationAction using (SPerm; _∘ₚ_)
open SPerm
open import Arithmetic.SignedPermutationList
  using (_≈ₛ_; mk≈; SPermSetoid; allSPerms; allSPerms-unique; allSPerms-complete; sp; Honest)
open _≈ₛ_
open import Arithmetic.PermutationSign using (sgnB; sgnB-∘; sgnB-cong)
open import Arithmetic.PermutationEnumeration using (allPerms)
open import Arithmetic.MonotonePermutation using (perm-inj)
open import Arithmetic.ShuffleFactorisation
open import Arithmetic.ShuffleTransversal using (_⋆'_)
open import Arithmetic.SignedPermutationExtend using (Emb)
open import Arithmetic.GarnirCosetReduction using (coset-from-bag)
open import Arithmetic.SignedRepresentation using (Representation)

private
  to : ∀ {m} → SPerm (Fin m) → Fin m → Fin m
  to p = Inverse.to (π p)

  incrOn-resp : ∀ {m} {P : Fin m → Set} {f g : Fin m → Fin m} → (∀ x → f x ≡ g x) → IncrOn P f → IncrOn P g
  incrOn-resp e mo i j Pi Pj lt = subst₂ _<_ (e i) (e j) (mo i j Pi Pj lt)

  bp-resp : ∀ {m} a {f g : Fin m → Fin m} → (∀ x → f x ≡ g x) → BlockPres a f → BlockPres a g
  bp-resp a e bp i = (λ Ai → subst (A a) (e i) (proj₁ (bp i) Ai)) , (λ Ai → proj₂ (bp i) (subst (A a) (sym (e i)) Ai))

  sign-eq : ∀ {m} {p q : SPerm (Fin m)} → Honest p → Honest q → (∀ z → to p z ≡ to q z) → sign p ≡ sign q
  sign-eq hp hq e = trans hp (trans (sgnB-cong e) (sym hq))

  xor-cancel : ∀ s x y → (s xor x) ≡ (s xor y) → x ≡ y
  xor-cancel false x y e = e
  xor-cancel true false false _ = refl
  xor-cancel true true true _ = refl
  xor-cancel true false true ()
  xor-cancel true true false ()

  ∘-cong : ∀ {m} {x x' y y' : SPerm (Fin m)} → x ≈ₛ x' → y ≈ₛ y' → (x ∘ₚ y) ≈ₛ (x' ∘ₚ y')
  ∘-cong {x' = x'} ex ey = mk≈ (λ z → trans (fun≈ ex _) (cong (to x') (fun≈ ey z))) (cong₂ _xor_ (sign≈ ex) (sign≈ ey))

  ∘-injʳ : ∀ {m} (r : SPerm (Fin m)) {x y} → (r ∘ₚ x) ≈ₛ (r ∘ₚ y) → x ≈ₛ y
  ∘-injʳ r {x} {y} e = mk≈ (λ z → perm-inj (π r) {to x z} {to y z} (fun≈ e z)) (xor-cancel (sign r) (sign x) (sign y) (sign≈ e))

  honest-∘ : ∀ {m} {x y : SPerm (Fin m)} → Honest x → Honest y → Honest (x ∘ₚ y)
  honest-∘ {x = x} {y} hx hy =
    trans (cong₂ _xor_ hx hy) (sym (sgnB-∘ {g = to x} {h = to y} (λ u v → perm-inj (π x)) (λ u v → perm-inj (π y))))

  honest-resp : ∀ {m} {p q : SPerm (Fin m)} → p ≈ₛ q → Honest p → Honest q
  honest-resp e hp = trans (sym (sign≈ e)) (trans hp (sgnB-cong (fun≈ e)))

module _ (a b : ℕ) where

  Rok Hok : SPerm (Fin (a + b)) → Set
  Rok p = Honest p × Incr a (to p)
  Hok p = Honest p × BlockPres a (to p)

  private
    S = SPermSetoid (a + b)

    decA : ∀ (i : Fin (a + b)) → Dec (A a i)
    decA i = toℕ i ℕP.<? a

    decIncrOn : (P : Fin (a + b) → Set) → (∀ i → Dec (P i)) → (f : Fin (a + b) → Fin (a + b)) → Dec (IncrOn P f)
    decIncrOn P P? f = FinP.all? λ i → FinP.all? λ j →
      P? i →? (P? j →? ((i FinP.<? j) →? (f i FinP.<? f j)))

    decIncr : ∀ f → Dec (Incr a f)
    decIncr f = decIncrOn (A a) decA f ×? decIncrOn (λ i → ¬ A a i) (λ i → ¬? (decA i)) f

    decBP : ∀ f → Dec (BlockPres a f)
    decBP f = FinP.all? λ i → ((decA i →? decA (f i)) ×? (decA (f i) →? decA i))

    decHonest : ∀ (p : SPerm (Fin (a + b))) → Dec (Honest p)
    decHonest p = sign p BoolP.≟ sgnB (to p)

    Rok? : ∀ (p : SPerm (Fin (a + b))) → Dec (Rok p)
    Rok? p = decHonest p ×? decIncr (to p)

    Hok? : ∀ (p : SPerm (Fin (a + b))) → Dec (Hok p)
    Hok? p = decHonest p ×? decBP (to p)

    Rok-resp : ∀ {p q} → p ≈ₛ q → Rok p → Rok q
    Rok-resp e (h , iA , iN) =
      honest-resp e h , incrOn-resp (fun≈ e) iA , incrOn-resp (fun≈ e) iN

    Hok-resp : ∀ {p q} → p ≈ₛ q → Hok p → Hok q
    Hok-resp e (h , bp) = honest-resp e h , bp-resp a (fun≈ e) bp

  -- shuffles and the Young subgroup S_a × S_b
  R₀ H₀ : List (SPerm (Fin (a + b)))
  R₀ = filter Rok? (allSPerms (a + b))
  H₀ = filter Hok? (allSPerms (a + b))

  private
    R-all : All Rok R₀
    R-all = AllP.all-filter Rok? (allSPerms (a + b))

    H-all : All Hok H₀
    H-all = AllP.all-filter Hok? (allSPerms (a + b))

    R-unique : UniqueS.Unique S R₀
    R-unique = UniqueSP.filter⁺ S Rok? (allSPerms-unique (a + b))

    H-unique : UniqueS.Unique S H₀
    H-unique = UniqueSP.filter⁺ S Hok? (allSPerms-unique (a + b))

    factor-inj : ∀ {x x' y y' : SPerm (Fin (a + b))} → Rok x → Rok x' → Hok y → Hok y' → (x ∘ₚ y) ≈ₛ (x' ∘ₚ y') → x ≈ₛ x' × y ≈ₛ y'
    factor-inj {x} {x'} {y} {y'} (hx , ix) (hx' , ix') (hy , by) (hy' , by') e with
      factor-unique a (π x) (π x') (π y) (π y') ix ix' by by' (fun≈ e)
    ... | rr , hh = mk≈ rr (sign-eq {p = x} {q = x'} hx hx' rr) , mk≈ hh (sign-eq {p = y} {q = y'} hy hy' hh)

    -- r ∘ h ≉ r' ∘ h' for every h' ∈ H when r ≉ r'
    sep-row : ∀ {r r' : SPerm (Fin (a + b))} → Rok r → Rok r' → ¬ r ≈ₛ r' → ∀ {h : SPerm (Fin (a + b))} → Hok h → ∀ (H : List (SPerm (Fin (a + b)))) → All Hok H →
              All (λ h' → ¬ (r ∘ₚ h) ≈ₛ (r' ∘ₚ h')) H
    sep-row rr rr' ne hh [] [] = []
    sep-row {r} {r'} rr rr' ne {h} hh (h' ∷ H) (hh' ∷ hs) =
      (λ e → ne (proj₁ (factor-inj {r} {r'} {h} {h'} rr rr' hh hh' e))) ∷ sep-row {r} {r'} rr rr' ne {h} hh H hs

    sep-block : ∀ {r : SPerm (Fin (a + b))} → Rok r → ∀ {h : SPerm (Fin (a + b))} → Hok h → ∀ (R' : List (SPerm (Fin (a + b)))) → All (λ r' → ¬ r ≈ₛ r') R' → All Rok R' →
                All (λ z → ¬ (r ∘ₚ h) ≈ₛ z) (R' ⋆' H₀)
    sep-block rr hh [] [] [] = []
    sep-block {r} rr {h} hh (r' ∷ R') (ne ∷ nes) (rr' ∷ rs) =
      AllP.++⁺ (AllP.map⁺ {f = r' ∘ₚ_} (sep-row {r} {r'} rr rr' ne {h} hh H₀ H-all)) (sep-block {r} rr {h} hh R' nes rs)

    map-unique : ∀ (r : SPerm (Fin (a + b))) (H : List (SPerm (Fin (a + b)))) → UniqueS.Unique S H → UniqueS.Unique S (map (r ∘ₚ_) H)
    map-unique r H u = UniqueSP.map⁺ S S {f = r ∘ₚ_} (∘-injʳ r) u

    ⋆-unique : ∀ (R : List (SPerm (Fin (a + b)))) → UniqueS.Unique S R → All Rok R → UniqueS.Unique S (R ⋆' H₀)
    ⋆-unique [] u [] = []
    ⋆-unique (r ∷ R) (nes ∷ u) (rr ∷ rs) =
      APP.++⁺ (map-unique r H₀ H-unique) (⋆-unique R u rs)
        (AllP.map⁺ {f = r ∘ₚ_} (All.map (λ {h} hh → sep-block {r} rr {h} hh R nes rs) H-all))

  shuffle-unique-general : UniqueS.Unique S (R₀ ⋆' H₀)
  shuffle-unique-general = ⋆-unique R₀ R-unique R-all

  private
    open Membership S using (_∈_)

    ⋆-honest : ∀ (R H : List (SPerm (Fin (a + b)))) → All Honest R → All Honest H → All Honest (R ⋆' H)
    ⋆-honest []      H hR hH = []
    ⋆-honest (r ∷ R) H (hr ∷ hR) hH =
      AllP.++⁺ (AllP.map⁺ {f = r ∘ₚ_} (All.map (λ {h} hh → honest-∘ {x = r} {h} hr hh) hH))
               (⋆-honest R H hR hH)

    honest-∈ : ∀ {z : SPerm (Fin (a + b))} {L} → All Honest L → z ∈ L → Honest z
    honest-∈ (hx ∷ _)  (here e)  = honest-resp (Setoid.sym S e) hx
    honest-∈ (_ ∷ hs)  (there m) = honest-∈ hs m

    ⋆-∈ : ∀ {x y : SPerm (Fin (a + b))} {R H} → x ∈ R → y ∈ H → (x ∘ₚ y) ∈ (R ⋆' H)
    ⋆-∈ {R = r ∷ R} {H} (here e)  ay =
      AnyP.++⁺ˡ (AnyP.map⁺ {f = r ∘ₚ_} (Any.map (λ e' → ∘-cong e e') ay))
    ⋆-∈ {R = r ∷ R} {H} (there ax) ay =
      AnyP.++⁺ʳ (map (r ∘ₚ_) H) (⋆-∈ ax ay)

  shuffle-into-general : ∀ {z} → z ∈ (R₀ ⋆' H₀) → z ∈ allSPerms (a + b)
  shuffle-into-general m =
    allSPerms-complete _
      (honest-∈ (⋆-honest R₀ H₀ (All.map proj₁ R-all) (All.map proj₁ H-all)) m)

  private
    onto-ρ : ∀ {z : SPerm (Fin (a + b))} (ρ : FP.Permutation (a + b) (a + b)) → z ≈ₛ sp ρ → z ∈ (R₀ ⋆' H₀)
    onto-ρ {z} ρ z≈ρ with factor-exists a b ρ
    ... | r , h , incr , bp , back = Any.map (λ w → Setoid.trans S z≈xy w) (⋆-∈ xin yin)
      where
      x y : SPerm (Fin (a + b))
      x = sp r
      y = sp h
      xin : x ∈ R₀
      xin = MemP.∈-filter⁺ S Rok? Rok-resp (allSPerms-complete x refl) (refl , incr)
      yin : y ∈ H₀
      yin = MemP.∈-filter⁺ S Hok? Hok-resp (allSPerms-complete y refl) (refl , bp)
      inj : ∀ (ρ' : FP.Permutation (a + b) (a + b)) → ∀ u v → FP._⟨$⟩ʳ_ ρ' u ≡ FP._⟨$⟩ʳ_ ρ' v → u ≡ v
      inj ρ' u v = perm-inj ρ'
      z≈xy : z ≈ₛ (x ∘ₚ y)
      z≈xy = mk≈ (λ u → trans (fun≈ z≈ρ u) (back u))
        (trans (sign≈ z≈ρ)
          (trans (sgnB-cong back) (sgnB-∘ {g = FP._⟨$⟩ʳ_ r} {h = FP._⟨$⟩ʳ_ h} (inj r) (inj h))))

  shuffle-onto-general : ∀ {z} → z ∈ allSPerms (a + b) → z ∈ (R₀ ⋆' H₀)
  shuffle-onto-general {z} m with Any.satisfied (AnyP.map⁻ m)
  ... | ρ , z≈ρ = onto-ρ ρ z≈ρ

  shuffle-members-general :
    (∀ {z} → z ∈ (R₀ ⋆' H₀) → z ∈ allSPerms (a + b)) ×
    (∀ {z} → z ∈ allSPerms (a + b) → z ∈ (R₀ ⋆' H₀))
  shuffle-members-general = shuffle-into-general , shuffle-onto-general

  -- the `coset` field of Garnir vanishing for S_a × S_b ⊂ S_{a+b}
  coset-general : ∀ {c ℓ} {N : ℕ} (ρ : Representation _ c ℓ) (E : Emb (a + b) N) → _
  coset-general ρ E = coset-from-bag ρ E R₀ H₀ shuffle-unique-general
    shuffle-into-general shuffle-onto-general

  -- every member of H₀ preserves the blocks
  H₀-Hok : All Hok H₀
  H₀-Hok = H-all

  -- every member of R₀ is block-increasing
  R₀-Rok : All Rok R₀
  R₀-Rok = R-all

  -- the identity is a shuffle, and it occurs exactly once in R₀:  R₀ ↭ id ∷ R' with id ∉ R'
  id-∈-R₀ : sp FP.id ∈ R₀
  id-∈-R₀ = MemP.∈-filter⁺ S Rok? Rok-resp (allSPerms-complete (sp FP.id) refl)
              (refl , ((λ _ _ _ _ lt → lt) , (λ _ _ _ _ lt → lt)))
    where open Membership S using (_∈_)

  id-once : ∃ λ (R' : List (SPerm (Fin (a + b)))) →
    (Perm._↭_ S R₀ (sp FP.id ∷ R')) × All (λ z → ¬ (sp FP.id ≈ₛ z)) R'
  id-once with remove S id-∈-R₀
    where open import Arithmetic.UniqueListPermutation using (remove)
  ... | R' , p with Unique-↭ S p R-unique
    where open import Arithmetic.UniqueListPermutation using (Unique-↭)
  ...   | nes ∷ _ = R' , p , nes
