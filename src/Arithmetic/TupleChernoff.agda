{-# OPTIONS --safe --without-K #-}
module Arithmetic.TupleChernoff where

-- Lemma 7 of the C2 plan (fermionic-state-count-C2-reviewed.md §3), cleared:
-- the number of m-tuples (T₀,…,T_{m−1}) of states on n modes with
-- Σⱼ energy Tⱼ ≤ V is at most 2^V · 3^m, for every n.
--
-- 1. `tuple-count`: this number equals `count (rep m ws) V` for the odd
--    weights ws = 1, 3, 5, … (Arithmetic.SubsetSums), so the Chernoff bound
--    `EnergyCounting.count-bound` at t = 1/2 gives
--        count · D^m ≤ 2^V · N^m,   D = ∏ 2^(2i+1),  N = ∏ (2^(2i+1) + 1).
-- 2. `Z-bound`: N ≤ 3·D, that is ∏ (1 + 2^-(2i+1)) ≤ 3 (the report's Z(1/2) ≤ 3).
--    The report argues Π(1+u_i) ≤ 1/(1−Σu_i).  Here the induction invariant is
--    Π_{i=p}^{p+n−1} (1 + 2^-(2i+1)) ≤ 1 + 2·4^-p,  which is closed under
--    adding the factor for mode p−1 and gives 3 at p = 0.

open import Arithmetic.EnergyCounting using (count; count-bound; denom; numer)
open import Arithmetic.FermionAsymptoticUpper using (oddWeights; length-filter-map)
open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionEnergy using (energy; weightFrom; allStates)
open import Arithmetic.ListCardinality using (tuples)
open import Arithmetic.ResidueInjection using (sum)
open import Arithmetic.SubsetSums
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; s≤s; z≤n; >-nonZero)
open import Data.Nat.Properties using (_≤?_; ≤-trans; ≤-reflexive; *-monoʳ-≤; *-monoˡ-≤; *-identityʳ; m^n≢0; *-mono-<; *-cancelˡ-≤; *-cancelʳ-≤; ^-monoˡ-≤; ^-zeroˡ; ^-distribˡ-+-*; ^-*-assoc; m^n>0; m≤m+n; +-monoˡ-≤; *-mono-≤; ^-distribʳ-*; *-assoc)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; length; cartesianProductWith)
open import Data.List.Properties using (map-++; map-∘; map-cong)
open import Data.Vec.Base as V using (Vec; []; _∷_; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

private variable
  n : ℕ

------------------------------------------------------------------------
-- Z(1/2) ≤ 3

private
  pow2 : ∀ p → 2 ^ (2 * p + 1) ≡ 2 * 4 ^ p
  pow2 p = trans (^-distribˡ-+-* 2 (2 * p) 1)
             (trans (cong (_* 2 ^ 1) (sym (^-*-assoc 2 2 p)))
               (trans (*-comm′ (4 ^ p) 2) refl))
    where *-comm′ : ∀ a b → a * (b * 1) ≡ b * a
          *-comm′ = solve-∀

  step-suc : ∀ y N D → N * (4 * suc y) ≤ (4 * suc y + 2) * D
    → (2 * suc y + 1) * N * suc y ≤ (suc y + 2) * (2 * suc y * D)
  step-suc y N D ih =
    *-cancelˡ-≤ 4 (subst₂≤ lhs4 rhs4 final)
    where
    lhs4 : 4 * ((2 * suc y + 1) * N * suc y) ≡ (2 * suc y + 1) * (N * (4 * suc y))
    lhs4 = lhs4′ y N
      where lhs4′ : ∀ y N → 4 * ((2 * suc y + 1) * N * suc y) ≡ (2 * suc y + 1) * (N * (4 * suc y))
            lhs4′ = solve-∀
    rhs4 : 4 * ((suc y + 2) * (2 * suc y * D)) ≡ ((2 * suc y + 1) * (4 * suc y + 2) + (8 * y + 6)) * D
    rhs4 = rhs4′ y D
      where rhs4′ : ∀ y D → 4 * ((suc y + 2) * (2 * suc y * D)) ≡ ((2 * suc y + 1) * (4 * suc y + 2) + (8 * y + 6)) * D
            rhs4′ = solve-∀
    final : (2 * suc y + 1) * (N * (4 * suc y)) ≤ ((2 * suc y + 1) * (4 * suc y + 2) + (8 * y + 6)) * D
    final = ≤-trans (*-monoʳ-≤ (2 * suc y + 1) ih)
      (≤-trans (≤-reflexive (sym (*-assoc (2 * suc y + 1) (4 * suc y + 2) D)))
        (*-monoˡ-≤ D (m≤m+n ((2 * suc y + 1) * (4 * suc y + 2)) (8 * y + 6))))
    subst₂≤ : ∀ {a b c d} → a ≡ c → b ≡ d → c ≤ d → a ≤ b
    subst₂≤ refl refl h = h

  step : ∀ x N D → 0 < x → N * (4 * x) ≤ (4 * x + 2) * D
    → (2 * x + 1) * N * x ≤ (x + 2) * (2 * x * D)
  step (suc y) N D _ ih = step-suc y N D ih

  conv≤ : ∀ {a b c d : ℕ} → a ≡ c → b ≡ d → c ≤ d → a ≤ b
  conv≤ refl refl h = h

  -- Π (1 + 2^-(2i+1)) over modes p … p+n−1 is at most 1 + 2·4^-p.
  Z-step : ∀ p n → numer 1 2 (oddWeights p n) * 4 ^ p ≤ (4 ^ p + 2) * denom 1 2 (oddWeights p n)
  Z-step p zero    = ≤-trans (≤-reflexive (solve1 (4 ^ p))) (m≤m+n′ (4 ^ p))
    where
    solve1 : ∀ x → 1 * x ≡ x
    solve1 = solve-∀
    m≤m+n′ : ∀ x → x ≤ (x + 2) * 1
    m≤m+n′ x = ≤-trans (m≤m+n x 2) (≤-reflexive (sym (*1 (x + 2))))
      where *1 : ∀ y → y * 1 ≡ y
            *1 = solve-∀
  Z-step p (suc n) =
    conv≤ (cong (λ t → t * N' * x) (cong₂ _+_ (pow2 p) (^-zeroˡ (2 * p + 1))))
          (cong (λ t → (x + 2) * (t * D')) (pow2 p))
      (step x N' D' (m^n>0 4 p) (Z-step (suc p) n))
    where
    x  = 4 ^ p
    N' = numer 1 2 (oddWeights (suc p) n)
    D' = denom 1 2 (oddWeights (suc p) n)

Z-bound : ∀ n → numer 1 2 (oddWeights 0 n) ≤ 3 * denom 1 2 (oddWeights 0 n)
Z-bound n = ≤-trans (≤-reflexive (sym (*1 _))) (Z-step 0 n)
  where *1 : ∀ y → y * 1 ≡ y
        *1 = solve-∀

------------------------------------------------------------------------
-- Tuples of states as subsets of a replicated weight list

private
  map-cpw : ∀ {A B C A′ B′ C′ : Set} (g : A → B → C) (h : A′ → B′ → C′) (F : C → C′) (a : A → A′) (b : B → B′)
    → (∀ x y → F (g x y) ≡ h (a x) (b y)) → ∀ xs ys
    → map F (cartesianProductWith g xs ys) ≡ cartesianProductWith h (map a xs) (map b ys)
  map-cpw g h F a b eq []       ys = refl
  map-cpw g h F a b eq (x ∷ xs) ys =
    trans (map-++ F (map (g x) ys) (cartesianProductWith g xs ys))
      (cong₂ _++_
        (trans (sym (map-∘ ys))
          (trans (map-cong (λ y → eq x y) ys) (map-∘ ys)))
        (map-cpw g h F a b eq xs ys))

  energies : ∀ p n → map (weightFrom p) (allStates n) ≡ subW (oddWeights p n)
  energies p zero    = refl
  energies p (suc n) =
    trans (map-++ (weightFrom p) (map (false ∷_) (allStates n)) (map (true ∷_) (allStates n)))
      (cong₂ _++_
        (trans (sym (map-∘ (allStates n))) (energies (suc p) n))
        (trans (sym (map-∘ (allStates n)))
          (trans (map-cong (λ x → refl) (allStates n))
            (trans (map-∘ (allStates n))
              (cong (map ((2 * p + 1) +_)) (energies (suc p) n))))))

  tuple-sums : ∀ m n → map (λ v → sum (V.map energy v)) (tuples (replicate m (allStates n)))
                     ≡ sums m (map energy (allStates n))
  tuple-sums zero    n = refl
  tuple-sums (suc m) n =
    trans (map-cpw _∷_ _+_ (λ v → sum (V.map energy v)) energy (λ v → sum (V.map energy v))
             (λ x v → refl) (allStates n) (tuples (replicate m (allStates n))))
      (cong (sumset (map energy (allStates n))) (tuple-sums m n))

-- The number of m-tuples of states on n modes with total energy ≤ V.
tupleCount : ℕ → ℕ → ℕ → ℕ
tupleCount m n V =
  length (filter (λ v → sum (V.map energy v) ≤? V) (tuples (replicate m (allStates n))))

tuple-count : ∀ m n V → tupleCount m n V ≡ count (rep m (oddWeights 0 n)) V
tuple-count m n V =
  trans (sym (length-filter-map (λ s → s ≤? V) (λ v → sum (V.map energy v)) (tuples (replicate m (allStates n)))))
    (trans (cong (λ L → length (filter (λ s → s ≤? V) L))
             (trans (tuple-sums m n) (cong (sums m) (energies 0 n))))
      (trans (cong (λ L → length (filter (λ s → s ≤? V) L)) (sym (subW-rep m (oddWeights 0 n))))
        (sym (count-subW (rep m (oddWeights 0 n)) V))))

------------------------------------------------------------------------
-- Lemma 7

private
  denom-pos : ∀ ws → 0 < denom 1 2 ws
  denom-pos []       = s≤s z≤n
  denom-pos (w ∷ ws) = *-mono-< (m^n>0 2 w) (denom-pos ws)

tuple-bound : ∀ m n V → tupleCount m n V ≤ 2 ^ V * 3 ^ m
tuple-bound m n V = *-cancelʳ-≤ _ _ (d ^ m) {{m^n≢0 d m {{>-nonZero (denom-pos ws)}}}} chain
  where
  ws = oddWeights 0 n
  d = denom 1 2 ws
  N = numer 1 2 ws
  cb : count (rep m ws) V * 1 ^ V * denom 1 2 (rep m ws) ≤ 2 ^ V * numer 1 2 (rep m ws)
  cb = count-bound 1 2 (s≤s z≤n) (rep m ws) V
  eq0 : tupleCount m n V * d ^ m ≡ tupleCount m n V * 1 ^ V * d ^ m
  eq0 = trans (cong (_* d ^ m) (sym (*-identityʳ (tupleCount m n V))))
              (cong (λ t → tupleCount m n V * t * d ^ m) (sym (^-zeroˡ V)))
  chain : tupleCount m n V * d ^ m ≤ 2 ^ V * 3 ^ m * d ^ m
  chain =
    ≤-trans (≤-reflexive (trans eq0 (cong₂ (λ c dd → c * 1 ^ V * dd) (tuple-count m n V) (sym (denom-rep 1 2 m ws)))))
      (≤-trans cb
        (≤-trans (≤-reflexive (cong (2 ^ V *_) (numer-rep 1 2 m ws)))
          (≤-trans (*-monoʳ-≤ (2 ^ V) (^-monoˡ-≤ m (Z-bound n) ))
            (≤-reflexive (trans (cong (2 ^ V *_) (^-distribʳ-* m 3 d)) (sym (*-assoc (2 ^ V) (3 ^ m) (d ^ m))))))))
