import Foliation.Curves.GlobalStep.VeryGoodLocusOverLcLocus
import Foliation.Curves.GlobalStep.UnionOfPreGoodOpens

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def laurentMonomial {r' : ℕ} (G : Fin r' → K) (c0 : Fin r' → ℤ) : K := ∏ i, G i ^ c0 i

def HasKummerChartDataAt (D : Derivation k K K) (X : Model k K) (l fπ : K) {r' : ℕ} (G : Fin r' → K) (y : Subalgebra k K) : Prop :=
  (∀ i, G i ∈ y) ∧ pullback X (nonGoodLocusIdeal D X) y = spanIn y {fπ} ∧ ∃ R₀ ∈ X, Dominates y R₀ ∧ IsLocalGeneratorAt k D R₀ l

def IsKummerGoodAt (D : Derivation k K K) (l fπ : K) {r' : ℕ} (L : Type u) [Field L] [Algebra K L] [Algebra k L]
    (n : Fin r' → L) (a : Fin r' → ℕ) (c0 : Fin r' → ℤ) (y : Subalgebra k K) : Prop :=
  ∀ (Ot : Subalgebra k L),
    (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L) x = 0} →
    (∃ u : L, u ≠ 0 ∧ u ∈ Ot ∧ u⁻¹ ∈ Ot ∧ algebraMap K L fπ = u * ∏ i, n i ^ a i) ∧
    ∀ M : Ideal Ot, M.IsMaximal →
      IsRegularLocalRing (localizationAt Ot M) ∧
      (∀ c : Fin r' → L, (∀ i, c i ∈ localizationAt Ot M) →
        (∀ i, ¬ IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (n i) → c i = 0) →
        (∑ i, c i * n i) ∈ maximalIdealSqSet (localizationAt Ot M) →
        ∀ i, IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (n i) →
          IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (c i)) ∧
      ∀ δ : Derivation k L L, (∀ a' : K, δ (algebraMap K L a') = algebraMap K L (l * D a')) →
        let θ : L → L := fun x => (∏ i, n i ^ c0 i)⁻¹ * δ x
        (∀ s ∈ localizationAt Ot M, θ s ∈ localizationAt Ot M) ∧
        (∀ i, ∃ c ∈ localizationAt Ot M, θ (n i) = n i * c) ∧
        IsLogCanonicalAt k (localizationAt Ot M) θ

end

def KummerGoodSpreadsToOpen : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (l fπ : K) (r' m : ℕ) (G : Fin r' → K), 0 < r' → 0 < m → fπ ≠ 0 →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (n : Fin r' → L) (ζ : L),
      (∀ i, n i ^ m = algebraMap K L (G i)) → IsPrimitiveRoot ζ m →
      IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤ →
    ∀ (a : Fin r' → ℕ) (c0 : Fin r' → ℤ), (∀ i, 0 < a i) →
    ∀ y ∈ W, HasKummerChartDataAt D (spaceOfAffineCharts AX) l fπ G y → IsKummerGoodAt D l fπ L n a c0 y →
      ∃ V : Model k K, IsOpenSubspace V W ∧ y ∈ V ∧
        ∀ y' ∈ V, HasKummerChartDataAt D (spaceOfAffineCharts AX) l fπ G y' ∧ IsKummerGoodAt D l fπ L n a c0 y'

def VeryGoodOfKummerGood : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (l fπ : K) (r' m : ℕ) (G : Fin r' → K), 0 < r' → 0 < m → fπ ≠ 0 →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (n : Fin r' → L) (ζ : L),
      (∀ i, n i ^ m = algebraMap K L (G i)) → IsPrimitiveRoot ζ m →
      IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤ →
    ∀ (a : Fin r' → ℕ) (c0 : Fin r' → ℤ), (∀ i, 0 < a i) →
    ∀ y ∈ W, y ∈ preimageNonGoodLocus D (spaceOfAffineCharts AX) W → HasKummerChartDataAt D (spaceOfAffineCharts AX) l fπ G y → IsKummerGoodAt D l fπ L n a c0 y →
      IsVeryGood D (spaceOfAffineCharts AX) W y

def KummerMonomialIsDeltaEquation : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (l fπ : K) (r' m : ℕ) (G : Fin r' → K), 0 < r' → 0 < m → fπ ≠ 0 →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (n : Fin r' → L) (ζ : L),
      (∀ i, n i ^ m = algebraMap K L (G i)) → IsPrimitiveRoot ζ m →
      IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤ →
    ∀ (a : Fin r' → ℕ) (c0 : Fin r' → ℤ), (∀ i, 0 < a i) →
    ∀ V : Model k K, IsOpenSubspace V W →
      (∀ y' ∈ V, HasKummerChartDataAt D (spaceOfAffineCharts AX) l fπ G y' ∧ IsKummerGoodAt D l fπ L n a c0 y') →
      ∀ R ∈ V, IsDeltaLocalEquation D (spaceOfAffineCharts AX) W m R (laurentMonomial G c0)

def KummerDerivationOrderBoundOnOpen : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (l fπ : K) (r' m : ℕ) (G : Fin r' → K), 0 < r' → 0 < m → fπ ≠ 0 →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (n : Fin r' → L) (ζ : L),
      (∀ i, n i ^ m = algebraMap K L (G i)) → IsPrimitiveRoot ζ m →
      IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤ →
    ∀ (a : Fin r' → ℕ) (c0 : Fin r' → ℤ), (∀ i, 0 < a i) →
    ∀ V : Model k K, IsOpenSubspace V W →
      (∀ y' ∈ V, HasKummerChartDataAt D (spaceOfAffineCharts AX) l fπ G y' ∧ IsKummerGoodAt D l fπ L n a c0 y') →
      ∀ μ : AddValuation K (WithTop ℤ), IsDivisorial k μ →
        ∀ R ∈ V, ValuationDominates μ (R : Set K) → R ∈ preimageNonGoodLocus D (spaceOfAffineCharts AX) W →
          ∀ OX ∈ spaceOfAffineCharts AX, ValuationDominates μ (OX : Set K) →
            ∀ l' : K, IsLocalGeneratorAt k D OX l' →
              ∀ g : K, IsDeltaLocalEquation D (spaceOfAffineCharts AX) W m R g → OrderOfDerivationLE μ (fun a => l' * D a) m (μ g)

theorem isKummerGoodAt_of_forall_maximal {k K : Type u} [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (l fπ : K)
    {r' : ℕ} (L : Type u) [Field L] [Algebra K L] [Algebra k L] (n : Fin r' → L) (a : Fin r' → ℕ)
    (c0 : Fin r' → ℤ) (y : Subalgebra k K)
    (h : ∀ (Ot : Subalgebra k L),
      (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L) x = 0} →
      (∃ u : L, u ≠ 0 ∧ u ∈ Ot ∧ u⁻¹ ∈ Ot ∧ algebraMap K L fπ = u * ∏ i, n i ^ a i) ∧
      ∀ M : Ideal Ot, M.IsMaximal →
        IsRegularLocalRing (localizationAt Ot M) ∧
        (∀ i, n i ∈ localizationAt Ot M ∧ IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (n i)) ∧
        (∀ c : Fin r' → L, (∀ i, c i ∈ localizationAt Ot M) → (∑ i, c i * n i) ∈ maximalIdealSqSet (localizationAt Ot M) →
          ∀ i, IsNonunitIn ((localizationAt Ot M : Subalgebra k L) : Set L) (c i)) ∧
        ∀ δ : Derivation k L L, (∀ a' : K, δ (algebraMap K L a') = algebraMap K L (l * D a')) →
          let θ : L → L := fun x => (∏ i, n i ^ c0 i)⁻¹ * δ x
          (∀ s ∈ localizationAt Ot M, θ s ∈ localizationAt Ot M) ∧
          (∀ i, ∃ c ∈ localizationAt Ot M, θ (n i) = n i * c) ∧
          IsLogCanonicalAt k (localizationAt Ot M) θ) :
    IsKummerGoodAt D l fπ L n a c0 y := by
  intro Ot hOt
  obtain ⟨h3, hM⟩ := h Ot hOt
  refine ⟨h3, fun M hM' => ?_⟩
  obtain ⟨h1, -, h2, h4⟩ := hM M hM'
  exact ⟨h1, fun c hc _ hs i _ => h2 c hc hs i, h4⟩

theorem exists_open_preGood_veryGood_nhd_of_mem_preimageNonGoodLocus (hO : KummerGoodSpreadsToOpen.{u}) (hDe : VeryGoodOfKummerGood.{u}) (hDel : KummerMonomialIsDeltaEquation.{u}) (hL : KummerDerivationOrderBoundOnOpen.{u})
    {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (hD : D ≠ 0)
    {sX : ℕ} (AX : Fin sX → Subalgebra k K) (hXc : IsCompleteModel k AX) (hXs : IsSmoothModel k AX)
    (W : Model k K) (hW : IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W) (y : Subalgebra k K) (hyW : y ∈ W)
    (R₀ : Subalgebra k K) (hR₀ : R₀ ∈ spaceOfAffineCharts AX) (hd : Dominates y R₀) (l : K) (hl : IsLocalGeneratorAt k D R₀ l)
    (fπ : K) (hfπ : fπ ≠ 0) (hpull : pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) y = spanIn y {fπ})
    (r' m : ℕ) (G : Fin r' → K) (hr : 0 < r') (hm : 0 < m) (hG : ∀ i, G i ∈ y)
    (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (n : Fin r' → L) (ζ : L)
    (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (hζ : IsPrimitiveRoot ζ m)
    (hadj : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤)
    (a : Fin r' → ℕ) (c0 : Fin r' → ℤ) (ha : ∀ i, 0 < a i) (hK : IsKummerGoodAt D l fπ L n a c0 y) :
    ∃ V : Model k K, IsPreGood D (spaceOfAffineCharts AX) W V ∧ y ∈ V ∧ V ⊆ {y | IsVeryGood D (spaceOfAffineCharts AX) W y} := by
  have hKP : HasKummerChartDataAt D (spaceOfAffineCharts AX) l fπ G y := ⟨hG, hpull, R₀, hR₀, hd, hl⟩
  obtain ⟨V, hV, hyV, hVK⟩ := hO k K D hD sX AX hXc hXs W hW l fπ r' m G hr hm hfπ L n ζ hn hζ hadj a c0 ha y hyW
    hKP hK
  refine ⟨V, ⟨hV, m, hm, fun R hR => ⟨laurentMonomial G c0, ?_⟩, ?_⟩, hyV, ?_⟩
  · exact hDel k K D hD sX AX hXc hXs W hW l fπ r' m G hr hm hfπ L n ζ hn hζ hadj a c0 ha V hV hVK R hR
  · exact hL k K D hD sX AX hXc hXs W hW l fπ r' m G hr hm hfπ L n ζ hn hζ hadj a c0 ha V hV hVK
  · intro y' hy'
    have hy'W : y' ∈ W := hV.1 hy'
    obtain ⟨hKP', hK'⟩ := hVK y' hy'
    obtain ⟨R₀', hR₀', hd', -⟩ := hKP'.2.2
    by_cases hlc : InLogCanonicalLocus k D R₀'
    · exact ⟨hy'W, R₀', hR₀', hd', Or.inl hlc⟩
    · exact hDe k K D hD sX AX hXc hXs W hW l fπ r' m G hr hm hfπ L n ζ hn hζ hadj a c0 ha y' hy'W
        ⟨hy'W, R₀', hR₀', hd', hlc⟩ hKP' hK'

theorem veryGoodLocusIsOpenAndPreGood_of_kummer_steps (hO : KummerGoodSpreadsToOpen.{u}) (hDe : VeryGoodOfKummerGood.{u}) (hDel : KummerMonomialIsDeltaEquation.{u}) (hL : KummerDerivationOrderBoundOnOpen.{u}) :
    VeryGoodLocusIsOpenAndPreGood.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hXs W hW
  have hXv := isVariety_spaceOfAffineCharts hXc hXs
  have hloc : ∀ y : {y // IsVeryGood D (spaceOfAffineCharts AX) W y}, ∃ V : Model k K,
      IsPreGood D (spaceOfAffineCharts AX) W V ∧ y.1 ∈ V ∧ V ⊆ {y | IsVeryGood D (spaceOfAffineCharts AX) W y} := by
    rintro ⟨y, hyW, R₀, hR₀, hd, hdata⟩
    by_cases hlc : InLogCanonicalLocus k D R₀
    · obtain ⟨hpg, hsub, hin⟩ := modelPointsOverLcLocus_preGood_veryGood D hD AX hXc hXs W hW
      exact ⟨_, hpg, hin y hyW R₀ hR₀ hd hlc, hsub⟩
    · rcases hdata with h | ⟨l, hl, fπ, hfπ, hpull, r', m, G, hr, hm, hG, L, _, _, _, _, n, ζ, hn, hζ, hadj, a, c0,
        ha, hv⟩
      · exact absurd h hlc
      · exact exists_open_preGood_veryGood_nhd_of_mem_preimageNonGoodLocus hO hDe hDel hL D hD AX hXc hXs W hW y hyW R₀ hR₀ hd l hl fπ hfπ hpull r' m G hr hm hG L n ζ
          hn hζ hadj a c0 ha (isKummerGoodAt_of_forall_maximal D l fπ L n a c0 y hv)
  choose V hV hyV hVsub using hloc
  have hU := preGoodUnion k K D (spaceOfAffineCharts AX) W hXv hW _ V hV
  have heq : (⋃ i, V i) = {y | IsVeryGood D (spaceOfAffineCharts AX) W y} := by
    apply Set.Subset.antisymm (Set.iUnion_subset hVsub)
    intro y hy
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  rw [heq] at hU
  exact hU

end Foliation.Curves.GlobalStep
