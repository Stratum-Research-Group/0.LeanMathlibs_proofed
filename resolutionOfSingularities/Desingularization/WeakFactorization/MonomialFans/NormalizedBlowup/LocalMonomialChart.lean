import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.PositiveWeights
import Desingularization.WeakFactorization.ToroidalFans.SimplicialComplexes
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ComponentsChartFacets
import Desingularization.SemistableReduction.LogChartAlgebra.FacetFunctionals
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.StarIdealSimplicial
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
theorem localization_property : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure k := by
  exact ToricProperties.localToricStructure k
    (LogChartProperties.existsLogChartNearPoint k)
    (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
    (LogChartProperties.monomialDivisorUnitTimesMonomial k)
    (LogChartProperties.noFreeParametersOnStratum k)
    (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k)
    (LogChartProperties.unitMonomialExponentMemUnitFaceGroup k)
    (LogChartProperties.sncIffMonoidFree k)
    (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logBlowupPointReparametrization k)
theorem chart_components : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ComponentsEqualChartFacets k := by
  exact componentsEqualChartFacets k (subalgebraSpectrumProperties k)
    (ChartProperties.normalVarietyProperties k)
    (localization_property k).toLocalMonomialOrders
    (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k)
    (ChartProperties.krullProperty k)
    (LogChartProperties.logChartFaceGeneralization k)
    (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
    (LogChartProperties.monomialDivisorUnitTimesMonomial k)
    (LogChartProperties.unitMonomialExponentMemUnitFaceGroup k)
end

theorem eq_coordinate_of_isFacet {r : ℕ} {φ : (Fin r → ℤ) →+ ℤ} (h : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsFacetFunctional {a : Fin r → ℤ | ∀ i, 0 ≤ a i} φ) :
    ∃ l, ∀ a, φ a = a l := by
  classical
  obtain ⟨hnn, ⟨a₀, ha₀, h1⟩, hker⟩ := h
  have hsingle : ∀ i : Fin r, (Pi.single i (1 : ℤ) : Fin r → ℤ) ∈ {a : Fin r → ℤ | ∀ i, 0 ≤ a i} := by
    intro i j
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have hsum : ∀ a : Fin r → ℤ, φ a = ∑ i, a i * φ (Pi.single i 1) := by
    intro a
    conv_lhs => rw [← Finset.univ_sum_single a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsm : (Pi.single i (a i) : Fin r → ℤ) = a i • (Pi.single i (1 : ℤ) : Fin r → ℤ) := by
      funext j
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hsm, map_zsmul, smul_eq_mul]
  have hc : ∀ i, 0 ≤ φ (Pi.single i 1) := fun i => hnn _ (hsingle i)
  have hzero_of : ∀ a ∈ {a : Fin r → ℤ | ∀ i, 0 ≤ a i}, φ a = 0 → ∀ i, φ (Pi.single i 1) ≠ 0 → a i = 0 := by
    intro a ha hφa i hi
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (ha j) (hc j))).mp
      ((hsum a).symm.trans hφa) i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hall with h0 | h0
    · exact h0
    · exact absurd h0 hi
  obtain ⟨l, hl⟩ : ∃ l, φ (Pi.single l 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : φ a₀ = 0 := by rw [hsum a₀]; simp [hcon]
    omega
  have hother : ∀ l', l' ≠ l → φ (Pi.single l' 1) = 0 := by
    intro l' hl' 
    by_contra hne
    set b : Fin r → ℤ := φ (Pi.single l' 1) • (Pi.single l (1 : ℤ) : Fin r → ℤ) - φ (Pi.single l 1) • Pi.single l' 1 with hb
    have hb0 : φ b = 0 := by
      rw [hb, map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm]
      exact sub_self _
    obtain ⟨a₁, ha₁, a₂, ha₂, h₁, h₂, hbe⟩ := hker b hb0
    have e1 := hzero_of a₁ ha₁ h₁ l hl
    have e2 := hzero_of a₂ ha₂ h₂ l hl
    have hbl := congrFun hbe l
    simp only [hb, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm hl'), e1, e2] at hbl
    exact hne (by linarith)
  have hform : ∀ a : Fin r → ℤ, φ a = a l * φ (Pi.single l 1) := by
    intro a
    rw [hsum a]
    exact Finset.sum_eq_single l (fun i _ hi => by rw [hother i hi, mul_zero]) (by simp)
  have hcl : φ (Pi.single l 1) = 1 := by
    have h' : a₀ l * φ (Pi.single l 1) = 1 := (hform a₀).symm.trans h1
    exact Int.eq_one_of_mul_eq_one_left (hc l) h'
  exact ⟨l, fun a => by rw [hform a, hcl, mul_one]⟩

theorem isFacet_coordinate_projection {r : ℕ} (l : Fin r) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsFacetFunctional {a : Fin r → ℤ | ∀ i, 0 ≤ a i} (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) l) := by
  refine ⟨fun a ha => ha l, ⟨Pi.single l 1, fun i => ?_, by simp⟩, fun b hb => ?_⟩
  · simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · have hbl : b l = 0 := by simpa using hb
    refine ⟨fun i => max (b i) 0, fun i => le_max_right _ _, fun i => max (-b i) 0, fun i => le_max_right _ _, ?_, ?_, ?_⟩
    · simp [hbl]
    · simp [hbl]
    · funext i
      simp only [Pi.sub_apply]
      rcases le_total 0 (b i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

noncomputable def componentIndices {m : ℕ} (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) : Finset (Fin m) := by
  classical exact Finset.univ.filter (fun i => R ≤ ξ i)

theorem mem_componentIndices {m : ℕ} {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K} {i : Fin m} :
    i ∈ componentIndices ξ R ↔ R ≤ ξ i := by
  simp [componentIndices]

noncomputable def exponentVector (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {m : ℕ} (ξ : Fin m → Subalgebra k K) (S : Finset (Fin m)) (a : K) :
    Fin m → ℤ := by
  classical exact fun i => if i ∈ S then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a else 0

theorem exponentVector_of_mem {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {S : Finset (Fin m)} {a : K} {i : Fin m}
    (hi : i ∈ S) : exponentVector D ξ S a i = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a := by
  simp [exponentVector, hi]

theorem exponentVector_supportedIn {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {S : Finset (Fin m)} {a : K} :
    SupportedIn S (exponentVector D ξ S a) := by
  intro i hi
  simp [exponentVector, hi]

theorem order_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ζ : Subalgebra k K} (h : π ζ = π' ζ) (x : K) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ζ x = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π' ζ x := by
  have hm : _root_.Desingularization.LogRegularModels.monomials π ζ = _root_.Desingularization.LogRegularModels.monomials π' ζ := by
    simp only [_root_.Desingularization.LogRegularModels.monomials, h]
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
  rw [hm]

theorem isComponent_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ζ : Subalgebra k K} (h : π ζ = π' ζ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ζ ↔ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π' ζ := by
  have hm : _root_.Desingularization.LogRegularModels.monomials π ζ = _root_.Desingularization.LogRegularModels.monomials π' ζ := by
    simp only [_root_.Desingularization.LogRegularModels.monomials, h]
  have hs : IsStratumPoint π ζ ↔ IsStratumPoint π' ζ := by
    simp only [IsStratumPoint, _root_.Desingularization.LogRegularModels.IsLogRegular, hm, h]
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent, hs, hm]

variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem pullback_eq_of_snc (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) : _root_.Desingularization.LogRegularModels.pullback X D R = D R := by
  exact IdealSheaves.pull_eq_self_of_mem (subalgebraSpectrumProperties k)
    (ChartProperties.gradingProperties k) (ChartProperties.normalVarietyProperties k) hX.1 hX.2 hR

theorem goodSet_self_of_snc (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X D X := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver
  refine ⟨hX.1, hX.2, hX.1, fun R hR => ⟨R, hR, Localizations.dominates_refl R⟩, fun R hR => ?_⟩
  obtain ⟨C, -⟩ := hX.4 R hR
  unfold _root_.Desingularization.LogRegularModels.IsLogRegular
  rw [pullback_eq_of_snc hX hR]
  exact ⟨C⟩

structure LocalMonomialChart (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {m : ℕ} (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) where
  chart : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X D R)
  mem_chartMonoid_iff : ∀ a, a ∈ chart.Q ↔ ∀ i, 0 ≤ a i
  index : Fin chart.r → Fin m
  inj : Function.Injective index
  index_mem_componentIndices : ∀ l, index l ∈ componentIndices ξ R
  index_surjective : ∀ i ∈ componentIndices ξ R, ∃ l, index l = i
  order_laurentMonomial_index : ∀ l (a : Fin chart.r → ℤ), Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ (index l)) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial chart.e a) = a l

theorem nonempty_localMonomialChart (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) : Nonempty (LocalMonomialChart X D ξ R) := by
  classical
  have hpb : ∀ {R' : Subalgebra k K}, R' ∈ X → _root_.Desingularization.LogRegularModels.pullback X D R' = D R' :=
    fun hR' => pullback_eq_of_snc hX hR'
  obtain ⟨C, hC⟩ : ∃ C : _root_.Desingularization.LogRegularModels.LogCoordinates R
      (_root_.Desingularization.LogRegularModels.pullback X D R), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i := by
    rw [hpb hR]
    exact hX.4 R hR
  have hQ : (C.Q : Set (Fin C.r → ℤ)) = {a | ∀ i, 0 ≤ a i} := Set.ext hC
  obtain ⟨A, hA, hRA, hAX⟩ := (ChartProperties.normalVarietyProperties k).pt hX.1 hR
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hX.2 A hA hAX
  have hgen : ∃ S : Set K, S.Finite ∧ IsGeneratedOn A (_root_.Desingularization.LogRegularModels.pullback X D) S := by
    refine ⟨S, hSfin, ?_⟩
    unfold IsGeneratedOn
    exact ⟨hSA, fun R' hR' => by rw [hpb (hAX hR')]; exact hSgen R' hR'⟩
  obtain ⟨s, hsA, hsR, a₀, hE⟩ := LogChartProperties.existsLogChartNearPoint k K
    (_root_.Desingularization.LogRegularModels.pullback X D) A R hA hRA hgen C
  have hs0 : s ≠ 0 := hsR.2.1
  have hsX : _root_.Desingularization.LogRegularModels.spec (away A s) ⊆ X := fun R' hR' =>
    hAX ((IdealSheaves.mem_spec_away_iff (subalgebraSpectrumProperties k) hA hsA hs0).mp hR').1
  have hRs : R ∈ _root_.Desingularization.LogRegularModels.spec (away A s) :=
    (IdealSheaves.mem_spec_away_iff (subalgebraSpectrumProperties k) hA hsA hs0).mpr ⟨hRA, hsR⟩
  obtain ⟨hc1, hc2, hc3, -⟩ := chart_components k K X D X (away A s) C.r C.c C.d C.e C.Q C.y C.W a₀
    (goodSet_self_of_snc hX) hE hsX R hRs
  have hunit : ∀ a ∈ C.Q, _root_.Desingularization.LogRegularModels.IsUnitIn R
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) → a = 0 := by
    intro a ha hu
    by_contra hne
    have hmem : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈
        _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      exact Submodule.subset_span (Set.mem_union_left _ ⟨a, ha, hne, rfl⟩)
    exact hmem.2 hu
  have key : ∀ l : Fin C.r, ∃ i, R ≤ ξ i ∧ ∀ a,
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i)
        (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) = a l := by
    intro l
    have hf : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsFacetFunctional
        (C.Q : Set (Fin C.r → ℤ)) (Pi.evalAddMonoidHom (fun _ : Fin C.r => ℤ) l) := by
      rw [hQ]
      exact isFacet_coordinate_projection l
    obtain ⟨ζ, hζ, hζord⟩ := hc2 _ hf (fun a ha hu => by simp [hunit a ha hu])
    obtain ⟨hζX, hRζ, hζc⟩ := hζ
    obtain ⟨i, rfl⟩ := hX.5.2.2 _ hζX ((isComponent_congr (hpb hζX)).mp hζc)
    exact ⟨i, hRζ, fun a => by rw [← order_congr (hpb hζX)]; simpa using hζord a⟩
  choose idx hidxR hidxord using key
  have hcompOf : ∀ i, R ≤ ξ i → ξ i ∈ components X (_root_.Desingularization.LogRegularModels.pullback X D) R :=
    fun i hi => ⟨(hX.5.2.1 i).1, hi, (isComponent_congr (hpb (hX.5.2.1 i).1)).mpr (hX.5.2.1 i).2⟩
  refine ⟨⟨C, hC, idx, ?_, fun l => mem_componentIndices.mpr (hidxR l), ?_, hidxord⟩⟩
  · intro l l' h
    have e := hidxord l (Pi.single l 1)
    rw [h, hidxord l' (Pi.single l 1)] at e
    by_contra hne
    simp [Pi.single_apply, Ne.symm hne] at e
  · intro i hi
    have hRi : R ≤ ξ i := mem_componentIndices.mp hi
    obtain ⟨φ, hφ, -, hφord⟩ := hc1 _ (hcompOf i hRi)
    rw [hQ] at hφ
    obtain ⟨l, hl⟩ := eq_coordinate_of_isFacet hφ
    refine ⟨l, hX.5.1 ?_⟩
    apply hc3 _ (hcompOf _ (hidxR l)) _ (hcompOf i hRi)
    intro a
    rw [order_congr (hpb (hX.5.2.1 (idx l)).1), hidxord, hφord, hl]

end

end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
