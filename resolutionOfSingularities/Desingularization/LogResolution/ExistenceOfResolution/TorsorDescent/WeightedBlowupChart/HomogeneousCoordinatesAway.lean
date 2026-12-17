import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.NonzeroWeight
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimensionCondition
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.UpwardClosedConjunction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BasicOpenNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ChartMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.DecompositionOfOne
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.GradedMaximalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinatesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousSpanLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LocalizationKrullDimension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.OpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.UnitsWithWeights
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightSubmodules
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinatesAway
section
open DirectSum
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K''] {T : K''} {E : Subalgebra k K''} [GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedMaximalLogCoordinates.exists_isGradedMaximal_logCoordinates (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimLocalizationLeTrdegAddOne k) {p : ℕ} {r : ℕ} {c f : K'} (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsMixedCharBase k p)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f) {P : Ideal E} (hP : P.IsPrime)
    (hfR : algebraMap K' K'' f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E P)) :
    ∃ mm : Ideal E, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.IsGradedMaximal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) mm ∧
      (∀ y : E, SetLike.IsHomogeneousElem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) y → y ∈ P → y ∈ mm) ∧
      ∃ w : ℕ, 0 < w ∧ (w : ℤ) ∣ r ∧ ∃ ν : E, ν ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E w ∧ ν ∉ mm ∧
        (∀ (l : ℤ) (h : E), h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E l → h ∉ mm → (w : ℤ) ∣ l) ∧
      ∃ n : ℕ, Algebra.trdeg k K'' = n ∧
      ∃ C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E mm) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E mm) {algebraMap K' K'' f}),
        (∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) ∧ C.r + C.c ≤ n := by
  classical
  haveI : IsNoetherianRing E := (hB.chart hT.chart).1
  have hI0h : (P.homogeneousCore (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E)).toIdeal.IsHomogeneous (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) :=
    (P.homogeneousCore (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E)).isHomogeneous
  have hI0t : (P.homogeneousCore (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E)).toIdeal ≠ ⊤ := fun h =>
    hP.ne_top (top_le_iff.1 (h ▸ Ideal.toIdeal_homogeneousCore_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) P))
  obtain ⟨mm, hI0, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.exists_isGradedMaximal_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) _ hI0h hI0t
  have hp := hm.isPrime
  have hPm : ∀ y : E, SetLike.IsHomogeneousElem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) y → y ∈ P → y ∈ mm :=
    fun y hy hyP => hI0 (Ideal.mem_homogeneousCore_of_homogeneous_of_mem hy hyP)
  let u : E := ⟨algebraMap K' K'' c * T ^ r, hT.unit.1⟩
  have hu : u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E (r : ℤ) := ⟨c, by simp [u]⟩
  have hum : u ∉ mm := by
    intro h; apply hm.ne_top; rw [Ideal.eq_top_iff_one]
    have : (1 : E) = u * ⟨(u : K'')⁻¹, hT.unit.2.2⟩ :=
      Subtype.ext (by
        show (1 : K'') = (u : K'') * (u : K'')⁻¹
        rw [mul_inv_cancel₀ hT.unit.2.1])
    rw [this]; exact mm.mul_mem_right _ h
  obtain ⟨w, hw0, hwr, ⟨ν, hν, hνm⟩, hdiv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.exists_weight_dvd_of_isGradedMaximal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) hm hT.pos hu hum
  obtain ⟨ν', -, -, -, hνν1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.exists_mul_sub_one_mem_of_not_mem hm hν hνm
  have hnt := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.one_not_mem_sup_span_sub_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) hm.hom hm.ne_top (by exact_mod_cast hw0) hν hνν1
  obtain ⟨M, hMmax, hMle⟩ := Ideal.exists_le_maximal (mm ⊔ Ideal.span {ν - 1})
    (fun h => hnt (by rw [h]; trivial))
  have hlt : mm < M := by
    refine lt_of_le_of_ne (le_sup_left.trans hMle) fun h => ?_
    have h1 : ν - 1 ∈ M := hMle (Ideal.mem_sup_right (Ideal.subset_span rfl))
    rw [← h] at h1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.sub_one_not_mem_of_mem_weight_ne_zero hm (by exact_mod_cast hw0.ne') hν hνm h1
  have hF0 : algebraMap K' K'' f ≠ 0 := (map_ne_zero _).2 hT.f_ne
  have hpP : (p : E) ∈ P := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP]
    intro hU
    obtain ⟨ρ, hρ, hρe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.mem_spanIn_singleton_iff.1 (hT.p_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E P) ⟨P, hP, rfl⟩)
    have hpe : (((p : E) : K'')) = (p : K'') := by simp
    rw [hpe] at hU
    apply hfR.2
    refine ⟨hfR.1, hF0, ?_⟩
    have : (algebraMap K' K'' f)⁻¹ = ρ * (p : K'')⁻¹ := by
      rw [hρe, mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul (hρe ▸ hU.2.1)), one_mul]
    rw [this]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E P).mul_mem hρ hU.2.2
  have hpH : SetLike.IsHomogeneousElem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) (p : E) := ⟨0, ⟨(p : K'), by simp⟩⟩
  have hpM : (p : E) ∈ M := hMle (Ideal.mem_sup_left (hPm _ hpH hpP))
  obtain ⟨n, hn, hdimM⟩ := hD K'' p E M hK hT.chart hMmax hpM
  have hdim := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ringKrullDim_localizationAt_add_one_le hp hMmax.isPrime hlt
  obtain ⟨C, hC⟩ := hT.snc (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E mm) ⟨mm, hp, rfl⟩
  refine ⟨mm, hm, hPm, w, hw0, hwr, ν, hν, hνm, hdiv, n, hn, C, hC, ?_⟩
  have hCd := C.dim
  rw [hCd] at hdim
  have hdim2 := hdim.trans hdimM
  have : ((C.r + C.c + 1 : ℕ) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hdim2
  have := WithBot.coe_le_coe.1 this
  have := ENat.coe_le_coe.1 this
  omega

end

end

section
open DirectSum
universe u
variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.existsHomogeneousCoordinatesAway_of_krullDimLocalizationLeTrdegAddOne (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hM0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialIdealIntersectColonPrime k) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimLocalizationLeTrdegAddOne k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.ExistsHomogeneousCoordinatesAway k := by
  intro K' K'' _ _ _ _ _ _ _ _ p T E r c f hK hT R hR hfR
  classical
  obtain ⟨P, hP, rfl⟩ := hR
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.gradedRing E hT.tr hT.inv
  have hT0 : T ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hT.tr
  haveI : IsNoetherianRing E := (hB.chart hT.chart).1
  obtain ⟨mm, hm, hPm, w, hw0, hwr, ν, hν, hνm, hdiv, n, hn, C, hC, hCn⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedMaximalLogCoordinates.exists_isGradedMaximal_logCoordinates hB hD hK hT hP hfR
  have hp := hm.isPrime
  have hFE : algebraMap K' K'' f ∈ E := hT.f_mem
  have hF0 : algebraMap K' K'' f ≠ 0 := (map_ne_zero _).2 hT.f_ne
  have hFh : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 0 (algebraMap K' K'' f) := ⟨f, by simp⟩
  have hFm : (⟨algebraMap K' K'' f, hFE⟩ : E) ∈ mm := hPm _ ⟨0, hFh⟩ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP _).2 hfR.2)
  obtain ⟨hr, X, Y, hX, hY, hspan, hXu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.exists_homogeneous_generators_isUnitIn_div_chartUnits hB hM0 hT.chart hm hFE hFh hF0 hFm C hC hCn
  have hle : E ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E mm := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt E mm
  have hXw : ∀ i, ∃ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l (X i) := fun i => by
    obtain ⟨y, hy, ⟨l, hl⟩, -⟩ := (hX i).1; exact ⟨l, hy ▸ hl⟩
  have hYw : ∀ j, ∃ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l (Y j) := fun j => by
    obtain ⟨y, hy, ⟨l, hl⟩, -⟩ := (hY j).1; exact ⟨l, hy ▸ hl⟩
  choose dx hdx using hXw
  choose dy hdy using hYw
  have hXE : ∀ i, X i ∈ E := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.homogeneousElemsOf_subset mm (hX i).1
  have hYE : ∀ j, Y j ∈ E := fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.homogeneousElemsOf_subset mm (hY j).1
  obtain ⟨a, ha, u0, hu0, hFe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.exists_eq_isUnitIn_mul_monomial_one_le C hC (hle hFE) hF0
  obtain ⟨N, hN⟩ := hT.T_div (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E mm) ⟨mm, hp, rfl⟩
  obtain ⟨b, hb, u1, hu1, hTe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.exists_eq_isUnitIn_mul_monomial_of_pow_mem_spanIn C hC (hle hFE) (hle hT.T_mem) hT0 hN
  have e1 : algebraMap K' K'' f / ∏ i, X i ^ a i = u0 * (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.monomial C a / ∏ i, X i ^ a i) := by
    rw [← mul_div_assoc]; exact congrArg (fun z => z / ∏ i, X i ^ a i) hFe
  have e2 : T / ∏ i, X i ^ b i = u1 * (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.monomial C b / ∏ i, X i ^ b i) := by
    rw [← mul_div_assoc]; exact congrArg (fun z => z / ∏ i, X i ^ b i) hTe
  have hgfU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E mm) (algebraMap K' K'' f / ∏ i, X i ^ a i) := by
    rw [e1]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUnitIn_mul hu0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUnitIn_monomial_div_prod_zpow C X hXu a)
  have hgTU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E mm) (T / ∏ i, X i ^ b i) := by
    rw [e2]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUnitIn_mul hu1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUnitIn_monomial_div_prod_zpow C X hXu b)
  have hgfw := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_div hT0 hFh (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_prod hT0 Finset.univ _ _ (fun i _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_zpow hT0 (hdx i) (a i)))
  have hTw : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 1 T := ⟨1, by simp⟩
  have hgTw := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_div hT0 hTw (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_prod hT0 Finset.univ _ _ (fun i _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_zpow hT0 (hdx i) (b i)))
  have hνU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E mm) (ν : K'') := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hνm
  set G : Set K'' := Set.range X ∪ Set.range Y with hGdef
  have hG : G ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.homogeneousElemsOf (K' := K') (T := T) mm := by
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact (hX i).1
    · exact (hY j).1
  have hGE : G ⊆ E := hG.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.homogeneousElemsOf_subset mm)
  have hGh : ∀ x ∈ G, ∃ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l x := by
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, hdx i⟩
    · exact ⟨_, hdy j⟩
  obtain ⟨Tf, hTfH, hTffin, hTfspan⟩ :=
    hB.fin_span (inferInstance : IsNoetherianRing E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.homogeneousElemsOf_subset (K' := K') (T := T) mm)
  have hshrT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.HasBasicOpenNeighborhood (K' := K') (T := T) mm (fun A => ∀ t ∈ hTffin.toFinset, t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A G) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasBasicOpenNeighborhood_finset_forall hm _ (fun t A => t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A G) (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUpwardClosed_mem_spanIn G t)
    intro t htf
    rw [Set.Finite.mem_toFinset] at htf
    obtain ⟨y, rfl, ⟨l, hl⟩, hym⟩ := hTfH htf
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasBasicOpenNeighborhood_mem_spanIn hm hGE hGh hl ?_
    rw [← hspan]; exact ⟨hle y.2, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hp y).1 hym⟩
  obtain ⟨s, hs0, hsm, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasBasicOpenNeighborhood_and hm
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.isUpwardClosed_and k (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.isUpwardClosed_and k (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUpwardClosed_isUnitIn _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUpwardClosed_isUnitIn _)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUpwardClosed_isUnitIn _))
    (show _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.IsUpwardClosed (fun A => ∀ t ∈ hTffin.toFinset, t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A G) from
      fun A B h hA t ht => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUpwardClosed_mem_spanIn G t A B h (hA t ht))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasBasicOpenNeighborhood_and hm (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.isUpwardClosed_and k (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUpwardClosed_isUnitIn _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUpwardClosed_isUnitIn _)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUpwardClosed_isUnitIn _)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasBasicOpenNeighborhood_and hm (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUpwardClosed_isUnitIn _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUpwardClosed_isUnitIn _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasBasicOpenNeighborhood_isUnitIn hT.tr hm hgfw hgfU) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasBasicOpenNeighborhood_isUnitIn hT.tr hm hgTw hgTU))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasBasicOpenNeighborhood_isUnitIn hT.tr hm hν hνU)) hshrT
  have h4' : ∀ t ∈ Tf, t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s : K'')) G := fun t ht => h4 t (by simpa using ht)
  have hK1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.mem_spanIn_away_iff_mem hm hG hTfspan hsm h4'
  obtain ⟨s0, hs0e⟩ := hs0
  have hss : algebraMap K' K'' s0 = s := by rw [hs0e]; simp
  have hsE : (s : K'') ∈ E := s.2
  have hs00 : (s : K'') ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.coe_ne_zero_of_not_mem hsm
  have hsP : s ∉ P := fun h => hsm (hPm s ⟨0, ⟨s0, hs0e⟩⟩ h)
  have hsU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E P) (s : K'') := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hsP
  have hsw : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 0 (s : K'') := ⟨s0, hs0e⟩
  have hpowE : ∀ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s : K''), ∃ M : ℕ, (s : K'') ^ M * z ∈ E := fun z hz =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hsE hs00).1 hz
  have hspw : ∀ M : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 0 ((s : K'') ^ M) := fun M => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_zpow hT0 hsw (M : ℤ); simpa using this
  have hinvs : ∀ M : ℕ, ((s : K'') ^ M)⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s : K'') := fun M => by
    rw [← inv_pow]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E _).pow_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away E _) M
  refine ⟨s0, by rw [hss]; exact hsE, by rw [hss]; exact hsU, ?_⟩
  rw [hss]
  let H0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s : K'')) r f :=
    { s := C.r
      cc := n - C.r
      w := w
      w_pos := hw0
      w_dvd := hwr
      ν := ν
      ν_wt := hν
      ν_unit := h3
      x := X
      y := Y
      dx := dx
      yWeight := dy
      x_wt := hdx
      y_wt := hdy
      x_mem := fun i => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away E _ (hXE i), (hX i).2⟩
      y_mem := fun j => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away E _ (hYE j), (hY j).2⟩
      mm_ne := by
        intro h
        apply hm.ne_top
        rw [Ideal.eq_top_iff_one]
        exact (hK1 1).1 (by simpa using h)
      res := by
        intro l h hh hw
        obtain ⟨M, hM⟩ := hpowE h hh
        have hbw : ((⟨(s : K'') ^ M * h, hM⟩ : E) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E l) := by
          have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_mul hT0 (hspw M) hw; rwa [zero_add] at this
        by_cases hbm : (⟨(s : K'') ^ M * h, hM⟩ : E) ∈ mm
        · refine ⟨0, zero_mem _, ?_, fun _ => rfl⟩
          rw [zero_mul, sub_zero]
          have hin := (hK1 _).2 hbm
          have : h = ((s : K'') ^ M)⁻¹ * ((s : K'') ^ M * h) := by field_simp
          rw [this]
          exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mul_mem_submodule (hinvs M) hin
        · have hwl : (w : ℤ) ∣ l := hdiv l _ hbw hbm
          have hν0 : (ν : K'') ≠ 0 := hνU.2.1
          refine ⟨h * (ν : K'') ^ (-(l / (w : ℤ))), ?_, ?_, fun hnd => absurd hwl hnd⟩
          · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.mem_weightZeroPart_iff]
            refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E _).mul_mem hh (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.zpow_mem_of_isUnitIn h3 _), ?_⟩
            have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_mul hT0 hw (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_zpow hT0 hν (-(l / (w : ℤ))))
            have e : l + (w : ℤ) * -(l / (w : ℤ)) = 0 := by
              rw [mul_neg, Int.mul_ediv_cancel' hwl]; ring
            rwa [e] at this
          · rw [mul_assoc, ← zpow_add₀ hν0, neg_add_cancel, zpow_zero, mul_one, sub_self]
            exact zero_mem _
      max0 := by
        intro a0 ha0 hnot
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.mem_weightZeroPart_iff] at ha0
        obtain ⟨ha0E, ha0w⟩ := ha0
        obtain ⟨M, hM⟩ := hpowE a0 ha0E
        have hbw : ((⟨(s : K'') ^ M * a0, hM⟩ : E) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E 0) := by
          have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_mul hT0 (hspw M) ha0w; rwa [zero_add] at this
        have hbm : (⟨(s : K'') ^ M * a0, hM⟩ : E) ∉ mm := by
          intro hbm
          apply hnot
          have hin := (hK1 _).2 hbm
          have : a0 = ((s : K'') ^ M)⁻¹ * ((s : K'') ^ M * a0) := by field_simp
          rw [this]
          exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mul_mem_submodule (hinvs M) hin
        obtain ⟨β, hβ, -, -, hβ1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.exists_mul_sub_one_mem_of_not_mem hm hbw hbm
        refine ⟨(s : K'') ^ M * β, ?_, ?_⟩
        · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.mem_weightZeroPart_iff]
          refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E _).mul_mem ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E _).pow_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away E _ hsE) M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away E _ β.2), ?_⟩
          have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_mul hT0 (hspw M)
            (show _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 0 (β : K'') by rw [neg_zero] at hβ; exact hβ)
          rwa [zero_add] at this
        · have := (hK1 _).2 hβ1
          have e : (((⟨(s : K'') ^ M * a0, hM⟩ : E) * β - 1 : E) : K'') =
              a0 * ((s : K'') ^ M * β) - 1 := by
            push_cast; ring
          rwa [e] at this
      a₀ := a
      a₀_pos := ha
      b₀ := 0
      f_eq := by rw [zpow_zero, mul_one]; exact h1
      b₁ := b
      b₁_nn := hb
      c₁ := 0
      T_eq := by rw [zpow_zero, mul_one]; exact h2
      rank := by
        rw [hn]
        have : C.r + (n - C.r) = n := by omega
        rw [this]; push_cast; rfl }
  refine ⟨H0, ?_⟩
  intro a0 ha0 hnot
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.mem_weightZeroPart_iff] at ha0
  obtain ⟨ha0E, ha0w⟩ := ha0
  obtain ⟨M, hM⟩ := hpowE a0 ha0E
  have hbw : ((⟨(s : K'') ^ M * a0, hM⟩ : E) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E 0) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.hasWeight_mul hT0 (hspw M) ha0w; rwa [zero_add] at this
  have hbm : (⟨(s : K'') ^ M * a0, hM⟩ : E) ∉ mm := by
    intro hbm
    apply hnot
    have hin := (hK1 _).2 hbm
    have : a0 = ((s : K'') ^ M)⁻¹ * ((s : K'') ^ M * a0) := by field_simp
    rw [this]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mul_mem_submodule (hinvs M) hin
  have hbP : (⟨(s : K'') ^ M * a0, hM⟩ : E) ∉ P := fun h => hbm (hPm _ ⟨0, hbw⟩ h)
  have hbU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt E P) ((s : K'') ^ M * a0) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hbP
  have e : a0 = ((s : K'') ^ M * a0) / (s : K'') ^ M := by field_simp
  rw [e]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUnitIn_div hbU (by simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.isUnitIn_zpow hsU (M : ℤ))

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinatesAway
