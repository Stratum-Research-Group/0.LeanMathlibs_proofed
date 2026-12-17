import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.AlongTowers
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.TowerComposition
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra MvPowerSeries

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

private theorem hasCoeffsIn_iff_exists_map {σ : Type} (R : Subalgebra k K) (u : MvPowerSeries σ K) :
    HasCoeffsIn (R : Set K) u ↔ ∃ u' : MvPowerSeries σ R, MvPowerSeries.map (algebraMap R K) u' = u := by
  constructor
  · intro h
    have h' : ∀ d, coeff d u ∈ (R : Set K) := h
    refine ⟨fun n => ⟨coeff n u, h' n⟩, ?_⟩
    ext n
    rfl
  · rintro ⟨u', rfl⟩ n
    rw [MvPowerSeries.coeff_map]
    exact (coeff n u').2

private def unitMultiples (R : Subalgebra k K) {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) : Subgroup Kˣ where
  carrier := {x | ∃ u : MvPowerSeries σ R, constantCoeff u = 1 ∧
    τ (x : K) = C (x : K) * MvPowerSeries.map (algebraMap R K) u}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨u, hu0, hu⟩ ⟨v, hv0, hv⟩
    refine ⟨u * v, by rw [map_mul, hu0, hv0, one_mul], ?_⟩
    rw [Units.val_mul, map_mul, hu, hv, map_mul, map_mul]
    ring
  inv_mem' := by
    rintro x ⟨u, hu0, hu⟩
    have hunit : IsUnit u := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hu0]; exact isUnit_one
    obtain ⟨w, rfl⟩ := hunit
    refine ⟨((w⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R), ?_, ?_⟩
    · have h := congrArg constantCoeff w.mul_inv
      rw [map_mul, hu0, one_mul, map_one] at h
      exact h
    · have h1 : τ (x : K) * τ ((x⁻¹ : Kˣ) : K) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have h2 : τ (x : K) * (C ((x⁻¹ : Kˣ) : K) * MvPowerSeries.map (algebraMap R K)
          ((w⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R)) = 1 := by
        rw [hu]
        calc C (x : K) * MvPowerSeries.map (algebraMap R K) (w : MvPowerSeries σ R) *
              (C ((x⁻¹ : Kˣ) : K) * MvPowerSeries.map (algebraMap R K)
                ((w⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R))
            = C ((x : K) * ((x⁻¹ : Kˣ) : K)) * MvPowerSeries.map (algebraMap R K)
                ((w : MvPowerSeries σ R) * ((w⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R)) := by
              rw [map_mul, map_mul]; ring
          _ = 1 := by rw [Units.mul_inv, Units.mul_inv, map_one, map_one, one_mul]
      calc τ ((x⁻¹ : Kˣ) : K)
          = τ ((x⁻¹ : Kˣ) : K) * (τ (x : K) * (C ((x⁻¹ : Kˣ) : K) * MvPowerSeries.map (algebraMap R K)
              ((w⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R))) := by rw [h2, mul_one]
        _ = (τ (x : K) * τ ((x⁻¹ : Kˣ) : K)) * (C ((x⁻¹ : Kˣ) : K) * MvPowerSeries.map (algebraMap R K)
              ((w⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R)) := by ring
        _ = _ := by rw [h1, one_mul]

private theorem mem_unitMultiples_of_isUnitIn (R : Subalgebra k K) {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {v : K}
    (hvR : v ∈ R) (hv0 : v ≠ 0) (hvinv : v⁻¹ ∈ R) : Units.mk0 v hv0 ∈ unitMultiples R τ := by
  obtain ⟨w, hw⟩ := (hasCoeffsIn_iff_exists_map R _).1 (hk v hvR)
  have hw0 : ((constantCoeff w : R) : K) = v := by
    have h := congrArg (coeff 0) hw
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0] at h
    exact h
  refine ⟨C (⟨v⁻¹, hvinv⟩ : R) * w, ?_, ?_⟩
  · rw [map_mul, MvPowerSeries.constantCoeff_C]
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, hw0, Subalgebra.coe_one]
    exact inv_mul_cancel₀ hv0
  · rw [Units.val_mk0, map_mul, MvPowerSeries.map_C, hw, ← mul_assoc, ← map_mul]
    simp [hv0]

theorem mapsToUnitMultiple_of_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (L : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : Desingularization.SemistableReduction.BallPresentations.IsLogTranslation L 1 τ) (hk : ∀ f ∈ R, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (R : Set K) (τ f)) {m : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) :
    Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ m := by
  classical
  obtain ⟨a, -, hv⟩ := LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k K π R hpt L m hm
  obtain ⟨hvR, hv0, hvinv⟩ := hv
  have hlm0 : LogCharts.laurentMonomial L.e a ≠ 0 := by
    rw [LogCharts.laurentMonomial.eq_1]; exact Units.ne_zero _
  have he : ∀ i, L.e i ∈ unitMultiples R τ := by
    intro i
    refine ⟨1 + X (Sum.inl i), by simp, ?_⟩
    rw [hT.1 i]
    simp
  have hlmH : (∏ i, L.e i ^ a i) ∈ unitMultiples R τ :=
    Subgroup.prod_mem _ (fun i _ => Subgroup.zpow_mem _ (he i) _)
  have hvH : Units.mk0 (m / LogCharts.laurentMonomial L.e a) hv0 ∈ unitMultiples R τ :=
    mem_unitMultiples_of_isUnitIn R τ h0 hk hvR hv0 hvinv
  obtain ⟨u, hu0, hu⟩ := (unitMultiples R τ).mul_mem hvH hlmH
  have hm' : m = ((Units.mk0 (m / LogCharts.laurentMonomial L.e a) hv0 * ∏ i, L.e i ^ a i : Kˣ) : K) := by
    have : ((∏ i, L.e i ^ a i : Kˣ) : K) = LogCharts.laurentMonomial L.e a := by
      rw [LogCharts.laurentMonomial.eq_1]
    rw [Units.val_mul, this, Units.val_mk0, div_mul_cancel₀ _ hlm0]
  refine ⟨MvPowerSeries.map (algebraMap R K) u, (hasCoeffsIn_iff_exists_map R _).2 ⟨u, rfl⟩, ?_, ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hu0, map_one]
  · rw [hm']; exact hu

private theorem coeff_mem_span_of_mem_span {σ : Type} {R : Subalgebra k K} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {S : Set K}
    (hS : ∀ s ∈ S, ∀ d, coeff d (τ s) ∈ Submodule.span R S) {f : K}
    (hf : f ∈ Submodule.span R S) : ∀ d, coeff d (τ f) ∈ Submodule.span R S := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro d; simp
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul r x _ hx =>
    intro d
    have hr : ∀ d, coeff d (τ (r : K)) ∈ (R : Set K) := hk r r.2
    show coeff d (τ ((r : K) * x)) ∈ Submodule.span R S
    rw [map_mul, MvPowerSeries.coeff_mul]
    refine Submodule.sum_mem _ (fun p _ => ?_)
    exact Submodule.smul_mem _ (⟨_, hr p.1⟩ : R) (hx p.2)

theorem monomialHull_eq_taylorCoeffSpan {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (hπ : π R ⊆ R) (hI : II R ⊆ R)
    (hg : _root_.Desingularization.LogRegularModels.IsLogRegular π R) : monomialHull π II R = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorCoeffSpans.taylorCoeffSpan π II R := by
  have hTP := LogCharts.LogChartProperties.existsUniqueTaylorMapAtPoint k
  have hSA := SemistableReduction.BallFamilies.coeffSpanProperties k
  have hTM : LogCharts.TaylorCoeffSpans.HasTaylorMap π R :=
    LogCharts.TaylorCoeffSpans.hasTaylorMap_of_isPoint hTP hpt hg
  apply Set.Subset.antisymm
  · have hmono := LogCharts.TaylorCoeffSpans.isMonomialIdeal_taylorCoeffSpan (I := II) hSA hTP
      (LogCharts.LogChartProperties.taylorStableIdealMonomial k)
      (LogCharts.LogChartProperties.monoidMonomialsAreMonomial k) hpt hπ hI hTM
    have hmono' : LogCharts.TaylorCoeffSpans.taylorCoeffSpan π II R = _root_.Desingularization.LogRegularModels.spanIn R
        (LogCharts.TaylorCoeffSpans.taylorCoeffSpan π II R ∩ _root_.Desingularization.LogRegularModels.monomials π R) := hmono
    intro x hx
    rw [monomialHull.eq_1, Set.mem_iInter₂] at hx
    have hx' := hx (LogCharts.TaylorCoeffSpans.taylorCoeffSpan π II R ∩ _root_.Desingularization.LogRegularModels.monomials π R)
      ⟨Set.inter_subset_right, by rw [← hmono']; exact LogCharts.TaylorCoeffSpans.subset_taylorCoeffSpan hSA hTM⟩
    rw [hmono']
    exact hx'
  · intro x hx
    rw [monomialHull.eq_1, Set.mem_iInter₂]
    rintro S ⟨hSm, hIS⟩
    obtain ⟨C, τ, ⟨h0, hT, hk⟩, heq⟩ := LogCharts.TaylorCoeffSpans.exists_taylorCoeffSpan_eq_coeffSpan (I := II) hTM
    rw [heq, SemistableReduction.BallFamilies.coeffSpan.eq_1] at hx
    have hS : ∀ s ∈ S, ∀ d, coeff d (τ s) ∈ Submodule.span R S := by
      intro s hs d
      obtain ⟨u, hu, -, hτs⟩ := mapsToUnitMultiple_of_mem_monomials hpt C τ h0 hT hk (hSm hs)
      have hu' : ∀ d, coeff d u ∈ (R : Set K) := hu
      rw [hτs, MvPowerSeries.coeff_C_mul, mul_comm]
      exact Submodule.smul_mem _ (⟨_, hu' d⟩ : R) (Submodule.subset_span hs)
    have hsub : SemistableReduction.BallFamilies.coeffSet τ (II R) ⊆ (Submodule.span R S : Set K) := by
      rintro g ⟨f, hf, d, rfl⟩
      exact coeff_mem_span_of_mem_span τ hk hS (hIS hf) d
    exact Submodule.span_le.2 hsub hx

theorem isCoherentIdeal_congr {W : _root_.Desingularization.LogRegularModels.Model k K} {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W I) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J := by
  intro A hA hAW
  obtain ⟨S, hfin, hSA, hne, hS⟩ := hI A hA hAW
  exact ⟨S, hfin, hSA, hne, fun R hR => (h R (hAW hR)).symm.trans (hS R hR)⟩

theorem isPoint_of_mem {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX
  rw [hXs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

private theorem apply_subset_of_mem {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX
  have hR' := hR
  rw [hXs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]; exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A (hs A hA) hAX
  rw [hS R hRA]
  apply LogCharts.TaylorCoeffSpans.spanIn_subset
  obtain ⟨p, hp, rfl⟩ := hRA
  exact fun x hx => SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p (hSA hx)

theorem isCoherentIdeal_monomialHull {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (monomialHull π II) := by
  obtain ⟨hXn, hπc, -, hsnc⟩ := hX
  obtain ⟨π', hπ'⟩ : ∃ π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K, π' = fun R => π R ∩ R := ⟨_, rfl⟩
  have hπ'R : ∀ R, π' R ⊆ R := by intro R; rw [hπ']; exact Set.inter_subset_right
  have hπ'eq : ∀ R ∈ X, π' R = π R := by
    intro R hR; rw [hπ']; exact Set.inter_eq_left.2 (apply_subset_of_mem hXn hπc hR)
  have hgood : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsLogRegular π' R := by
    intro R hR
    obtain ⟨C, -⟩ := hsnc R hR
    show Nonempty (_root_.Desingularization.LogRegularModels.LogCoordinates R (π' R))
    rw [hπ'eq R hR]; exact ⟨C⟩
  have hcoh := LogCharts.TaylorCoeffSpans.isIdealSheaf_taylorCoeffSpan (I := II)
    (subalgebraSpectrumProperties k) (SemistableReduction.BallFamilies.coeffSpanProperties k)
    (SemistableReduction.BallFamilies.FamilyAxioms.deformationExtensionProperties k)
    (LogCharts.LogChartProperties.existsUniqueTaylorMapAtPoint k)
    (LogCharts.LogChartProperties.taylorMapUniqueUpToReparametrization k)
    (LogCharts.LogChartProperties.existsLogChartNearPoint k)
    (SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
    (LogCharts.LogChartProperties.logChartTaylorExistsUnique k)
    (V := X) (fun R hR => isPoint_of_mem hXn hR) hπ'R hgood hII
    (isCoherentIdeal_congr (fun R hR => (hπ'eq R hR).symm) hπc)
  refine isCoherentIdeal_congr (fun R hR => ?_) hcoh
  have hmon : _root_.Desingularization.LogRegularModels.monomials π' R = _root_.Desingularization.LogRegularModels.monomials π R := by
    unfold _root_.Desingularization.LogRegularModels.monomials; rw [hπ'eq R hR]
  rw [← monomialHull_eq_taylorCoeffSpan (isPoint_of_mem hXn hR) (hπ'R R) (apply_subset_of_mem hXn hII hR) (hgood R hR),
    monomialHull.eq_1, monomialHull.eq_1, hmon]

theorem isMonomialIdeal_monomialHull {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hLM : IsLogMonomial π II X) {R : Subalgebra k K}
    (hR : R ∈ X) : _root_.Desingularization.LogRegularModels.IsMonomialIdeal π (monomialHull π II) R := by
  obtain ⟨hXn, hπc, -, hsnc⟩ := hX
  have hpt := isPoint_of_mem hXn hR
  have hπR := apply_subset_of_mem hXn hπc hR
  have hg : _root_.Desingularization.LogRegularModels.IsLogRegular π R := by
    obtain ⟨C, -⟩ := hsnc R hR; exact ⟨C⟩
  have hIR : II R ⊆ R := by
    obtain ⟨P⟩ := hLM R hR
    obtain ⟨C, hC, n, u, -, I0, sz, heq, -⟩ := P
    have hnu : ∀ x ∈ _root_.Desingularization.LogRegularModels.spanIn R
        ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y), x ∈ R := by
      intro x hx; rw [← C.maxl] at hx; exact hx.1
    have hC' : ∀ a : Fin C.r → ℤ, a ∈ C.Q ↔ ∀ i, 0 ≤ a i := hC
    have he : ∀ i, (C.e i : K) ∈ R := by
      intro i
      refine hnu _ (Submodule.subset_span (Or.inl ⟨Pi.single i 1, (hC' _).2 (fun j => ?_), ?_, ?_⟩))
      · by_cases h : j = i
        · subst h; simp
        · simp [Pi.single_apply, h]
      · intro h; have := congrFun h i; simp at this
      · simp [Pi.single_apply]
    have hy : ∀ j, C.y j ∈ R := fun j => hnu _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
    have hmono : ∀ a, monomial C a ∈ R := by
      intro a; rw [monomial.eq_1]; exact Subalgebra.prod_mem _ (fun i _ => Subalgebra.pow_mem _ (he i) _)
    rw [heq]
    apply LogCharts.TaylorCoeffSpans.spanIn_subset
    rintro x (⟨a, -, rfl⟩ | hx)
    · exact hmono a
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨j, a, -, rfl⟩ := hx
      exact Subalgebra.mul_mem _ (hmono a) (hy _)
  have h2 := monomialHull_eq_taylorCoeffSpan hpt hπR hIR hg
  show monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R
    (monomialHull π II R ∩ _root_.Desingularization.LogRegularModels.monomials π R)
  rw [h2]
  exact LogCharts.TaylorCoeffSpans.isMonomialIdeal_taylorCoeffSpan
    (SemistableReduction.BallFamilies.coeffSpanProperties k)
    (LogCharts.LogChartProperties.existsUniqueTaylorMapAtPoint k)
    (LogCharts.LogChartProperties.taylorStableIdealMonomial k)
    (LogCharts.LogChartProperties.monoidMonomialsAreMonomial k) hpt hπR hIR
    (LogCharts.TaylorCoeffSpans.hasTaylorMap_of_isPoint (LogCharts.LogChartProperties.existsUniqueTaylorMapAtPoint k) hpt hg)

end Desingularization.WeakFactorization.MonomialTowers.TowerComposition
