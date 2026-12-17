import Desingularization.SemistableReduction.PolydiscInvariance.CoefficientSubalgebraUnits
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_toFun_coeff_pos_of_ne_zero (hRS : RegularChartLogCoordCorrespondence k) (hSA : CoeffSpanProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hML : LogCharts.TaylorStableIdealMonomial k)
    {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) (q : SeriesAlgHom k K Cr.CoordinateIndex) (hb : IsCoordinateBall k q Cr.coord Cr.isMonomialIndex)
    (hx : ∀ i, Desingularization.LogRegularModels.IsUnitIn η.R (Cr.x i)) {f : K} (hf : f ∈ Cr.R) (hf0 : f ≠ 0) :
    ∃ d, 0 < η.v (coeff d (q f)) := by
  classical
  have hqR : PreservesCoeffs q Cr.R := (preservesChart_of_isCoordinateBall hRS hDeformationExtensionProperties Cr q hb).1
  set S : Set K := coeffSet q {f} with hS
  set I : Set K := Desingularization.LogRegularModels.spanIn Cr.R S with hI
  have hSR : S ⊆ Cr.R := by
    rintro _ ⟨g, hg, d, rfl⟩
    rw [Set.mem_singleton_iff] at hg; subst hg
    exact hqR g hf d
  have hgl : ∀ s ∈ S, HasCoeffsIn (Desingularization.LogRegularModels.spanIn Cr.R S) (q s) := by
    rintro _ ⟨g, hg, d, rfl⟩ e
    rw [Set.mem_singleton_iff] at hg; subst hg
    rw [← FamiliesPreservePushedValuation.coeff_compExpand, FamiliesPreservePushedValuation.compExpand_eq_subst_groupLaw hSA hDeformationExtensionProperties q Cr.coord Cr.isMonomialIndex hb g]
    refine hSA.coefIn_subst (hasZeroConstantCoeffIn_groupLaw Cr.R Cr.isMonomialIndex) (fun d' => ?_) _
    exact Submodule.subset_span ⟨g, rfl, d', rfl⟩
  have hIk : ∀ g ∈ I, HasCoeffsIn I (q g) := hK.kspan q hqR hgl
  have hIdealSubsetRing : I ⊆ Cr.R := spanIn_subset hSR
  have hII : Desingularization.LogRegularModels.spanIn Cr.R I = I := by
    show ((Submodule.span Cr.R (Submodule.span Cr.R S : Set K)) : Set K) = _
    rw [Submodule.span_eq]; rfl
  obtain ⟨⟨r', c', d', e, Q, y, W, fg, sat, gen, maxl, res, sep, dim, bdry⟩, hr, hc, hd, hQ, he, hy, hW⟩ :=
    hRS.toLog Cr {∏ i, Cr.x i} rfl
  dsimp only at hr hc hd hQ he hy hW
  subst hr hc hd
  let L : Desingularization.LogRegularModels.LogCoordinates Cr.R {∏ i, Cr.x i} := ⟨Cr.r, Cr.c, Cr.d, e, Q, y, W, fg, sat, gen, maxl, res, sep, dim, bdry⟩
  have he' : ∀ i, ((e i : Kˣ) : K) = Cr.x i := fun i => by simpa using he i
  have hy' : ∀ i, y i = Cr.y i := fun i => by simpa using hy i
  have hW' : ∀ i, W i = Cr.W i := fun i => by simpa using hW i
  have hT : IsLogTranslation L 1 q := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · show q ((e i : Kˣ) : K) = MvPowerSeries.C ((e i : Kˣ) : K) * (1 + MvPowerSeries.C 1 * X (Sum.inl i))
      rw [he' i]
      have := hb.2.2.2.1 (Sum.inl i)
      simpa [LogCoordinateSystem.coord, LogCoordinateSystem.isMonomialIndex] using this
    · show q (y i) = MvPowerSeries.C (y i) + MvPowerSeries.C 1 * X (Sum.inr (Sum.inl i))
      rw [hy' i]
      have := hb.2.2.2.1 (Sum.inr (Sum.inl i))
      simpa [LogCoordinateSystem.coord, LogCoordinateSystem.isMonomialIndex] using this
    · show q (W i) = MvPowerSeries.C (W i) + MvPowerSeries.C 1 * X (Sum.inr (Sum.inr i))
      rw [hW' i]
      have := hb.2.2.2.1 (Sum.inr (Sum.inr i))
      simpa [LogCoordinateSystem.coord, LogCoordinateSystem.isMonomialIndex] using this
  have hMI := hML K (fun _ => {∏ i, Cr.x i}) Cr.R Cr.pt L q I hb.1 hT hIdealSubsetRing hII hIk
  have hfI : f ∈ I := hSA.subset_coeffSpan (R := Cr.R) (τ := q) hb.1 (Set.mem_singleton f)
  have hex : ∃ m ∈ I, ∃ a ∈ Q, m = LogCharts.laurentMonomial e a := by
    by_contra hne
    push_neg at hne
    have h0 : I ∩ {m | ∃ a ∈ L.Q, m = LogCharts.laurentMonomial L.e a} = ∅ := by
      ext m; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hm ⟨a, ha, rfl⟩; exact hne _ hm a ha rfl
    rw [hMI, h0] at hfI
    change f ∈ Submodule.span Cr.R (∅ : Set K) at hfI
    rw [Submodule.span_empty, Submodule.mem_bot] at hfI
    exact hf0 hfI
  obtain ⟨m, hmI, a, ha, rfl⟩ := hex
  have hmU : Desingularization.LogRegularModels.IsUnitIn η.R (LogCharts.laurentMonomial e a) := by
    unfold LogCharts.laurentMonomial
    rw [Units.coe_prod]
    refine isUnitIn_prod _ _ fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, he' i]
    exact isUnitIn_zpow (hx i) _
  by_contra hall
  push_neg at hall
  have hz := toFun_eq_zero_of_mem_spanIn η Cr.cen.1 (S := S) (fun s hs => by
    obtain ⟨g, hg, d, rfl⟩ := hs
    rw [Set.mem_singleton_iff] at hg; subst hg
    exact ⟨Cr.cen.1 (hqR g hf d), le_antisymm (hall d) (η.nonneg _)⟩) _ hmI
  exact ((η.supp _ hz.1).1 hz.2) hmU

theorem ring_eq_top_of_isInvariantUnderPolydisc (hB : SubalgebraSpectrumProperties k) (hRS : RegularChartLogCoordCorrespondence k) (hSA : CoeffSpanProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hML : LogCharts.TaylorStableIdealMonomial k)
    {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) (q : SeriesAlgHom k K Cr.CoordinateIndex) (r : ℝ) (hb : IsCoordinateBall k q Cr.coord Cr.isMonomialIndex)
    (hx : ∀ i, Desingularization.LogRegularModels.IsUnitIn η.R (Cr.x i)) (hr : 0 < r) (hfix : IsInvariantUnderPolydisc η (fun _ => r) q) : η.R = ⊤ := by
  obtain ⟨-, -, hfrac, -⟩ := hB.pt Cr.pt
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hfrac z
  have hbR : b ∈ η.R := Cr.cen.1 hb'
  have hbU : Desingularization.LogRegularModels.IsUnitIn η.R b := by
    obtain ⟨d, hd⟩ := exists_toFun_coeff_pos_of_ne_zero hRS hSA hDeformationExtensionProperties hK hML Cr q hb hx hb' hb0
    have h1 := (hfix b hbR).2 d
    by_contra hn
    have h0 := (η.supp b hbR).2 hn
    rw [h0] at h1
    have := mul_pos hd (radiusPow_const_pos hr d)
    linarith
  rw [div_eq_mul_inv]
  exact η.R.mul_mem (Cr.cen.1 ha) hbU.2.2

end Desingularization.SemistableReduction.CubeTranslations.BallGaussPointProperties
