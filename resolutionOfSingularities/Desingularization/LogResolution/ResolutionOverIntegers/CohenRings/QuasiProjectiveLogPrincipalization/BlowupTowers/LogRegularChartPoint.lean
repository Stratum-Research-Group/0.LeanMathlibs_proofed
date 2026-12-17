import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LocalToricFormOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorChartToricFormOfUnit
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.FrameBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RadiusTorsorLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalToricFormCriteria
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution (torsorOpenInPulledModel)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
universe u
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ]
  {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {ee mt : ℕ} {sb : Fin ee → Λ} {t : Fin mt → Λ}
  {ph : Λ →+* Λ}

theorem isChartPoint_and_isLogRegular_of_comapBase_eq (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ)
    (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal Λ) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular Λ)
    (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange Λ) (hBL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm.BaseChangedToricChartIsLocallyToric Λ)
    {K K₂ : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)}
    {V : PointSpace Λ K} {T : K₂} {r₀ : ℕ}
    (hp₂ : F₂.p = p) (hsc : BoundaryContainsParameters F₂ t) (hDom : StablePrincipalization.IsSncDomain F (fun _ => True) V) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) (hr : 0 < r₀)
    (hRad : StablePrincipalization.IsRadiusTorsorVariable F F₂ T r₀) {z : Subalgebra Λ K} (hz : z ∈ V) {R₀ : Subalgebra Λ K₂} {A : Subalgebra Λ K}
    {m₁ m₂ : K} (hD : IsRadiusTorsorChartData F.G V (frameBoundaryIdeal F) unitIdeal A m₁ m₂) (hR₀s : R₀ ∈ spec (radiusTorsorChart A m₁ m₂ r₀ T))
    (hz0 : comapBase (K := K) R₀ = z) :
    IsChartPoint R₀ ∧ (∃ R₂ ∈ F₂.X, Dominates R₀ R₂) ∧ IsLogRegular (frameBoundaryIdeal F₂) R₀ ∧ frameBoundaryIdeal F₂ R₀ = spanIn R₀ {algebraMap K K₂ m₁} ∧
      ((p : ℕ) : K₂) ∈ frameBoundaryIdeal F₂ R₀ ∧ (∀ i, algebraMap Λ K₂ (t i) ∈ frameBoundaryIdeal F₂ R₀) ∧
      IsLocalToricForm (z.map (IsScalarTower.toAlgHom Λ K K₂))
        ((IsScalarTower.toAlgHom Λ K K₂) '' boundaryMonoid (frameBoundaryIdeal F) z ∪ {T}) (frameBoundaryIdeal F₂) R₀ := by
  have hDom' := hDom
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, hVne, hsnc, hVinv, -⟩ := hDom'
  obtain ⟨hTt, hTK, hX₂, hπ₂, -⟩ := id hRad
  have hH := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  have hRA : z ∈ spec A := hz0 ▸ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hH hTt hTK hD hR₀s
  have hdom : Dominates (comapBase (K := K) R₀) z := by rw [hz0]; exact ⟨le_rfl, fun _ h => h⟩
  have hAz : A ≤ z := (hb.spec_iff.1 hRA).2.1
  obtain ⟨hN1, hD1⟩ := hD.2.2.2.2.2.2.2 z hRA
  obtain ⟨⟨C0, -⟩, -⟩ := hsnc z hz
  have C : LogCoordinates z (spanIn z {m₁}) := hN1 ▸ C0
  have hpz : ((F.p : ℕ) : K) ∈ frameBoundaryIdeal F z := by
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := hVo.1 hz
    exact Submodule.subset_span ⟨R₂, hR₂, hd, F.pπ R₂ hR₂⟩
  have hpg : ((F.p : ℕ) : K) ∈ spanIn z {m₁} := hN1 ▸ hpz
  have hm₁z : m₁ ∈ z := hAz hD.2.2.2.1
  have hm₂z : m₂ ∈ z := hAz hD.2.2.2.2.1
  have hz1 : spanIn z {m₂} = (z : Set K) := hD1.symm
  have hsub : ∀ x ∈ spanIn z {m₁}, x ∈ z := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := z)).1 hx
    exact z.mul_mem hc hm₁z
  have hm₁g : spanIn z {m₁} ⊆ radicalIn z {m₁} := fun x hx => ⟨hsub x hx, 1, by rw [pow_one]; exact hx⟩
  have hm₂g : spanIn z {m₁} ⊆ radicalIn z {m₂} := fun x hx => ⟨hsub x hx, 1, by rw [pow_one, hz1]; exact hsub x hx⟩
  have hp0 : ((F.p : ℕ) : K) ≠ 0 := by
    rw [← map_natCast (algebraMap Λ K)]
    intro h
    have := (FaithfulSMul.algebraMap_injective Λ K) (h.trans (map_zero _).symm)
    exact F.p_prime.ne_zero (Nat.cast_eq_zero.1 this)
  have hm₁0 : m₁ ≠ 0 := by
    intro h0
    obtain ⟨c, -, hc⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := z)).1 hpg
    exact hp0 (by rw [hc, h0, mul_zero])
  have hm₂0 : m₂ ≠ 0 := by
    intro h0
    have h1 : (1 : K) ∈ spanIn z {m₂} := by rw [hz1]; exact z.one_mem
    obtain ⟨c, -, hc⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := z)).1 h1
    exact one_ne_zero (by rw [hc, h0, mul_zero])
  have hpu : ¬ IsUnit ((F.p : ℕ) : Λ) := F.p_nonunit
  obtain ⟨heq, -⟩ := torsorOpenInPulledModel hb hgr hv hm hk hnf hI hN F F₂ V J r₀ T hJ hVo hVinv hPr hr hRad
  have hR₀V : R₀ ∈ StablePrincipalization.radiusTorsor F V r₀ T := ⟨A, m₁, m₂, hD, hR₀s⟩
  rw [heq] at hR₀V
  obtain ⟨⟨R₂, hR₂X, -, -, -, -, -, -, hdom2⟩, -⟩ := hR₀V
  have hR₂X' := hR₂X
  rw [hX₂] at hR₂X'
  obtain ⟨A₀, n₁, n₂, hD₀, hR₂s⟩ := hR₂X'
  have hHX := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.torsorHypotheses_space hv hm hI F hr hPr
  have hRA₀ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHX hTt hTK hD₀ hR₂s
  have hG₀ : IsGeneratedOn A₀ (pullback F.X F.π) {n₁} := ⟨Set.singleton_subset_iff.2 hD₀.2.2.2.1, fun R hR => by
    rw [hI.pull_self F.var F.idl (hD₀.2.2.1 hR)]; exact (hD₀.2.2.2.2.2.2.2 R hR).1⟩
  have hπR₂ : F₂.π R₂ = spanIn R₂ {algebraMap K K₂ n₁} := by
    rw [hπ₂ R₂ hR₂X, (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.genOn_torsorChart_pullToExtension hb hv hk hHX hTt hTK hD₀ hG₀).2 R₂ hR₂s, Set.image_singleton]
  have hloc : IsLocalSubalgebra R₀ := (hb.spec_iff.1 hR₀s).1
  have hpi1 : frameBoundaryIdeal F₂ R₀ = spanIn R₀ {algebraMap K K₂ n₁} := by
    show pullback F₂.X F₂.π R₀ = _
    rw [hI.pull_at F₂.var hR₂X hloc hdom2, hπR₂, spanIn_spanIn_of_le hdom2.1]
  have hdz : Dominates z (comapBase (K := K) R₂) := hz0 ▸ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hdom2
  have hlocz : IsLocalSubalgebra z := (hb.pt ⟨A, hD.1, hRA⟩).1
  have hnz : frameBoundaryIdeal F z = spanIn z {n₁} := by
    show pullback F.X F.π z = _
    rw [hI.pull_at F.var (hD₀.2.2.1 hRA₀) hlocz hdz, (hD₀.2.2.2.2.2.2.2 _ hRA₀).1, spanIn_spanIn_of_le hdz.1]
  have hnm : spanIn z {n₁} = spanIn z {m₁} := hnz.symm.trans hN1
  have hzR : ∀ x ∈ z, algebraMap K K₂ x ∈ R₀ := fun x hx => hdom.1 hx
  have hpi : frameBoundaryIdeal F₂ R₀ = spanIn R₀ {algebraMap K K₂ m₁} := by
    rw [hpi1]
    apply Set.Subset.antisymm
    · have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.spanIn_image_subset_of_subset hzR (S := {n₁}) (S' := {m₁}) hnm.le
      rwa [Set.image_singleton, Set.image_singleton] at this
    · have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.spanIn_image_subset_of_subset hzR (S := {m₁}) (S' := {n₁}) hnm.ge
      rwa [Set.image_singleton, Set.image_singleton] at this
  have hFp : F.p = p := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure.eq_of_prime_of_not_isUnit_natCast hW F.p_prime F.p_nonunit
  have htR : ∀ i, algebraMap Λ K₂ (t i) ∈ frameBoundaryIdeal F₂ R₀ := fun i =>
    Submodule.subset_span ⟨R₂, hR₂X, hdom2, hsc R₂ hR₂X i⟩
  have htg : ∀ i, algebraMap Λ K (t i) ∈ spanIn z {m₁} := fun i => by
    obtain ⟨c, hc, hct⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R₀)).1 (hpi ▸ htR i)
    have h1 : algebraMap K K₂ (algebraMap Λ K (t i) / m₁) = c := by
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, hct, mul_div_assoc, div_self ((map_ne_zero _).2 hm₁0), mul_one]
    refine (MinimalExponents.mem_spanIn_singleton_iff (R := z)).2 ⟨algebraMap Λ K (t i) / m₁, ?_, (div_mul_cancel₀ _ hm₁0).symm⟩
    rw [← hz0]; show algebraMap K K₂ _ ∈ R₀; rw [h1]; exact hc
  rw [hFp] at hpg hpu
  have key : IsChartPoint R₀ ∧ Nonempty (LogCoordinates R₀ (spanIn R₀ {algebraMap K K₂ m₁})) ∧
      IsLocalToricForm (z.map (IsScalarTower.toAlgHom Λ K K₂))
        ((IsScalarTower.toAlgHom Λ K K₂) '' boundaryMonoid (fun S => spanIn S {m₁}) z ∪ {T})
        (fun S => spanIn S {algebraMap K K₂ m₁}) R₀ := by
    by_cases hU : IsUnitIn z m₁
    · obtain ⟨h1, h2⟩ := radiusTorsorChart_isLocalToricForm_of_isUnitIn Λ hb hRA hD.1 C hU hm₁z hm₁g hm₂z hm₂g hr hTt hTK hR₀s hdom
      exact ⟨h1, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.nonempty_logCoordinates_radiusTorsorChart_of_dominates Λ hb hRA hD.1 C hU hm₁z hm₁g hm₂z hm₂g hr hTt hTK hR₀s hdom, h2⟩
    · obtain ⟨h1, h2⟩ := isChartPoint_and_isLocalToricForm_of_mem_spec_radiusTorsorChart hW hb hE hToricBaseChange hBL hRA hD.1 hpu hm₁z hpg htg C hU hm₁z hm₁0 hm₁g hm₂z
        hm₂0 hm₂g hr hTt hTK hR₀s hdom
      exact ⟨h1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.nonempty_logCoordinates_radiusTorsorChart_of_boundary hW hE hG hToricBaseChange hRA hD.1 hpu hm₁z hpg htg C hU hm₁z hm₁0
        hm₁g hm₂z hm₂0 hm₂g hr hTt hTK hR₀s hdom, h2⟩
  obtain ⟨hpt, ⟨LC⟩, hML⟩ := key
  refine ⟨hpt, ⟨R₂, hR₂X, hdom2⟩, ?_, hpi, ?_, htR, ?_⟩
  · unfold IsLogRegular; rw [hpi]; exact ⟨LC⟩
  · rw [hpi]
    obtain ⟨c, hc, hcp⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := z)).1 hpg
    refine (MinimalExponents.mem_spanIn_singleton_iff (R := R₀)).2 ⟨algebraMap K K₂ c, hzR c hc, ?_⟩
    rw [← map_mul, ← hcp, map_natCast]
  · rw [boundaryMonoid_congr (π := frameBoundaryIdeal F) (π' := fun S => spanIn S {m₁}) hN1]
    exact isLocalToricForm_congr hpi.symm hML

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LocalToricForm
