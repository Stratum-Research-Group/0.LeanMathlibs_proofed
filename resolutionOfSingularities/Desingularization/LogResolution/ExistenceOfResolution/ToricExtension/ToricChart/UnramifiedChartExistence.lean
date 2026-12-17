import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.AwayCharts
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.KernelUnits
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedAndNormalProperties
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.ChartAtUnramifiedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwaySubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwayUnitsMonotone
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorMonomialRadical
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadicalIn
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalChartOfLocalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedChartExistence
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.existsToroidalChartOfUnramified_of_charZero (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k] [CharZero k] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ExistsToroidalChartOfUnramified k := by
  intro K _ _ _ π A P _ S₀ p r c Q e α y hp hpu hPU hAfg hfrac hS₀ hgen hQ hαint hQA hyA hπR hαR hpπ htr Φ hconst
    hmono hy hunr
  obtain ⟨s₁, hs₁A, hs₁R, S, _, _, het, hnoeth, σ, G, hrange, hconstσ, hmonoσ, hσy, hG, hpG, hker⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.exists_toroidalChart_of_unramifiedAt π A P p Q e α y hp hPU hAfg hfrac hQ hαint hπR hαR hpπ htr Φ hconst hmono hy hunr
  set R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P with hRdef
  have hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := ⟨P, inferInstance, rfl⟩
  have hπR' : π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S₀ := hgen.2 R hR
  have hSA : S₀ ⊆ A := hgen.1
  have hgR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ R := hαR.1
  have hrad' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S₀) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α} := by
    rw [← hπR', hπR, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.radicalIn_spanIn_singleton]
  have hpr : True → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S₀ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α} := fun _ => hπR'.symm.trans hπR
  obtain ⟨u, hu, huR, hgu, -, hgpr, hsgen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_isUnitIn_away_of_radicalIn_eq hR hS₀ hSA hgR True hrad' hpr
  obtain ⟨t, htR, htker⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_unit_mul_mem_of_ker σ (Ideal.span {(p : S) - G}) hker
  have huσ : u ∈ Set.range σ := by rw [hrange]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.le_away A s₁ hu
  obtain ⟨t₂, ht₂⟩ := huσ
  have hT0R : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (σ (t * t₂)) := by rw [map_mul, ht₂]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.isUnitIn_mul htR huR
  obtain ⟨σ', hσ', ⟨m, hm, hrange'⟩, hker'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_localization_away_chart σ hs₁A hs₁R.2.1 hrange (t * t₂) hT0R.2.1 ((p : S) - G) t t₂ rfl hpG htker
  have hsA : s₁ * (s₁ ^ m * σ (t * t₂)) ∈ A := A.mul_mem hs₁A hm
  have hsR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (s₁ * (s₁ ^ m * σ (t * t₂))) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.isUnitIn_mul hs₁R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.isUnitIn_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.isUnitIn_pow hs₁R m) hT0R)
  have hs0 : s₁ * (s₁ ^ m * σ (t * t₂)) ≠ 0 := hsR.2.1
  have h1s : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s₁ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (s₁ * (s₁ ^ m * σ (t * t₂))) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.away_le_away_mul hm hs0
  have htA : σ t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (s₁ * (s₁ ^ m * σ (t * t₂))) := by
    apply h1s; rw [← SetLike.mem_coe, ← hrange]; exact ⟨t, rfl⟩
  have hus : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A u ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (s₁ * (s₁ ^ m * σ (t * t₂))) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact h1s (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.le_away A s₁ hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have e' : u⁻¹ = s₁ ^ (m + 1) * σ t * (s₁ * (s₁ ^ m * σ (t * t₂)))⁻¹ := by
        rw [map_mul, ht₂]
        have h1 : s₁ ≠ 0 := hs₁R.2.1
        have h2 : σ t ≠ 0 := htR.2.1
        have h3 : u ≠ 0 := huR.2.1
        field_simp
        ring
      rw [e']
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (h1s (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.le_away A s₁ hs₁A)) _) htA)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.inv_mem_away _ _)
  haveI := het
  let T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (s₁ * (s₁ ^ m * σ (t * t₂)))) Q e α :=
    { toric := hQ
      αint := hαint
      c := c
      y := y
      S := Localization.Away (t * t₂)
      σ := σ'
      G := algebraMap S (Localization.Away (t * t₂)) G
      range := hrange'
      σconst := fun a => by
        rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (Localization.Away (t * t₂)), hσ', hconstσ]
      σmono := fun q => by
        rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (Localization.Away (t * t₂)), hσ', hmonoσ]
      σy := fun i => by
        rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (Localization.Away (t * t₂)), hσ', hσy]
      ker := by rw [hker', map_sub, map_natCast]
      Gint := by
        have := Ideal.mem_map_of_mem (algebraMap S (Localization.Away (t * t₂))) hG
        rw [Ideal.map_span] at this
        refine Ideal.span_mono ?_ this
        rintro _ ⟨x, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩ }
  refine ⟨_, hsA, hsR, ⟨T, fun i => ⟨i, rfl⟩⟩, ?_⟩
  intro R' hR'
  have hR'A := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hsA hs0 hR'
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A u ≤ R' := hus.trans ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k).spec_iff.1 hR').2.1
  rw [hgen.2 R' hR'A.1]
  apply Set.Subset.antisymm
  · exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 fun s hs => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.spanIn_mono_subalgebra hle ((hsgen s hs).2 trivial))
  · exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 (by
      rintro _ rfl; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.spanIn_mono_subalgebra hle (hgpr trivial)))

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedChartExistence
