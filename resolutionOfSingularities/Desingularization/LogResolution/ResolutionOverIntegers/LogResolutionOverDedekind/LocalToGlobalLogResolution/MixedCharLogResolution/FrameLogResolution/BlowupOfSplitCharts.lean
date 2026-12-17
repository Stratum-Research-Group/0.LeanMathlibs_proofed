import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AppendZeroSaturation
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricChartPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharNonUnit
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
universe u

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem blowupPreservesSplitCharts : BlowupPreservesSplitCharts.{u} p := by
  intro K _ _ _ π m D S V J hVv hJ hmono hcos hsnc hπ hJsp R A r₁ b Q Q₁ e α₁ β₁ hR hA hRA hprod ⟨T⟩ hbd ⟨T₁⟩
    hbd₁ hαN hcent R₁ hR₁ hdom
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p
  have hM := chartMonomialExpansionProperties_powerSeriesBaseRing p
  have hSaturatedToricChart := toricChartOfSaturatedExtension_powerSeriesBaseRing p hM
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have hSR : IsRegularLocalRingOfSnc (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRingOfSnc _
  have hp : Nat.Prime p.p := Fact.out
  have hpu : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := ResidueCharacteristic.not_isUnit_residueChar p
  have hαN₁ : unitMonomial (fun i => e (Fin.castAdd b i)) α₁ ∈ nonUnitsIn R := by rw [← unitMonomial_appendZero]; exact hαN
  have hcent₁ : ∀ q ∈ Q₁, q ≠ 0 → unitMonomial (fun i => e (Fin.castAdd b i)) q ∈ nonUnitsIn R := by
    intro q hq hq0
    rw [← unitMonomial_appendZero]
    refine hcent _ ((appendZero_mem_iff hprod q).2 hq) fun h => hq0 ?_
    funext i
    have := congrFun h (Fin.castAdd b i)
    simpa using this
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R' hR' => hVr.pt hVv hR'⟩
  obtain ⟨f, hfA, hfU, hfV⟩ := hVr.basis hVV hR hA hRA
  obtain ⟨hA₁, hsp₁⟩ := hB.away_chart hA hfA hfU.2.1
  have hRA₁ : R ∈ spec (away A f) := by rw [hsp₁]; exact ⟨hRA, hfU⟩
  obtain ⟨Tf⟩ := nonempty_toricAdicChart_away hB T hfA hfU.2.1
  obtain ⟨T₁f⟩ := nonempty_toricAdicChart_away hB T₁ hfA hfU.2.1
  have hptR : IsChartPoint R := ⟨A, hA, hRA⟩
  have hnoeth : IsNoetherianRing R := (hB.pt hptR).2.2.2.1
  obtain ⟨Γ, hΓf, hΓQ, hJΓ, q₁, hq₁, Nn, hNq⟩ :=
    exists_finite_unitMonomial_spanIn_eq hB hM hp hpu T₁ hRA hαN₁ hbd₁ hcent₁ (hmono R hR) (hcos R hR) (hJsp R hR) hnoeth
  obtain ⟨S₀, hS₀f, -, -, hS₀gen⟩ := hJ (away A f) hA₁ hfV
  have hSf : (unitMonomial (fun i => e (Fin.castAdd b i)) '' Γ).Finite := hΓf.image _
  have heq : spanIn R S₀ = spanIn R (unitMonomial (fun i => e (Fin.castAdd b i)) '' Γ) := by
    rw [← hS₀gen R hRA₁, hJΓ]
  obtain ⟨g, hgA, hgU, hgsp⟩ := exists_isUnitIn_spanIn_eq_on_spec_away hB hRA₁ hS₀f hSf heq
  obtain ⟨hA₂, hsp₂⟩ := hB.away_chart hA₁ hgA hgU.2.1
  have hRA₂ : R ∈ spec (away (away A f) g) := by rw [hsp₂]; exact ⟨hRA₁, hgU⟩
  obtain ⟨T₂⟩ := nonempty_toricAdicChart_away hB Tf hgA hgU.2.1
  obtain ⟨T₁₂⟩ := nonempty_toricAdicChart_away hB T₁f hgA hgU.2.1
  have hA₂A₁ : ∀ R', R' ∈ spec (away (away A f) g) → R' ∈ spec (away A f) := fun R' h => by
    rw [hsp₂] at h; exact h.1
  have hA₂A : ∀ R', R' ∈ spec (away (away A f) g) → R' ∈ spec A := fun R' h => by
    have h1 := hA₂A₁ R' h; rw [hsp₁] at h1; exact h1.1
  have hA₂V : spec (away (away A f) g) ⊆ V := fun R' h => hfV (hA₂A₁ R' h)
  have hbd₂ : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D (away (away A f) g) e (Fin.append α₁ 0) (Fin.append β₁ 1) :=
    fun R' h => hbd R' (hA₂A R' h)
  have hbd₁₂ : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) (away (away A f) g)
      (fun i => e (Fin.castAdd b i)) α₁ β₁ :=
    fun R' h => hbd₁ R' (hA₂A R' h)
  have hQA₂ : ∀ q ∈ Q, unitMonomial e q ∈ away (away A f) g := fun q hq => unitMonomial_mem_of_toricAdicChart T₂ hq
  have hQ₁A₂ : ∀ q ∈ Q₁, unitMonomial (fun i => e (Fin.castAdd b i)) q ∈ away (away A f) g :=
    fun q hq => unitMonomial_mem_of_toricAdicChart T₁₂ hq
  have hSA₂ : unitMonomial (fun i => e (Fin.castAdd b i)) '' Γ ⊆ away (away A f) g := by
    rintro _ ⟨q, hq, rfl⟩; exact hQ₁A₂ q (hΓQ hq)
  have hgen : IsGeneratedOn (away (away A f) g) J (unitMonomial (fun i => e (Fin.castAdd b i)) '' Γ) :=
    ⟨hSA₂, fun R' hR' => by rw [hS₀gen R' (hA₂A₁ R' hR'), hgsp R' hR']⟩
  have hA₂R₁ : away (away A f) g ≤ R₁ := ((hB.spec_iff.1 hRA₂).2.1).trans hdom.1
  obtain ⟨_, ⟨q₀, hq₀Γ, rfl⟩, -, hR₁s⟩ := (hN.charts hVv hA₂V hgen).1 ⟨hR₁, hA₂R₁⟩
  have hq₀ : q₀ ∈ Q₁ := hΓQ hq₀Γ
  have hreg : ∀ R' ∈ spec (away (away A f) g), IsRegularLocalRing R' := by
    intro R' hR'
    have hpt : IsChartPoint R' := by
      obtain ⟨A'', hA'', hRA'', -⟩ := hVr.pt hVv (hA₂V hR'); exact ⟨A'', hA'', hRA''⟩
    exact hSR K (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R' hpt (hsnc R' (hA₂V hR')).1
  have hcov₁ := exists_eq_add_zsmul_of_mem_saturation_monoidAdjoinDifferences T₁.toric hΓQ T₁.αmem hq₀
  have hneg₁ := exists_neg_eq_add_zsmul_of_nsmul_sub_mem (q₀ := q₀) hq₁ hNq
  obtain ⟨-, hnorm, ⟨T'₁⟩, -⟩ := hSaturatedToricChart K (away (away A f) g) p Q₁ (fun i => e (Fin.castAdd b i)) α₁ β₁ hp hpu
    hA₂ T₁₂ (fun R' h _ => hreg R' h) (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q₁ Γ q₀)) q₀ (isToric_saturation_monoidAdjoinDifferences T₁.toric hΓf q₀) (le_saturation_monoidAdjoinDifferences Q₁ Γ q₀)
    hq₀ hcov₁ hneg₁
    (Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (((away (away A f) g : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) : Set K) ∪
      {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q₁ Γ q₀), f = unitMonomial (fun i => e (Fin.castAdd b i)) q})) rfl
  rw [normalizedBlowupChart_unitMonomial_eq_adjoin hQ₁A₂ hΓQ q₀ hnorm] at hR₁s
  have hΓ'Q : appendZero b '' Γ ⊆ Q := by rintro _ ⟨q, hq, rfl⟩; exact (appendZero_mem_iff hprod q).2 (hΓQ hq)
  have hq₀' : appendZero b q₀ ∈ Q := (appendZero_mem_iff hprod q₀).2 hq₀
  have hprod' : IsProdNatOrthant (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q (appendZero b '' Γ) (appendZero b q₀))) (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q₁ Γ q₀)) := isProdNatOrthant_saturation_monoidAdjoinDifferences hprod hΓf q₀
  have hcov := exists_eq_add_zsmul_of_mem_saturation_monoidAdjoinDifferences T.toric hΓ'Q T.αmem hq₀'
  have hNq' : Nn • (Fin.append α₁ (0 : Fin b → ℤ)) - appendZero b q₁ ∈ Q := by
    have h1 : Nn • (Fin.append α₁ (0 : Fin b → ℤ)) - appendZero b q₁ = appendZero b (Nn • α₁ - q₁) := by
      rw [appendZero_sub, appendZero_nsmul]; rfl
    rw [h1]; exact (appendZero_mem_iff hprod _).2 hNq
  have hneg := exists_neg_eq_add_zsmul_of_nsmul_sub_mem (Q := Q) (q₀ := appendZero b q₀) (Set.mem_image_of_mem _ hq₁) hNq'
  have hAeq := adjoin_union_unitMonomial_eq_of_isProdNatOrthant (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (A₂ := away (away A f) g) e hprod hprod' hQA₂
  obtain ⟨-, -, ⟨T'⟩, -⟩ := hSaturatedToricChart K (away (away A f) g) p Q e (Fin.append α₁ 0) (Fin.append β₁ 1) hp hpu
    hA₂ T₂ (fun R' h _ => hreg R' h) (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q (appendZero b '' Γ) (appendZero b q₀))) (appendZero b q₀)
    (isToric_saturation_monoidAdjoinDifferences T.toric (hΓf.image _) _) (le_saturation_monoidAdjoinDifferences Q _ _) hq₀' hcov hneg _ hAeq
  have hle : away (away A f) g ≤ Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (((away (away A f) g : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) :
      Set K) ∪ {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q₁ Γ q₀), f = unitMonomial (fun i => e (Fin.castAdd b i)) q}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hπ' : ∀ R' ∈ spec (Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (((away (away A f) g : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) :
      Set K) ∪ {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q₁ Γ q₀), f = unitMonomial (fun i => e (Fin.castAdd b i)) q})),
      ∀ R'' ∈ spec (away (away A f) g), Dominates R' R'' → π R' = spanIn R' (π R'') :=
    fun R' hR' R'' hR'' hd => hπ R'' (hA₂V hR'') R' (hB.spec_iff.1 hR').1 hd
  have hbd'₁ := isBoundaryCompatibleChart_adjoin_unitMonomial (D := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) hB hle rfl hQ₁A₂ T₁.αmem T₁.βint.1 hq₀ hcov₁ hneg₁
    hπ' hbd₁₂
  have hbd' := isBoundaryCompatibleChart_adjoin_unitMonomial (D := D) hB hle hAeq hQA₂ T.αmem T.βint.1 hq₀' hcov hneg hπ' hbd₂
  exact ⟨_, _, _, hR₁s, hprod', ⟨T'⟩, hbd', ⟨T'₁⟩, hbd'₁⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
