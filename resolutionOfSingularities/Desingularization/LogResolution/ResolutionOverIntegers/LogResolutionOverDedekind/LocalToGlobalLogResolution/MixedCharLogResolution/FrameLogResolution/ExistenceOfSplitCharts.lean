import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FinAppendSplitting
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelTube
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharNonUnit
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

theorem existsSplitChartAt (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ExistsSplitChartAt.{u} p := by
  classical
  intro K _ _ _ F m D S hF hD hdisj W V hW hVW hsnc R hR hR1
  obtain ⟨J, hJ, rfl⟩ := hW
  have hB := chartAxioms_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  have hOver : LiesOver V F.X := fun R' hR' => by
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hVW.1 hR'
    exact ⟨R0, hR0, hdom⟩
  have hmodel : F.IsBlowupModel (normalizedBlowup F.X J) := ⟨J, hJ, rfl⟩
  have hπQ : F.IsAdmissibleIdeal F.X F.π :=
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.isBlowupModel_space_and_isAdmissibleIdeal_boundaryIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupCalculus p) F).2
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.pullbackIsQIdeal p K 0 F _ V F.π hmodel hVW hπQ
  obtain ⟨hsncD, hprin⟩ := hsnc R hR
  obtain ⟨C, hS⟩ := hsncD.1
  have hGDP : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogRegularWithDivisorsPrincipal (pullback F.X F.π) D R := ⟨⟨C⟩, hprin⟩
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hVW.2 R hR
  have hpt : IsChartPoint R := ⟨A₀, hA₀, hRA₀⟩
  obtain ⟨Sg, hSf, hSA, -, hSgen⟩ := hQV.1 A₀ hA₀ hA₀V
  have hp : F.p = p := hF.1
  have hpu : ¬ IsUnit (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    have h := F.p_nonunit; rwa [hp] at h
  have hpπ : ∀ R' ∈ spec A₀, (p : K) ∈ pullback F.X F.π R' := fun R' hR' => by
    have := OpenFrame.residueChar_mem_pullback F hOver (hA₀V hR'); rwa [hp] at this
  have htπ : ∀ R' ∈ spec A₀, ∀ i, algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K (p.parameters i) ∈ pullback F.X F.π R' := fun R' hR' i => by
    obtain ⟨R0, hR0, hdom⟩ := hOver R' (hA₀V hR')
    exact Submodule.subset_span ⟨R0, hR0, hdom, hF.2.2.1 rfl R0 hR0 i⟩
  let P : Fin C.r → Prop := fun i => ∃ k, k ∉ S ∧ ∃ O ∈ D k, R ≤ O ∧ (C.e i : K) ∈ nonUnitsIn O
  obtain ⟨r₁, b, σ, hσ1, hσ2⟩ := exists_fin_append_equiv_split P
  set C' := logCoordinatesPerm C σ with hC'
  have hS' : ∀ a, a ∈ C'.Q ↔ ∀ i, 0 ≤ a i := mem_logCoordinatesPerm_monoid_iff C hS σ
  obtain ⟨s, hs, hsR, α, β, ⟨T⟩, hbd, hαR, hcs⟩ := (Fact.out : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)).ex p.p p.κ p.red p.e p.m0 p.s p.parameters p.φ p.hB K (pullback F.X F.π) D A₀ R Sg hpu
    hA₀ hRA₀ hSf ⟨hSA, hSgen⟩ hpπ htπ hR1 hGDP (fun i => (hD.1 i).1) (fun i O hO => ((hD.1 i).2 O hO).2.1) C'
  obtain ⟨hAc, hsp⟩ := hB.away_chart hA₀ hs hsR.2.1
  set A := away A₀ s with hAdef
  have hRA : R ∈ spec A := by rw [hsp]; exact ⟨hRA₀, hsR⟩
  have hAA₀ : spec A ⊆ spec A₀ := fun R' h => by rw [hsp] at h; exact h.1
  have hAV : spec A ⊆ V := fun R' h => hA₀V (hAA₀ h)
  have hle : ∀ R₂ ∈ spec A, A ≤ R₂ := fun R₂ h => Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop.le_of_mem_spec h
  have heA : ∀ i, (C'.e i : K) ∈ A := fun i => by
    have h := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences.unitMonomial_mem_of_toricAdicChart T ((hS' (Pi.single i 1)).2 (fun l => by
      by_cases h : l = i <;> simp [Pi.single_apply, h]))
    rwa [unitMonomial_single_one] at h
  have hα : ∀ i, 0 ≤ α i := (hS' α).1 T.αmem
  have hβ : ∀ i, 0 ≤ β i := (hS' β).1 T.βint.1
  have hβ1 : ∀ i, 1 ≤ β i := by
    intro i
    obtain ⟨n, hn⟩ := T.βint.2 (Pi.single i 1) ((hS' _).2 (fun l => by
      by_cases h : l = i <;> simp [Pi.single_apply, h]))
    have h1 := (hS' _).1 hn i
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at h1
    by_contra hc
    have h0 : β i = 0 := by have := hβ i; omega
    rw [h0, mul_zero] at h1; omega
  have hover : ∀ R₁ ∈ spec A, ∃ R₀ ∈ F.X, Dominates R₁ R₀ := fun R₁ h => hOver R₁ (hAV h)
  have h1O : ∀ i, ∀ O ∈ D i, (1 : K) ∈ pullback F.X F.π O := by
    intro i O hO
    obtain ⟨hOX, -, h1⟩ := (hD.1 i).2 O hO
    unfold pullback spanIn
    exact Submodule.subset_span ⟨O, hOX, ⟨le_rfl, subset_rfl⟩, h1⟩
  have hcomp : ∀ i, ∀ O ∈ D i, (∃ R' ∈ spec A, R' ≤ O) → O ∈ spec A := by
    rintro i O hO ⟨R', hR', hR'O⟩
    obtain ⟨hOX, ⟨hval, -, -⟩, -⟩ := (hD.1 i).2 O hO
    exact mem_spec_of_isValuationSubalgebra_of_le F.var hover hOX hval ((hle R' hR').trans hR'O)
  have hαz : ∀ j, α (Fin.natAdd r₁ j) = 0 := by
    intro j
    obtain ⟨k, -, O, hO, hRO, hjO⟩ := hσ2 j
    have hOA := hcomp k O hO ⟨R, hRA, hRO⟩
    exact exponent_eq_zero_of_one_mem_ideal hbd hα hOA (h1O k O hO) (fun i => hle O hOA (heA i)) hjO
  have hαeq : α = Fin.append (fun i => α (Fin.castAdd b i)) 0 := eq_append_of_natAdd_eq_zero α hαz
  have T' : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A C'.Q C'.e α (fun _ => 1) := { T with βint := isInterior_const_one hS' }
  have hbd' : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart (pullback F.X F.π) D A C'.e α (fun _ => 1) := by
    intro R' hR'
    refine ⟨(hbd R' hR').1, ?_⟩
    rw [(hbd R' hR').2]
    have he' : ∀ i, (C'.e i : K) ∈ R' := fun i => hle R' hR' (heA i)
    exact le_antisymm (radicalIn_unitMonomial_subset_of_one_le he' (fun _ => zero_le_one) hβ1) (radicalIn_unitMonomial_subset_of_one_le he' hβ (fun _ => le_rfl))
  have hrad := radicalIn_divisorIdeal_eq_prod F.var S
    (fun i O hO => ⟨((hD.1 i).2 O hO).1, ((hD.1 i).2 O hO).2.1, h1O i O hO⟩)
    (fun R' => Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop.pullback_subset F.var F.idl R') hRA hpt C'
    (fun a => (mem_logCoordinatesPerm_monoid_iff C hS σ a)) hover heA hcs hbd hβ (Fin.natAdd r₁)
    (exists_natAdd_eq_iff (fun i => P (σ i)) hσ1 hσ2)
  refine ⟨A, r₁, b, C'.Q, nonnegOrthant r₁, C'.e, fun i => α (Fin.castAdd b i), fun _ => 1, hAc, hRA, hAV,
    isProdNatOrthant_nonnegOrthant hS', ⟨?_⟩, ?_, hcs, ?_, hcomp, hrad⟩
  · rw [← hαeq, ← const_one_eq_append]; exact T'
  · rw [← hαeq, ← const_one_eq_append]; exact hbd'
  · rw [← hαeq]; exact hαR

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
