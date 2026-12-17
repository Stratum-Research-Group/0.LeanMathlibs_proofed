import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryMonoidDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialZpow
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SimplicialCriterion

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_subset_nonUnitsIn_of_one_not_mem {O : Subalgebra k K} {S : Set K} (hS : spanIn O S ⊆ O) (h1 : (1 : K) ∉ spanIn O S) :
    spanIn O S ⊆ nonUnitsIn O := by
  intro x hx
  refine ⟨hS hx, fun hu => h1 ?_⟩
  have e : (1 : K) = (⟨x⁻¹, hu.2.2⟩ : O) • x := by
    rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ hu.2.1).symm
  rw [e]
  exact Submodule.smul_mem (Submodule.span O S) _ hx

theorem spanIn_subset_nonUnitsIn_of_isLocalSubalgebra {O : Subalgebra k K} (hO : IsLocalSubalgebra O) {S : Set K} (hS : S ⊆ nonUnitsIn O) :
    spanIn O S ⊆ nonUnitsIn O := by
  intro x hx
  rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.spanIn_nonUnitsIn_eq hO]
  exact Submodule.span_mono hS hx

theorem radicalIn_subset_nonUnitsIn {O : Subalgebra k K} {m : K} (hm : m ∈ nonUnitsIn O) : radicalIn O {m} ⊆ nonUnitsIn O := by
  rintro x ⟨hxO, n, hn⟩
  refine ⟨hxO, fun hu => hm.2 ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  rw [Subalgebra.smul_def, smul_eq_mul] at ha
  have hxn : x ^ n ≠ 0 := pow_ne_zero _ hu.2.1
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at ha; exact hxn ha.symm
  have ha0 : (a : K) ≠ 0 := by rintro h; rw [h, zero_mul] at ha; exact hxn ha.symm
  refine ⟨hm.1, hm0, ?_⟩
  have e : m⁻¹ = (a : K) * (x⁻¹) ^ n := by
    rw [inv_pow, ← ha]; field_simp
  rw [e]; exact O.mul_mem a.2 (O.pow_mem hu.2.2 n)

theorem mul_mem_nonUnitsIn {O : Subalgebra k K} {a b : K} (ha : a ∈ nonUnitsIn O) (hb : b ∈ O) : a * b ∈ nonUnitsIn O := by
  refine ⟨O.mul_mem ha.1 hb, fun hu => ha.2 ⟨ha.1, fun h => hu.2.1 (by rw [h, zero_mul]), ?_⟩⟩
  have hb0 : b ≠ 0 := fun h => hu.2.1 (by rw [h, mul_zero])
  have e : a⁻¹ = b * (a * b)⁻¹ := by
    have ha0 : a ≠ 0 := fun h => hu.2.1 (by rw [h, zero_mul])
    field_simp
  rw [e]; exact O.mul_mem hb hu.2.2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SimplicialCriterion

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SimplicialCriterion

theorem boundaryMonoidSubsetOfDominates_of_cohenPowerSeriesBase (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : BoundaryMonoidSubsetOfDominates.{u} p := by
  intro K _ _ _ F nD D V J hG hGW hJ hJc R hRV R' hR'W hd m hm
  classical
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hV : IsNormalVariety V := hG.2.2.1
  have hW : IsNormalVariety (normalizedBlowup V J) := hGW.2.2.1
  have hπV := BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors hG
  have hπW := BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors hGW
  have hover : LiesOver (normalizedBlowup V J) V := (hN.var hV hJ).2.1.1
  have hVX : LiesOver V F.X := hG.2.2.2.1
  refine ⟨hd.1 hm.1, hm.2.1, fun f hf => ?_⟩
  have hfR' : f ∈ R' := apply_subset_of_isCoherentIdeal hI hW hπW hR'W hf
  apply MonoidAdjoinDifferences.mem_radicalIn_singleton_of_forall_mem_spec hfR' (hd.1 hm.1)
  intro O hO hmO
  obtain ⟨A, -, hR'A, hAW⟩ := VarietyProperties.exists_chart_mem_spec_subset hW hR'W
  have hOW : O ∈ normalizedBlowup V J := hAW (hB.trans hR'A hO)
  have hR'O : R' ≤ O := ((hB.spec_iff.1 hO).2).1
  have hfO : f ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D O := by
    rw [hI.gen hW hπW hR'W hOW hR'O]; exact Submodule.subset_span hf
  have hOloc : IsLocalSubalgebra O := VarietyProperties.isLocalSubalgebra_of_mem hB hW hOW
  suffices hsuff : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D O ⊆ nonUnitsIn O from hsuff hfO
  by_cases h1 : (1 : K) ∈ pullback F.X F.π O
  · obtain ⟨R₀, hR₀V, hdO⟩ := hover O hOW
    obtain ⟨R₁, hR₁X, hd₀⟩ := hVX R₀ hR₀V
    have hR₀loc : IsLocalSubalgebra R₀ := VarietyProperties.isLocalSubalgebra_of_mem hB hV hR₀V
    have e0 : pullback F.X F.π R₀ = spanIn R₀ (F.π R₁) := hI.pull_at F.var hR₁X hR₀loc hd₀
    have eO : pullback F.X F.π O = spanIn O (F.π R₁) := hI.pull_at F.var hR₁X hOloc (VarietyProperties.dominates_trans hdO hd₀)
    have h10 : (1 : K) ∈ pullback F.X F.π R₀ := by
      by_contra h10
      have hs0 : spanIn R₀ (F.π R₁) ⊆ R₀ := e0 ▸ apply_subset_of_isCoherentIdeal hI hV (BoundaryIdealCoherence.isCoherentIdeal_pullback_boundaryIdeal hG) hR₀V
      rw [e0] at h10
      have hsub : F.π R₁ ⊆ nonUnitsIn O := fun x hx =>
        hdO.2 (spanIn_subset_nonUnitsIn_of_one_not_mem hs0 h10 (Submodule.subset_span hx))
      rw [eO] at h1
      exact (spanIn_subset_nonUnitsIn_of_isLocalSubalgebra hOloc hsub h1).2 ⟨O.one_mem, one_ne_zero, by rw [inv_one]; exact O.one_mem⟩
    have hat := hI.at_pt (isOpenSubspace_self hV) hJ hR₀V
    have hJ1 : (1 : K) ∈ J R₀ := by
      obtain ⟨-, n, hn⟩ := hJc R₀ hR₀V h10
      rw [one_pow, hat.2.1] at hn; exact hn
    have hR₀W : R₀ ∈ normalizedBlowup V J := (hN.of_princ hV hJ hR₀V).2 ⟨1, by rw [← hat.2.1]; exact spanIn_eq_spanIn_one_of_one_mem hJ1 hat.1⟩
    have hOR₀ : R₀ = O := hVr.dom_eq hW hR₀W hOW hOloc hdO (VarietyProperties.dominates_refl O)
    subst hOR₀
    have hmO' := boundaryMonoid_subset_of_le hI hV hπV hRV hR₀V (hd.1.trans hR'O) hm
    exact hmO'.2.2.trans (radicalIn_subset_nonUnitsIn hmO)
  · have hpO : pullback F.X F.π O ⊆ nonUnitsIn O :=
      spanIn_subset_nonUnitsIn_of_one_not_mem (apply_subset_of_isCoherentIdeal hI hW (BoundaryIdealCoherence.isCoherentIdeal_pullback_boundaryIdeal hGW) hOW) h1
    apply spanIn_subset_nonUnitsIn_of_isLocalSubalgebra hOloc
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact mul_mem_nonUnitsIn (hpO ha) hb.1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
