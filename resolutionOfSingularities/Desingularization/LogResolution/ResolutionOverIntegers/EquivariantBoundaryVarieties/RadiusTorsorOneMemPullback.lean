import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorDegreeZeroGeneration
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorChart
universe u

theorem radiusTorsorGoodOfOneMemPullbackIdeal_of_chartAxioms (k : Type u) [CommRing k] (hb : ChartAxioms k) (hv : VarietyProperties k) (hm : ModelProperties k) (hnf : NormalizationFinite k) :
    RadiusTorsorGoodOfOneMemPullbackIdeal k := by
  intro K _ _ _ j F W V' N D r hH K' _ _ _ _ T hT hTK R' hR' h1
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  obtain ⟨hMod, hOpen, -, -, hr, -, -, -, -, hND, hMono⟩ := id hH
  have hmv := hm.var hMod
  obtain ⟨A, m₁, m₂, hD, hRA⟩ := id hR'
  obtain ⟨h₁, h₂, -, -⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ A := hb.mem_local.2 (fun R hR => (ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
  have hc := isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTK (T := T)
  obtain ⟨hloc', hnorm', -⟩ := hb.pt ⟨_, hc, hRA⟩
  have hAle : A ≤ comapBase R' := fun a ha => le_of_mem_spec hRA (mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩)
  have hlocd : IsLocalSubalgebra (comapBase (K := K) R') := CubeExtension.isLocalSubalgebra_comapBase hloc'
  obtain ⟨R, ⟨hRA', hRd⟩, -⟩ := hb.centre hlocd hAle
  have hRV : R ∈ V' := hD.2.2.1 hRA'
  have hRW : R ∈ W := hOpen.1 hRV
  have h1d := one_mem_pullback_comapBase_of_one_mem_pullToExtension hb (boundaryIdeal_subset hv F) hloc' h1
  obtain ⟨R₀, hR₀X, hR₀d⟩ := hmv.2.2.1.1 R hRW
  have h1R' : (1 : K) ∈ pullback F.X F.π R := by
    refine one_mem_spanIn_of_dominates hb hlocd hRd ?_ (spanIn_mono le_rfl ?_ h1d)
    · rintro f ⟨R₂, hR₂X, hd₂, hf⟩
      exact hd₂.1 (boundaryIdeal_subset hv F R₂ hR₂X hf)
    · rintro f ⟨R₂, hR₂X, hd₂, hf⟩
      have h := hv.dom_eq F.var hR₂X hR₀X hlocd hd₂ (ToricExtensionRegularity.dominates_trans hRd hR₀d)
      rw [h] at hf
      exact ⟨R₀, hR₀X, hR₀d, hf⟩
  obtain ⟨hRX, h1R⟩ := (hmv.2.2.2.2.2 R).1 ⟨hRW, h1R'⟩
  obtain ⟨hlocR, -, -, hnoeth, -⟩ := hb.pt ⟨A, hD.1, hRA'⟩
  have : IsLocalRing R := hb.loc_iff.1 hlocR
  have : IsNoetherianRing R := hnoeth
  have : IsRegularLocalRing R := ToricExtensionRegularity.isRegularLocalRing_of_logCoordinates hb (F.reg R hRX h1R).some h1R
  obtain ⟨-, -, hqR, hU1⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hRA'
  have hm₁ : IsUnitIn R m₁ := hU1 h1R'
  have hm₂ : IsUnitIn R m₂ := by
    refine ⟨le_of_mem_spec hRA' hD.2.2.2.2.1, h₂, ?_⟩
    have : m₂⁻¹ = m₁ / m₂ * m₁⁻¹ := by field_simp
    rw [this]; exact R.mul_mem hqR hm₁.2.2
  have hupU : ∀ {x : K}, IsUnitIn R x → IsUnitIn R' (algebraMap K K' x) := fun hx =>
    isUnitIn_comapBase_iff.1 ⟨hRd.1 hx.1, hx.2.1, hRd.1 hx.2.2⟩
  have hu := le_of_mem_spec hRA (radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).1
  have hui := le_of_mem_spec hRA (radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).2
  have hq21 : algebraMap K K' (m₂ / m₁) ∈ R' := hRd.1 (by rw [div_eq_mul_inv]; exact R.mul_mem hm₂.1 hm₁.2.2)
  have hTR' : T ∈ R' := mem_of_radiusTorsorUnit_mem hnorm' h₁ h₂ hr hu (hRd.1 hqR)
  have hT0 : T ≠ 0 := ne_zero_of_transcendental hT
  have hTUnit : IsUnitIn R' T := by
    refine ⟨hTR', hT0, ?_⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have ha : algebraMap K K' (m₂ / m₁) ≠ 0 := (map_ne_zero _).2 (div_ne_zero h₂ h₁)
    have : T⁻¹ = T ^ s * ((radiusTorsorUnit m₁ m₂ (s + 1) T)⁻¹ * algebraMap K K' (m₂ / m₁)) := by
      unfold radiusTorsorUnit
      field_simp
      ring
    rw [this]
    exact R'.mul_mem (R'.pow_mem hTR' s) (R'.mul_mem hui hq21)
  have hBc := CubeVariety.isNormalAffineChart_adjoinElement hD.1 hT hTK
  have hBle : adjoinElement A T ≤ R' := ToricExtensionRegularity.adjoinElement_le hAle hTR'
  obtain ⟨Rs, ⟨hRsB, hRsd⟩, -⟩ := hb.centre hloc' hBle
  obtain ⟨-, hRsN, -⟩ := hb.pt ⟨_, hBc, hRsB⟩
  have hBRs : adjoinElement A T ≤ Rs := le_of_mem_spec hRsB
  have hARs : A ≤ comapBase Rs := fun a ha => hBRs (CubeVariety.mapToExtensionField_le_adjoinElement A T (CubeVariety.algebraMap_mem_mapToExtensionField ha))
  have hUs : ∀ {x : K'}, x ∈ Rs → IsUnitIn R' x → IsUnitIn Rs x := fun hx hU => ToricExtensionRegularity.isUnitIn_of_dominates hRsd hx hU
  have hm₁s := hUs (hARs hD.2.2.2.1) (hupU hm₁)
  have hm₂s := hUs (hARs hD.2.2.2.2.1) (hupU hm₂)
  have hTs := hUs (hBRs (CubeVariety.mem_adjoinElement_self A T)) hTUnit
  have hueq : radiusTorsorUnit m₁ m₂ r T = algebraMap K K' m₂ * (algebraMap K K' m₁)⁻¹ * T ^ r := by
    unfold radiusTorsorUnit; rw [map_div₀, div_eq_mul_inv]
  have hus : radiusTorsorUnit m₁ m₂ r T ∈ Rs := by
    rw [hueq]; exact Rs.mul_mem (Rs.mul_mem hm₂s.1 hm₁s.2.2) (Rs.pow_mem hTs.1 r)
  have huis : (radiusTorsorUnit m₁ m₂ r T)⁻¹ ∈ Rs := by
    rw [hueq, mul_inv, mul_inv, inv_inv, ← inv_pow]
    exact Rs.mul_mem (Rs.mul_mem hm₂s.2.2 hm₁s.1) (Rs.pow_mem hTs.2.2 r)
  have hCRs : radiusTorsorChart A m₁ m₂ r T ≤ Rs := radiusTorsorChart_le_of_isIntegrallyClosed hRsN hARs hus huis
  have hR'Rs : R' ≤ Rs := by
    intro x hx
    obtain ⟨a, ha, b, hb', hbU, rfl⟩ := (hb.spec_iff.1 hRA).2.2 x hx
    rw [div_eq_mul_inv]
    exact Rs.mul_mem (hCRs ha) (ToricExtensionRegularity.isUnitIn_of_dominates hRsd (hCRs hb') hbU).2.2
  have hR'eq : R' = Rs := le_antisymm hR'Rs hRsd.1
  have hspecA : R' ∈ spec (adjoinElement A T) := hR'eq ▸ hRsB
  have hAR : A ≤ R := le_of_mem_spec hRA'
  have hRle : adjoinElement R T ≤ R' := ToricExtensionRegularity.adjoinElement_le hRd.1 hTR'
  have hspecR : R' ∈ spec (adjoinElement R T) := hb.mid hspecA
    (ToricExtensionRegularity.adjoinElement_le (hAR.trans (fun a ha => CubeVariety.mapToExtensionField_le_adjoinElement R T (CubeVariety.algebraMap_mem_mapToExtensionField ha))) (CubeVariety.mem_adjoinElement_self R T)) hRle
  have : IsRegularLocalRing R' := ToricExtensionRegularity.isRegularLocalRing_of_adjoinElement_le hb hT hRle hspecR (fun x hx hU => by
    by_contra hn
    exact (hRd.2 ⟨hx, hn⟩).2 (isUnitIn_comapBase_iff.2 hU))
  exact ToricExtensionRegularity.nonempty_logCoordinates_of_isRegularLocalRing hb _ h1

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
