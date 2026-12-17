import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k : Type u} [CommRing k]

theorem mem_tube_radiusTorsorOfIdeals_iff (hb : ChartAxioms k) (hv : VarietyProperties k) (hm : ModelProperties k) (hp : ValuativePointProperties k) (hch : RadiusTorsorChartsCover k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K}
    {N D : IdealSheaf k K} {r : ℕ} (hH : RadiusTorsorHypotheses F W V' N D r) {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K']
    [IsScalarTower k K K'] {T : K'} (hT : Transcendental K T) (hTK : IntermediateField.adjoin K {T} = ⊤)
    (F' : EquivariantBoundaryVariety k K' (j + 1)) (hX : F'.X = radiusTorsorOfIdeals F.G V' N D r T)
    (hπ : ∀ R' ∈ F'.X, F'.π R' = pullToExtension V' (pullback F.X F.π) R')
    (hov' : ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T, IsLocalSubalgebra R' ∧ (∀ x : K', IsIntegral R' x → x ∈ R') ∧
      ∀ A m₁ m₂, IsRadiusTorsorChartData F.G V' N D A m₁ m₂ → R' ∈ spec (radiusTorsorChart A m₁ m₂ r T) → comapBase R' ∈ spec A)
    (w' : LocalSeminorm k K') :
    w' ∈ F'.tube F'.X ↔ w'.R ∈ F'.X ∧ ∃ w : LocalSeminorm k K, w'.RestrictsTo w ∧ w ∈ F.tube V' ∧
      w'.v T ^ r * idealNorm V' D w = idealNorm V' N w := by
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  obtain ⟨hMod, hOpen, -, -, hr, -, -, -, -, hND, hMono⟩ := id hH
  have hWvar := (hm.var hMod).1
  have hU := (hm.var hMod).2.2.2.2.2
  have hT0 := ne_zero_of_transcendental hT
  constructor
  · rintro ⟨hR, h1, R', hR'X, hc⟩
    have hRt : w'.R ∈ radiusTorsorOfIdeals F.G V' N D r T := hX ▸ hR
    have hR't : R' ∈ radiusTorsorOfIdeals F.G V' N D r T := hX ▸ hR'X
    obtain ⟨hloc, hnorm, -⟩ := hov' w'.R hRt
    obtain ⟨A, m₁, m₂, hD, hR'A⟩ := id hR't
    have hR0 : comapBase R' ∈ spec A := (hov' R' hR't).2.2 A m₁ m₂ hD hR'A
    rw [hπ _ hR] at h1
    have h1d : (1 : K) ∈ pullback F.X F.π (comapBase w'.R) := one_mem_pullback_comapBase_of_one_mem_pullToExtension hb (boundaryIdeal_subset hv F) hloc h1
    have hR1V : comapBase w'.R ∈ V' := by
      obtain ⟨A2, n₁, n₂, hD2, hA2⟩ := id hRt
      exact hD2.2.2.1 ((hov' w'.R hRt).2.2 A2 n₁ n₂ hD2 hA2)
    have hR1X := (hU (comapBase w'.R)).1 ⟨hOpen.1 hR1V, h1d⟩
    have hcd := isCentredAt_restrict_comapBase (K := K) hc
    have hR0V : comapBase R' ∈ V' := hD.2.2.1 hR0
    have hR1A : comapBase w'.R ∈ spec A := hv.chart_mem hWvar (hD.2.2.1.trans hOpen.1) (hOpen.1 hR1V)
      ((le_of_mem_spec hR0).trans hcd.1)
    obtain ⟨h₁, h₂, hq, hunit⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR1A
    have hm₁ := hunit h1d
    have hm₂ : m₂ ∈ comapBase w'.R := le_of_mem_spec hR1A hD.2.2.2.2.1
    have huR' : IsUnitIn R' (radiusTorsorUnit m₁ m₂ r T) := ⟨le_of_mem_spec hR'A (radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).1,
      radiusTorsorUnit_ne_zero h₁ h₂ hT0, le_of_mem_spec hR'A (radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).2⟩
    have hv1 : w'.v (radiusTorsorUnit m₁ m₂ r T) = 1 := toFun_eq_one_of_isUnitIn w' hc huR'
    have hTR : T ∈ w'.R := mem_of_radiusTorsorUnit_mem hnorm h₁ h₂ hr (hc.1 huR'.1) hq
    refine ⟨hR, restrict w', restrictsTo_restrict w', ⟨hR1X.1, hR1X.2, comapBase R', hR0V, hcd⟩, ?_⟩
    rw [idealNorm_eq_toFun_of_spanIn_eq hp hWvar hOpen.1 hR0V hcd (le_of_mem_spec hR0 hD.2.2.2.2.1) (hD.2.2.2.2.2.2.2 _ hR0).2,
      idealNorm_eq_toFun_of_spanIn_eq hp hWvar hOpen.1 hR0V hcd (le_of_mem_spec hR0 hD.2.2.2.1) (hD.2.2.2.2.2.2.2 _ hR0).1]
    exact (toFun_radiusTorsorUnit_eq_one_iff w' hm₁ hm₂ hTR).1 hv1
  · rintro ⟨hR, w, hres, ⟨hwX, hw1, R0, hR0V, hc⟩, heq⟩
    have hRt : w'.R ∈ radiusTorsorOfIdeals F.G V' N D r T := hX ▸ hR
    obtain ⟨hloc, hnorm, -⟩ := hov' w'.R hRt
    obtain ⟨A2, n₁, n₂, hD2, hA2⟩ := id hRt
    have hR1A2 : comapBase w'.R ∈ spec A2 := (hov' w'.R hRt).2.2 A2 n₁ n₂ hD2 hA2
    have hR1V : comapBase w'.R ∈ V' := hD2.2.2.1 hR1A2
    have hwR : w.R = comapBase w'.R := hres.1
    have h1d : (1 : K) ∈ pullback F.X F.π (comapBase w'.R) := by
      rw [← hwR]; exact Submodule.subset_span ⟨w.R, hwX, dominates_refl _, hw1⟩
    obtain ⟨A, m₁, m₂, hD, hR0A⟩ := hch K j F W V' N D r hH R0 hR0V
    have hR0R1 : R0 ≤ comapBase w'.R := hwR ▸ hc.1
    have hR1A : comapBase w'.R ∈ spec A := hv.chart_mem hWvar (hD.2.2.1.trans hOpen.1) (hOpen.1 hR1V)
      ((le_of_mem_spec hR0A).trans hR0R1)
    obtain ⟨h₁, h₂, hq, hunit⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR1A
    obtain ⟨g₁, g₂, -, -⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD2 hR1A2
    have hm₁ := hunit h1d
    have hm₂ : m₂ ∈ comapBase w'.R := le_of_mem_spec hR1A hD.2.2.2.2.1
    have hgen := hD.2.2.2.2.2.2.2 _ hR1A
    have hgen2 := hD2.2.2.2.2.2.2.2 _ hR1A2
    have q1 : m₂ / n₂ ∈ comapBase w'.R := div_mem_of_mem_spanIn g₂ (by rw [← hgen2.2, hgen.2]; exact mem_spanIn_self _ _)
    have q2 : n₁ / m₁ ∈ comapBase w'.R := div_mem_of_mem_spanIn h₁ (by rw [← hgen.1, hgen2.1]; exact mem_spanIn_self _ _)
    have q3 : n₂ / m₂ ∈ comapBase w'.R := div_mem_of_mem_spanIn h₂ (by rw [← hgen.2, hgen2.2]; exact mem_spanIn_self _ _)
    have q4 : m₁ / n₁ ∈ comapBase w'.R := div_mem_of_mem_spanIn g₁ (by rw [← hgen2.1, hgen.1]; exact mem_spanIn_self _ _)
    have hqU : IsUnitIn (comapBase w'.R) (m₂ / n₂ * (n₁ / m₁)) := by
      refine ⟨mul_mem q1 q2, mul_ne_zero (div_ne_zero h₂ g₂) (div_ne_zero g₁ h₁), ?_⟩
      rw [mul_inv, inv_div, inv_div]; exact mul_mem q3 q4
    have hun : IsUnitIn w'.R (radiusTorsorUnit n₁ n₂ r T) := ⟨le_of_mem_spec hA2 (radiusTorsorUnit_mem_and_inv_mem_chart A2 n₁ n₂ r T).1,
      radiusTorsorUnit_ne_zero g₁ g₂ hT0, le_of_mem_spec hA2 (radiusTorsorUnit_mem_and_inv_mem_chart A2 n₁ n₂ r T).2⟩
    have hqU' := isUnitIn_comapBase_iff.1 hqU
    have hu : IsUnitIn w'.R (radiusTorsorUnit m₁ m₂ r T) := by
      rw [radiusTorsorUnit_eq_mul_algebraMap g₁ g₂ h₁]
      exact ⟨mul_mem hun.1 hqU'.1, mul_ne_zero hun.2.1 hqU'.2.1, by rw [mul_inv]; exact mul_mem hun.2.2 hqU'.2.2⟩
    have hTR : T ∈ w'.R := mem_of_radiusTorsorUnit_mem hnorm h₁ h₂ hr hu.1 hq
    have hv1 : w'.v (radiusTorsorUnit m₁ m₂ r T) = 1 := by
      refine (toFun_radiusTorsorUnit_eq_one_iff w' hm₁ hm₂ hTR).2 ?_
      rw [idealNorm_eq_toFun_of_spanIn_eq hp hWvar hOpen.1 hR0V hc (le_of_mem_spec hR0A hD.2.2.2.2.1) (hD.2.2.2.2.2.2.2 _ hR0A).2,
        idealNorm_eq_toFun_of_spanIn_eq hp hWvar hOpen.1 hR0V hc (le_of_mem_spec hR0A hD.2.2.2.1) (hD.2.2.2.2.2.2.2 _ hR0A).1,
        hres.2 m₂, hres.2 m₁] at heq
      exact heq
    have hvinv : w'.v (radiusTorsorUnit m₁ m₂ r T)⁻¹ = 1 := by
      have h := w'.mul _ hu.1 _ hu.2.2
      rw [mul_inv_cancel₀ hu.2.1, w'.one, hv1, one_mul] at h
      exact h.symm
    have hC : Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
        {radiusTorsorUnit m₁ m₂ r T, (radiusTorsorUnit m₁ m₂ r T)⁻¹}) ≤ valuationSubalgebra w' := by
      apply Algebra.adjoin_le
      rintro x (⟨a, ha, rfl⟩ | hx | hx)
      · have haR0 : a ∈ R0 := le_of_mem_spec hR0A ha
        refine ⟨hR0R1 haR0, ?_⟩
        have := (hc.2 a haR0).1
        rw [hres.2] at this
        exact this
      · rw [Set.mem_singleton_iff.1 hx]; exact ⟨hu.1, hv1.le⟩
      · rw [Set.mem_singleton_iff.1 hx]; exact ⟨hu.2.2, hvinv.le⟩
    have hB := normalization_le_valuationSubalgebra w' (fun x hx => (hC hx).1) (fun c hc' => (hC hc').2) hnorm
    obtain ⟨R', hR'B, hcen⟩ := hp.cen_ex (A := radiusTorsorChart A m₁ m₂ r T) (fun x hx => (hB hx).1)
      (fun f hf => (hB hf).2)
    refine ⟨hR, ?_, R', hX ▸ ⟨A, m₁, m₂, hD, hR'B⟩, hcen⟩
    rw [hπ _ hR]
    exact Submodule.subset_span ⟨1, ⟨comapBase w'.R, hR1V, dominates_refl _, h1d⟩, map_one _⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
