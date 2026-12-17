import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartGrading
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GaussPointRingChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace RadiusTorsorCentering

section
variable {Λ : Type u} [CommRing Λ]

open Classical in
noncomputable def trivialSeminorm (K : Type u) [Field K] [Algebra Λ K] : LocalSeminorm Λ K where
  R := ⊤
  v := fun x => if x = 0 then 0 else 1
  junk := fun _ hx => absurd Algebra.mem_top hx
  nonneg := fun x => by split_ifs <;> norm_num
  one := by simp
  mul := fun x _ y _ => by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  add := fun x _ y _ => by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;> simp [hx, hy, hxy]
  triv := fun c => by split_ifs <;> norm_num
  supp := fun x _ => by
    simp only [IsUnitIn, Algebra.mem_top, true_and, and_true]
    split_ifs with hx <;> simp [hx]

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂]
  [FaithfulSMul Λ K₂] [Algebra K K₂] [IsScalarTower Λ K K₂]

theorem exists_isCentredAt_spec_radiusTorsorChart (hp : ValuativePointProperties Λ) {r₀ : ℕ} {T : K₂} {w : LocalSeminorm Λ K} {w₂ : LocalSeminorm Λ K₂} (hres : w₂.RestrictsTo w)
    (hvT : w₂.v T ^ r₀ = Real.exp (-1)) (hTUnit : IsUnitIn w₂.R T) (hnorm : ∀ x : K₂, IsIntegral w₂.R x → x ∈ w₂.R)
    {A R : Subalgebra Λ K} {m₁ m₂ : K} (hAR : A ≤ R) (hm₁A : m₁ ∈ A) (hm₂R : IsUnitIn R m₂) (hwc : w.IsCentredAt R)
    (hvm₁ : w.v m₁ = Real.exp (-1)) :
    ∃ R' ∈ spec (radiusTorsorChart A m₁ m₂ r₀ T), w₂.IsCentredAt R' := by
  have _hres0 : (id w₂).RestrictsTo w := by
    simp only [id_eq]
    exact hres
  have hdw : comapBase (K := K) w₂.R = w.R := hres.1.symm
  have hm₁w : IsUnitIn w.R m₁ := by
    have hmem : m₁ ∈ w.R := hwc.1 (hAR hm₁A)
    by_contra h
    have h0 := (w.supp m₁ hmem).2 h
    rw [hvm₁] at h0
    exact (Real.exp_pos _).ne' h0
  have hm₂w : IsUnitIn w.R m₂ := LaurentAdjoin.isUnitIn_of_le hwc.1 hm₂R
  have up : ∀ {x : K}, IsUnitIn w.R x → IsUnitIn w₂.R (algebraMap K K₂ x) := fun h => RadiusTorsor.isUnitIn_comapBase_iff.1 (hdw ▸ h)
  have hm21 : IsUnitIn w.R (m₂ / m₁) := by
    rw [div_eq_mul_inv]
    exact TorsorChart.isUnitIn_mul hm₂w (TorsorChart.isUnitIn_inv hm₁w)
  have huU : IsUnitIn w₂.R (radiusTorsorUnit m₁ m₂ r₀ T) := by
    unfold radiusTorsorUnit
    exact TorsorChart.isUnitIn_mul (up hm21) ⟨w₂.R.pow_mem hTUnit.1 _, pow_ne_zero _ hTUnit.2.1,
      by rw [← inv_pow]; exact w₂.R.pow_mem hTUnit.2.2 _⟩
  have hvu : w₂.v (radiusTorsorUnit m₁ m₂ r₀ T) = 1 := by
    unfold radiusTorsorUnit
    rw [w₂.mul _ (up hm21).1 _ (w₂.R.pow_mem hTUnit.1 _), RadiusTorsor.toFun_pow w₂ hTUnit.1, hvT, ← hres.2,
      div_eq_mul_inv, w.mul _ hm₂w.1 _ hm₁w.2.2, TorsorChart.toFun_inv_of_isUnitIn w hm₁w, hvm₁,
      TorsorChart.toFun_eq_one_of_isCentredAt_of_isUnitIn hwc hm₂R]
    field_simp
  have hAw₂ : A ≤ comapBase (K := K) w₂.R := by
    rw [hdw]
    exact hAR.trans hwc.1
  have hCle : radiusTorsorChart A m₁ m₂ r₀ T ≤ w₂.R := RadiusTorsorChart.radiusTorsorChart_le_of_isIntegrallyClosed hnorm hAw₂ huU.1 huU.2.2
  have hgen : Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) A : Subalgebra Λ K₂) : Set K₂) ∪
      {algebraMap K K₂ (m₂ / m₁) * T ^ r₀, (algebraMap K K₂ (m₂ / m₁) * T ^ r₀)⁻¹}) ≤ RadiusTorsor.valuationSubalgebra w₂ := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨hAw₂ ha, ?_⟩
      show w₂.v (algebraMap K K₂ a) ≤ 1
      rw [← hres.2]
      exact (hwc.2 a (hAR ha)).1
    · rintro x hx
      rcases hx with rfl | hx
      · exact ⟨huU.1, hvu.le⟩
      · rw [Set.mem_singleton_iff.1 hx]
        refine ⟨huU.2.2, ?_⟩
        show w₂.v (radiusTorsorUnit m₁ m₂ r₀ T)⁻¹ ≤ 1
        rw [TorsorChart.toFun_inv_of_isUnitIn w₂ huU, hvu, inv_one]
  have hCow := RadiusTorsor.normalization_le_valuationSubalgebra w₂ (hgen.trans (fun x hx => hx.1)) (fun c hc => (hgen hc).2) hnorm
  exact hp.cen_ex hCle (fun f hf => (hCow hf).2)

end

end RadiusTorsorCentering
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
