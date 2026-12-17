import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CoefficientResidueLift
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm Polynomial
universe u

variable {Λ : Type u} [CommRing Λ]

section
variable {D : DivisorData Λ} (P : DivisorPoint D) {wH : LocalSeminorm Λ D.H.K} {w'' : LocalSeminorm Λ (D.XT.KT D.j)} {w' : LocalSeminorm Λ (D.XT.KT (D.j + 1))}
  (hov : PointOverResidue D.xm.η D.xm.ρ wH w'') (hres : w'.RestrictsTo w'') (hTu : IsUnitIn w'.R (D.XT.T D.j))

include hres hTu in
lemma fiberResidueMap_mem_point {x : D.Hp.K} (hx : x ∈ P.ξ) (hxR : x ∈ liftSupport w' hov) : P.fiberResidueMap ⟨x, hx⟩ ∈ w'.R := by
  obtain ⟨A, Q, hQ, he⟩ := hxR
  rw [fiberResidueMap_of_eq_div P hov hx hQ he, div_eq_mul_inv]
  exact mul_mem (evalMap_mem_point hov.1 hov hres hTu A) hQ.2.2

include hres hTu in
lemma isUnitIn_liftedRing_iff {x : D.Hp.K} (hx : x ∈ P.ξ) (hxR : x ∈ liftSupport w' hov) :
    IsUnitIn (liftSupport w' hov) x ↔ IsUnitIn w'.R (P.fiberResidueMap ⟨x, hx⟩) := by
  constructor
  · intro hu
    have hxi : x⁻¹ ∈ P.ξ := liftedRing_le_fiberPoint P hov hu.2.2
    have h1 := fiberResidueMap_mem_point P hov hres hTu hxi hu.2.2
    have e : (⟨x, hx⟩ : P.ξ) * ⟨x⁻¹, hxi⟩ = 1 :=
      Subtype.ext (by show x * x⁻¹ = 1; exact mul_inv_cancel₀ hu.2.1)
    have h2 := congrArg P.fiberResidueMap e
    rw [map_mul, map_one] at h2
    refine ⟨fiberResidueMap_mem_point P hov hres hTu hx hxR, left_ne_zero_of_mul_eq_one h2, ?_⟩
    rw [eq_inv_of_mul_eq_one_right h2] at h1
    exact h1
  · intro hu
    obtain ⟨A, Q, hQ, he⟩ := hxR
    rw [fiberResidueMap_of_eq_div P hov hx hQ he] at hu
    have hA : IsUnitIn w'.R (residueEval hov.1 A) := by
      have e : residueEval hov.1 A = residueEval hov.1 A / residueEval hov.1 Q * residueEval hov.1 Q := by
        rw [div_mul_cancel₀ _ hQ.2.1]
      rw [e]
      exact isUnitIn_mul hu hQ
    subst he
    exact ⟨⟨A, Q, hQ, rfl⟩, div_ne_zero (evalAtT_ne_zero D.isRadiusTorsorFrame.1 hA) (evalAtT_ne_zero D.isRadiusTorsorFrame.1 hQ),
      ⟨Q, A, hA, by rw [inv_div]⟩⟩

open Classical in
noncomputable def liftSeminorm : LocalSeminorm Λ D.Hp.K where
  R := liftSupport w' hov
  v x := if h : x ∈ P.ξ ∧ x ∈ liftSupport w' hov then w'.v (P.fiberResidueMap ⟨x, h.1⟩) else 0
  junk x hx := dif_neg (fun h => hx h.2)
  nonneg x := by split_ifs; exacts [w'.nonneg _, le_rfl]
  one := by
    rw [dif_pos ⟨one_mem _, one_mem _⟩]
    have : (⟨1, one_mem _⟩ : P.ξ) = 1 := rfl
    rw [this, map_one, w'.one]
  mul x hx y hy := by
    have hxξ := liftedRing_le_fiberPoint P hov hx
    have hyξ := liftedRing_le_fiberPoint P hov hy
    rw [dif_pos ⟨mul_mem hxξ hyξ, mul_mem hx hy⟩, dif_pos ⟨hxξ, hx⟩, dif_pos ⟨hyξ, hy⟩]
    have : (⟨x * y, mul_mem hxξ hyξ⟩ : P.ξ) = ⟨x, hxξ⟩ * ⟨y, hyξ⟩ := rfl
    rw [this, map_mul]
    exact w'.mul _ (fiberResidueMap_mem_point P hov hres hTu hxξ hx) _ (fiberResidueMap_mem_point P hov hres hTu hyξ hy)
  add x hx y hy := by
    have hxξ := liftedRing_le_fiberPoint P hov hx
    have hyξ := liftedRing_le_fiberPoint P hov hy
    rw [dif_pos ⟨add_mem hxξ hyξ, add_mem hx hy⟩, dif_pos ⟨hxξ, hx⟩, dif_pos ⟨hyξ, hy⟩]
    have : (⟨x + y, add_mem hxξ hyξ⟩ : P.ξ) = ⟨x, hxξ⟩ + ⟨y, hyξ⟩ := rfl
    rw [this, map_add]
    exact w'.add _ (fiberResidueMap_mem_point P hov hres hTu hxξ hx) _ (fiberResidueMap_mem_point P hov hres hTu hyξ hy)
  triv c := by
    have h1 : algebraMap Λ D.Hp.K c ∈ P.ξ := Subalgebra.algebraMap_mem _ c
    have h2 : algebraMap Λ D.Hp.K c ∈ liftSupport w' hov := Subalgebra.algebraMap_mem _ c
    rw [dif_pos ⟨h1, h2⟩]
    have : (⟨algebraMap Λ D.Hp.K c, h1⟩ : P.ξ) = algebraMap Λ P.ξ c := rfl
    rw [this, AlgHom.commutes]
    exact w'.triv c
  supp x hx := by
    have hxξ := liftedRing_le_fiberPoint P hov hx
    rw [dif_pos ⟨hxξ, hx⟩, w'.supp _ (fiberResidueMap_mem_point P hov hres hTu hxξ hx),
      isUnitIn_liftedRing_iff P hov hres hTu hxξ hx]

lemma liftedSeminorm_point : (liftSeminorm P hov hres hTu).R = liftSupport w' hov := rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
