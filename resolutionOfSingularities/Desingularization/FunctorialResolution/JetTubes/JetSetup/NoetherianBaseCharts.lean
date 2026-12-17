import Desingularization.FunctorialResolution.JetTubes.JetSetup.NoetherianChartRings
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

namespace Dilatations

theorem fg_dilatation {R : Type u} [CommRing R] [IsNoetherianRing R] (T : R) (W : Ideal R) (n : ℕ) :
    (dilatation T W n).FG := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian W : W.FG)
  refine ⟨s.image (fun w => algebraMap R (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n),
    le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    refine Algebra.subset_adjoin ⟨w, ?_, rfl⟩
    rw [← hs]
    exact Ideal.subset_span hw
  · unfold dilatation
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨w, hw, rfl⟩
    rw [← hs] at hw
    have hw' : w ∈ Submodule.span R (s : Set R) := hw
    clear hw
    induction hw' using Submodule.span_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | zero =>
      rw [map_zero, zero_mul]
      exact Subalgebra.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, add_mul]
      exact Subalgebra.add_mem _ hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) hx

end Dilatations

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]

theorem baseChartRing_isNoetherian (S : JetSetup k A K Q q m) : S.IsNoetherianChartRings := by
  intro h
  have : Algebra.FiniteType (S.LocalizedParameterRing h) (S.chartDilatation h) :=
    (Subalgebra.fg_iff_finiteType _).1 (Dilatations.fg_dilatation _ _ _)
  have : IsNoetherianRing (S.chartDilatation h) :=
    Algebra.FiniteType.isNoetherianRing (S.LocalizedParameterRing h) _
  show IsNoetherianRing (MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h))
  infer_instance

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
