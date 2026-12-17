import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.ExponentProjection
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace ExponentProjection
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {x z : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hz : Desingularization.LogRegularModels.IsUnitIn R z) : Desingularization.LogRegularModels.IsUnitIn R (x * z) :=
  ⟨mul_mem hx.1 hz.1, mul_ne_zero hx.2.1 hz.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hz.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R (1 : K) :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

def unitFace {r : ℕ} (R : Subalgebra k K) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) :
    AddSubmonoid (Fin r → ℤ) where
  carrier := {b | b ∈ Q ∧ Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e b)}
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [FaceProjection.laurentMonomial_add]; exact isUnitIn_mul ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by rw [FaceProjection.laurentMonomial_zero]; exact isUnitIn_one R⟩

theorem exists_sub_of_mem_addSubgroupClosure {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ}
    (ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ))) : ∃ a1 ∈ Q, ∃ a2 ∈ Q, a = a1 - a2 := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, zero_mem _, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨a1, h1, a2, h2, rfl⟩ := hx
    obtain ⟨b1, g1, b2, g2, rfl⟩ := hz
    exact ⟨a1 + b1, add_mem h1 g1, a2 + b2, add_mem h2 g2, by abel⟩
  | neg x _ hx =>
    obtain ⟨a1, h1, a2, h2, rfl⟩ := hx
    exact ⟨a2, h2, a1, h1, by abel⟩
end ExponentProjection

open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExponentProjection in
theorem unitMonomialExponentMemUnitFaceGroup (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) :
    UnitMonomialExponentMemUnitFaceGroup k := by
  intro K _ _ π A r c d e Q y W a₀ hC R hR a ha
  obtain ⟨-, -, -, hgen, ⟨hPA, het⟩, hind, -⟩ := hC
  obtain ⟨p, hp, rfl⟩ := hR
  obtain ⟨a1, ha1, a2, ha2, rfl⟩ :=
    exists_sub_of_mem_addSubgroupClosure (Q := Q) (by rw [hgen]; exact AddSubgroup.mem_top a)
  obtain ⟨α, β, hβ, hab⟩ := (mem_localizationAt_iff hp).1 ha.1
  have hm : laurentMonomial e a1 = laurentMonomial e (a1 - a2) * laurentMonomial e a2 := by
    rw [← FaceProjection.laurentMonomial_add, sub_add_cancel]
  have hrel : (β : K) * laurentMonomial e a1 = (α : K) * laurentMonomial e a2 := by
    rw [hm, hab]; field_simp [coe_ne_zero_of_not_mem hβ]
  obtain ⟨t, htp, h', hh', heq⟩ :=
    exists_mul_eq_of_isEtaleInclusion hPA het (FaceProjection.laurentMonomial_mem_monomialSubalgebra k e Q y W ha1) (FaceProjection.laurentMonomial_mem_monomialSubalgebra k e Q y W ha2)
      α.2 β.2 hβ hrel
  have hproj : FaceProjection.faceProjection hind (unitFace (Desingularization.LogRegularModels.localizationAt A p) e Q) (t : K) ≠ 0 := by
    intro h0
    have hs := FaceProjection.sub_faceProjection_mem_map_span_nonFaceMonomials hind (F := unitFace (Desingularization.LogRegularModels.localizationAt A p) e Q)
      (FaceProjection.mem_span_monomialFamily_of_mem k e Q y W t.2)
    rw [h0, sub_zero] at hs
    obtain ⟨z, hz, hzt⟩ := Submodule.mem_map.1 hs
    have hzt' : z = t := Subtype.ext hzt
    subst hzt'
    apply htp
    have hle : Ideal.span (FaceProjection.nonFaceMonomials k e Q y W (unitFace (Desingularization.LogRegularModels.localizationAt A p) e Q)) ≤
        p.comap (Subalgebra.inclusion hPA).toRingHom := by
      rw [Ideal.span_le]
      rintro x ⟨b, hbQ, hbF, hx⟩
      show Subalgebra.inclusion hPA x ∈ p
      by_contra hn
      apply hbF
      refine ⟨hbQ, ?_⟩
      rw [← hx]
      exact isUnitIn_localizationAt hn
    exact hle hz
  obtain ⟨b, hbF, hbQ⟩ :=
    ExponentProjection.exists_mem_face_add_sub_mem_of_mul_laurentMonomial_eq hind (unitFace (Desingularization.LogRegularModels.localizationAt A p) e Q) ha1 ha2 t.2 hh' hproj heq
  have hcF : b + a1 - a2 ∈ unitFace (Desingularization.LogRegularModels.localizationAt A p) e Q := by
    refine ⟨hbQ, ?_⟩
    rw [show b + a1 - a2 = b + (a1 - a2) by abel, FaceProjection.laurentMonomial_add]
    exact isUnitIn_mul hbF.2 ha
  rw [show a1 - a2 = (b + a1 - a2) - b by abel]
  exact sub_mem (AddSubgroup.subset_closure hcF) (AddSubgroup.subset_closure hbF)
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
