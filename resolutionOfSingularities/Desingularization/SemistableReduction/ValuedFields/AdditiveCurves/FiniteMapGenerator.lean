import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SpectralNormIntegral
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm

theorem finite_map (C B K N' : Type u) [Field C] [Field B] [Field K] [CommRing N'] [Algebra C B]
    [Algebra C K] [Algebra B K] [IsScalarTower C B K] [Algebra C N'] [FiniteDimensional B K] :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N')).toRingHom.Finite := by
  classical
  let f := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N')).toRingHom
  letI := f.toAlgebra
  show Module.Finite (B ⊗[C] N') (K ⊗[C] N')
  let e := Module.finBasis B K
  refine ⟨⟨Finset.univ.image (fun i => e i ⊗ₜ[C] (1 : N')), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul k n =>
    have hk := e.sum_repr k
    rw [← hk, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi : (e.repr k i • e i) ⊗ₜ[C] n =
        ((e.repr k i ⊗ₜ[C] n : B ⊗[C] N') • (e i ⊗ₜ[C] (1 : N'))) := by
      show _ = f (e.repr k i ⊗ₜ[C] n) * (e i ⊗ₜ[C] (1 : N'))
      simp [f, Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def]
    rw [hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | add a b ha hb => exact add_mem ha hb

section
variable {C M N' : Type u} [NormedField C] [IsUltrametricDist C] [NormedField M] [IsUltrametricDist M]
  [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C M] [NormedAlgebra C N']

theorem exists_representation (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete C) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : C, ‖a‖ = r)
    (z : M ⊗[C] N') : ∃ (d : ℕ) (m : Fin d → M) (c : Fin d → N'),
      Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.IsOrthogonal (P := C) c ∧ z = ∑ r, m r ⊗ₜ[C] c r := by
  obtain ⟨d, c, m, hc, h⟩ := Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.exists_orthogonal_representation (P := C) (E := N') (N := M)
    (fun x => norm_algebraMap' N' x) (fun x => norm_algebraMap' M x) hsph hon
    (TensorProduct.comm C M N' z)
  refine ⟨d, m, c, hc, ?_⟩
  have hz : z = TensorProduct.comm C N' M (TensorProduct.comm C M N' z) := by simp
  rw [hz, h, map_sum]
  simp [TensorProduct.comm_tmul]

theorem exists_generator (hT : Desingularization.SemistableReduction.RegularModels.HullDynamics.tensorMul.{u}) (hac : IsAlgClosed C) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete C)
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : C, ‖a‖ = r) :
    ∃ τ ∈ specPair C M N', ∀ (d : ℕ) (m : Fin d → M) (c : Fin d → N'),
      Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.IsOrthogonal (P := C) c → ∀ r, ‖m r‖ ≤ τ (∑ r', m r' ⊗ₜ[C] c r') := by
  obtain ⟨H, _, _, a, b, ha, hb, hab, -, horth⟩ := hT C N' M (algebraMap C N') (algebraMap C M)
    ⟨hac, hsph, hon⟩ (fun x => norm_algebraMap' N' x) (fun x => norm_algebraMap' M x)
  letI : Algebra C H := (b.comp (algebraMap C M)).toAlgebra
  let b' : M →ₐ[C] H := { b with commutes' := fun c => rfl }
  let a' : N' →ₐ[C] H := { a with commutes' := fun c => hab c }
  let μ := Algebra.TensorProduct.lift b' a' (fun _ _ => Commute.all _ _)
  refine ⟨fun z => ‖μ z‖, ⟨fun x y => by simp [map_mul], fun x y => by
    simpa [map_add] using IsUltrametricDist.norm_add_le_max (μ x) (μ y), fun x n => ?_⟩, ?_⟩
  · simp only [μ, b', a', Algebra.TensorProduct.lift_tmul]
    rw [norm_mul]
    exact congrArg₂ (· * ·) (hb x) (ha n)
  · intro d m c hc r
    have h1 := horth d c (fun c' s => by simpa [Algebra.smul_def] using hc.2 c' s) m r
    simpa [μ, map_sum, b', a'] using h1

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm
