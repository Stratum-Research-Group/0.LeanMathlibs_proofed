import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FiniteMapGenerator
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm

theorem exists_finite_map_of_isIntegral {p : ℕ} (hT : Desingularization.SemistableReduction.RegularModels.HullDynamics.tensorMul.{u}) : onePoint.{u} p := by
  intro C B K N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbase hsph η hη hmax y₁ hy₁ y₂ hy₂ h1 h2
  haveI := hbase.um
  obtain ⟨τ, hτ, hlow⟩ := exists_generator (M := K) (N' := N') hT hbase.ac hsph hbase.onto
  have hup : ∀ x ∈ specPair C K N', ∀ z, x z ≤ τ z := by
    intro x hx z
    obtain ⟨d, m, c, hc, rfl⟩ := exists_representation hsph hbase.onto z
    exact spectralNorm_le hx m c hc.1 (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm.spectralNorm_nonneg hτ _) (fun r => hlow d m c hc r)
  have hzero : ∀ z, τ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨d, m, c, hc, rfl⟩ := exists_representation hsph hbase.onto z
    refine Finset.sum_eq_zero fun r _ => ?_
    have := hlow d m c hc r
    rw [hz] at this
    rw [norm_le_zero_iff.1 this, TensorProduct.zero_tmul]
  let g := Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N')
  let f := g.toRingHom
  have hf : ∀ (d : ℕ) (m : Fin d → B) (c : Fin d → N'),
      f (∑ r, m r ⊗ₜ[C] c r) = ∑ r, algebraMap B K (m r) ⊗ₜ[C] c r := by
    intro d m c; simp [f, g, map_sum]
  have hlowA : ∀ (z : B ⊗[C] N') (d : ℕ) (m : Fin d → B) (c : Fin d → N'),
      Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.IsOrthogonal (P := C) c → z = ∑ r, m r ⊗ₜ[C] c r → ∀ r, ‖m r‖ ≤ τ (f z) := by
    intro z d m c hc hz r
    subst hz
    have := hlow d (fun r => algebraMap B K (m r)) c hc r
    rw [norm_algebraMap'] at this
    rw [hf]; exact this
  have resT_mem : ∀ x ∈ specPair C K N', residueInvariant C B K N' x ∈ specPair C B N' := by
    intro x hx
    refine ⟨fun a b => ?_, fun a b => ?_, fun a n => ?_⟩
    · show x (g (a * b)) = x (g a) * x (g b); rw [map_mul, hx.1]
    · show x (g (a + b)) ≤ max (x (g a)) (x (g b)); rw [map_add]; exact hx.2.1 _ _
    · show x (g (a ⊗ₜ n)) = _
      simp only [g, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.id_apply]
      rw [hx.2.2, norm_algebraMap']
  have hres : residueInvariant C B K N' τ = η := by
    funext z
    apply le_antisymm
    · exact hmax _ (resT_mem τ hτ) z
    · obtain ⟨d, m, c, hc, hz⟩ := exists_representation hsph hbase.onto z
      have h0 := spectralNorm_le hη m c hc.1 (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm.spectralNorm_nonneg hτ (f z)) (hlowA z d m c hc hz)
      rw [← hz] at h0
      exact h0
  have hpos : ∀ a, a ≠ 0 → 0 < τ (f a) := by
    intro a ha
    rcases (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm.spectralNorm_nonneg hτ (f a)).lt_or_eq with h | h
    · exact h
    exfalso; apply ha
    obtain ⟨d, m, c, hc, hz⟩ := exists_representation hsph hbase.onto a
    rw [hz]
    refine Finset.sum_eq_zero fun r _ => ?_
    have := hlowA a d m c hc hz r
    rw [← h] at this
    rw [norm_le_zero_iff.1 this, TensorProduct.zero_tmul]
  haveI : Nontrivial (K ⊗[C] N') := ⟨⟨0, 1, fun h => by
    have := congrArg τ h; rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm.spectralNorm_zero hτ, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm.spectralNorm_one hτ] at this; exact zero_ne_one this⟩⟩
  haveI : NoZeroDivisors (K ⊗[C] N') := ⟨fun {a b} hab => by
    have := congrArg τ hab
    rw [hτ.1, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm.spectralNorm_zero hτ] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (hzero a h)
    · exact Or.inr (hzero b h)⟩
  haveI : IsDomain (K ⊗[C] N') := NoZeroDivisors.to_isDomain _
  haveI : Nontrivial (B ⊗[C] N') := ⟨⟨0, 1, fun h => by
    have := congrArg η h; rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm.spectralNorm_zero hη, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm.spectralNorm_one hη] at this; exact zero_ne_one this⟩⟩
  have key : ∀ y ∈ specPair C K N', residueInvariant C B K N' y = η → y = τ := fun y hy hyr =>
    eq_of_isIntegral f (finite_map C B K N').to_isIntegral y τ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm.spectralNorm_nonneg hy) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SpectralNorm.spectralNorm_nonneg hτ) hy.1 hτ.1
      (hup y hy) (fun a => (congrFun hyr a).trans (congrFun hres a).symm) hpos
  exact (key y₁ hy₁ h1).trans (key y₂ hy₂ h2).symm

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
