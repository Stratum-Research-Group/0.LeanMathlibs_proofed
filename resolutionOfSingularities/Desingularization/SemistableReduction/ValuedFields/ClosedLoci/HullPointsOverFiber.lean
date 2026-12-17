import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberIsometry
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

section
variable {k : Type u} [Field k] {p : ℕ} {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} [CompleteSpace P]

lemma supNorm_sum_smul_le {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {r : ℕ} (c : Fin r → P)
    (f : Fin r → GlobalFrames.series m P) (hf : ∀ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f s)) :
    GlobalFrames.comparison (shift b) (∑ s, c s • f s) = ∑ s, c s • GlobalFrames.comparison (shift b) (f s) := by
  classical
  have key : ∀ t : Finset (Fin r),
      GlobalFrames.comparison (shift b) (∑ s ∈ t, c s • f s) = ∑ s ∈ t, c s • GlobalFrames.comparison (shift b) (f s) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [comp_zero]
    | insert a t ha ih =>
      have hR : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ s ∈ t, c s • f s) := by
        show _ ∈ restrict (Fin m) P
        exact Subalgebra.sum_mem _ fun s _ => Subalgebra.smul_mem _ (hf s) _
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        comp_add (hasIntegralCoeffs_shift hb) (isRestricted_smul _ (hf a)) hR, ih,
        smul_eq_C_mul, comp_C_mul, smul_eq_C_mul]
  exact key Finset.univ

theorem exists_mem_hull_of_fiber (hvol : fiberVolume k p) (hBig : LargeAction k P) (hR : IsRelativelySeparating B y) (hF : IsFibration B y η Ψ)
    (H : Hull η Ψ) {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) (g : P ≃ₐ[k] P) (hg : MemValueGroup g)
    (hgη : ∀ h, g (η h) = evalAt b (H.ex h)) :
    IsFibration B y ((g : P →ₐ[k] P).comp η) (shiftHom H.ex H.restr b hb) ∧ MemValueGroupHull B η Ψ g := by
  have giso := isometry_of_mem hg
  have giso' : iso ((g : P →ₐ[k] P) : P →+* P) := giso
  have hc := hull_center H hF
  have hfix : ∀ b' ∈ B, g (η b') = η b' := fun b' hb' => by
    rw [hgη, hc.cst b' hb', eval_C]
  have hctr : IsContraction B ((g : P →ₐ[k] P).comp η) (shiftHom H.ex H.restr b hb) :=
    { const := fun h => by
        rw [shiftHom_apply, constantCoeff_comp_shift, AlgHom.comp_apply]; exact (hgη h).symm
      contr := fun h I => by
        rw [shiftHom_apply, AlgHom.comp_apply]
        calc ‖coeff I (GlobalFrames.comparison (shift b) (H.ex h))‖ ≤ supNorm (H.ex h) :=
              norm_coeff_comp_le (hasIntegralCoeffs_shift hb) (IsRestricted.hasBoundedCoeffs (H.restr h)) I
          _ ≤ ‖η h‖ := supNorm_le (norm_nonneg _) (hc.contr h)
          _ = ‖(g : P →ₐ[k] P) (η h)‖ := (giso (η h)).symm
      cst := fun b' hb' => by
        rw [shiftHom_apply, hc.cst b' hb', comp_C, AlgHom.comp_apply]
        exact congrArg C (hfix b' hb').symm }
  obtain ⟨hbase, -, -, -⟩ := hvol L P m B y η Ψ hBig hR hF
  obtain ⟨Ψg, hΨg, hFg⟩ := hbase P (g : P →ₐ[k] P) giso
  obtain ⟨-, -, hvolg, -⟩ := hvol L P m B y _ Ψg hBig hR hFg
  have hlin : ‖linearPart fun a => Ψg (y a)‖ ≤ ‖linearPart fun a => shiftHom H.ex H.restr b hb (y a)‖ := by
    rw [norm_linearPart_shift H hF hR hb]
    simp only [hΨg]
    rw [linearPart_map, giso']
  have hfib := (hvolg _ hctr).2 hlin
  refine ⟨hfib, hg, hfix, fun r c h => ?_⟩
  have k1 : ∀ c' : Fin r → P, supNorm (∑ s, c' s • shiftHom H.ex H.restr b hb (h s)) =
      supNorm (∑ s, c' s • Ψ (h s)) := by
    intro c'
    simp only [shiftHom_apply]
    rw [← supNorm_sum_smul_le hb c' _ (fun s => H.restr _), supNorm_comp_shift hb (isRestricted_sum_hull H c' h),
      ← hull_supNorm]
  have k2 : ∀ c' : Fin r → P, supNorm (∑ s, c' s • Ψg (h s)) =
      supNorm (∑ s, g.symm (c' s) • Ψ (h s)) := by
    intro c'
    have e : ∑ s, c' s • Ψg (h s) =
        map ((g : P →ₐ[k] P) : P →+* P) (∑ s, g.symm (c' s) • Ψ (h s)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul_coeff, hΨg]
      congr 1
      simp
    rw [e, supNorm_map_isometry giso']
  have k3 := supNorm_fiber_eq hfib hFg (fun s => g (c s)) h
  rw [← k1 (fun s => g (c s)), k3, k2]
  simp

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints
