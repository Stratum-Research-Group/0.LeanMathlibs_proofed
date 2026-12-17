import Desingularization.SemistableReduction.TaylorPolydiscs.TateExpansionEstimates
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

section
variable {k : Type u} [Field k] {p : ℕ} {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} [CompleteSpace P]

lemma comp_translate_sum_smul {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {r : ℕ} (c : Fin r → P)
    (f : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f s)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (∑ s, c s • f s) = ∑ s, c s • Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (f s) := by
  classical
  have key : ∀ t : Finset (Fin r),
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (∑ s ∈ t, c s • f s) = ∑ s ∈ t, c s • Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (f s) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [comp_zero]
    | insert a t ha ih =>
      have hR : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ s ∈ t, c s • f s) := by
        show _ ∈ tateAlgebra (Fin m) P
        exact Subalgebra.sum_mem _ fun s _ => Subalgebra.smul_mem _ (hf s) _
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        comp_add (coeffsNormLeOne_translate hb) (isRestricted_smul _ (hf a)) hR, ih,
        smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, smul_eq_C_mul]
  exact key Finset.univ

theorem isFiberSystem_translateAlgHom_and_isSupNormStabilizing (hvol : UniversalPolydiscFiberBaseChangeAndVolume k p) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hR : IsSeparatingTranscendenceBasisOver B y) (hF : IsUniversalPolydiscFiber B y η Ψ)
    (H : TateExpansionHull η Ψ) {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) (g : P ≃ₐ[k] P) (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g)
    (hgη : ∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h)) :
    IsUniversalPolydiscFiber B y ((g : P →ₐ[k] P).comp η) (translateAlgHom H.ex H.restr b hb) ∧ IsSupNormStabilizing B η Ψ g := by
  have giso := isIsometric_of_admissible hg
  have giso' : IsIsometric ((g : P →ₐ[k] P) : P →+* P) := giso
  have hc := isContractiveFiberMap_expansion H hF
  have hfix : ∀ b' ∈ B, g (η b') = η b' := fun b' hb' => by rw [hgη, hc.cst b' hb', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  have hctr : IsContractivePolydiscMap B ((g : P →ₐ[k] P).comp η) (translateAlgHom H.ex H.restr b hb) :=
    { const := fun h => by
        rw [translateAlgHom_apply, constantCoeff_comp_translate, AlgHom.comp_apply]; exact (hgη h).symm
      contr := fun h I => by
        rw [translateAlgHom_apply, AlgHom.comp_apply]
        calc ‖coeff I (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (H.ex h))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (H.ex h) :=
              norm_coeff_comp_le_supNorm (coeffsNormLeOne_translate hb) (IsRestricted.isBounded (H.restr h)) I
          _ ≤ ‖η h‖ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hc.contr h)
          _ = ‖(g : P →ₐ[k] P) (η h)‖ := (giso (η h)).symm
      cst := fun b' hb' => by
        rw [translateAlgHom_apply, hc.cst b' hb', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, AlgHom.comp_apply]
        exact congrArg C (hfix b' hb').symm }
  obtain ⟨hbase, -, -, -⟩ := hvol L P m B y η Ψ hBig hR hF
  obtain ⟨Ψg, hΨg, hFg⟩ := hbase P (g : P →ₐ[k] P) giso
  obtain ⟨-, -, hvolg, -⟩ := hvol L P m B y _ Ψg hBig hR hFg
  have hlin : ‖jacobianAtOrigin fun a => Ψg (y a)‖ ≤ ‖jacobianAtOrigin fun a => translateAlgHom H.ex H.restr b hb (y a)‖ := by
    rw [norm_jacobianAtOrigin_translateAlgHom H hF hR hb]
    simp only [hΨg]
    rw [jacobianAtOrigin_map, giso']
  have hfib := (hvolg _ hctr).2 hlin
  refine ⟨hfib, hg, hfix, fun r c h => ?_⟩
  have k1 : ∀ c' : Fin r → P, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c' s • translateAlgHom H.ex H.restr b hb (h s)) =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c' s • Ψ (h s)) := by
    intro c'
    simp only [translateAlgHom_apply]
    rw [← comp_translate_sum_smul hb c' _ (fun s => H.restr _), supNorm_comp_translate hb (isRestricted_sum_smul_expansion H c' h),
      ← supNorm_sum_smul_eq_sum_smul_expansion]
  have k2 : ∀ c' : Fin r → P, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c' s • Ψg (h s)) =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g.symm (c' s) • Ψ (h s)) := by
    intro c'
    have e : ∑ s, c' s • Ψg (h s) =
        map ((g : P →ₐ[k] P) : P →+* P) (∑ s, g.symm (c' s) • Ψ (h s)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul_eq, hΨg]
      congr 1
      simp
    rw [e, supNorm_map_of_isIsometric giso']
  have k3 := supNorm_sum_smul_eq_of_isFiberSystem hfib hFg (fun s => g (c s)) h
  rw [← k1 (fun s => g (c s)), k3, k2]
  simp

end

end Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation
