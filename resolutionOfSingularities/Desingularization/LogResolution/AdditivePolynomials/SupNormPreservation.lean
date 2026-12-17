import Desingularization.LogResolution.AdditivePolynomials.TruncatedApproximation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

namespace ExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExpansionData k P η M m)

def PreservesSupNorm (g : P →+* P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → M), Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • S.ex (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • S.ex (h s))

lemma preservesSupNorm_symm (g : P ≃+* P) (hg : S.PreservesSupNorm (g : P →+* P)) : S.PreservesSupNorm (g.symm : P →+* P) := by
  intro r c h
  have := hg r (fun s => g.symm (c s)) h
  simp only [RingHom.coe_coe, RingEquiv.apply_symm_apply] at this
  exact this.symm

variable [CompleteSpace P]

theorem exists_point_map_evalTsum_eq (g : P ≃+* P) (hgn : ∀ x, ‖g x‖ = ‖x‖) (hg : S.PreservesSupNorm (g : P →+* P)) {z : Fin m → P}
    (hz : ∀ l, ‖z l‖ ≤ 1) :
    ∃ z' : Fin m → P, (∀ l, ‖z' l‖ ≤ 1) ∧ ∀ h, g (Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z' (S.ex h) := by
  obtain ⟨gz, -, hgz, -⟩ := S.trans z hz
  set Q : M →+* P := (g : P →+* P).comp ((gz : P →+* P).comp ((η : K →+* P).comp (M.val : M →+* K)))
  have hQ : ∀ h, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) := fun h => by
    simp only [Q, RingHom.coe_comp, Function.comp_apply]; rw [← hgz h]; rfl
  obtain ⟨z', hz', hQz⟩ := S.exists_point_eq_evalTsum_of_norm_le_supNorm Q fun r c h => by
    simp only [hQ]
    have e : ∑ s, c s * g (Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex (h s))) = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (∑ s, g.symm (c s) • S.ex (h s))) := by
      rw [evalTsum_sum_smul _ _ (fun s => S.restr _) hz, map_sum]
      simp only [map_mul, RingEquiv.apply_symm_apply]
    rw [e, hgn]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz _ (S.hasBoundedCoeffs_sum_smul_expansion _ _)).trans (le_of_eq ?_)
    exact S.preservesSupNorm_symm g hg r c h
  exact ⟨z', hz', fun h => (hQ h).symm.trans (hQz h)⟩

theorem eq_of_evalTsum_expansion_eq {z z' : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1) (hz' : ∀ l, ‖z' l‖ ≤ 1)
    (h : ∀ g, Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex g) = Desingularization.NonarchimedeanAnalysis.evalTsum z' (S.ex g)) : z = z' := by
  funext l
  obtain ⟨r, p, hh, hX⟩ := S.exists_eq_sum_smul_expansion_of_mem_span _ (S.coord l)
  have e1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X z l
  have e2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X z' l
  rw [hX, evalTsum_sum_smul _ _ (fun s => S.restr _) hz] at e1
  rw [hX, evalTsum_sum_smul _ _ (fun s => S.restr _) hz'] at e2
  rw [← e1, ← e2]
  simp only [h]

theorem movesResiduePoint_of_ringEquiv_map (g₀ : P ≃+* P) (hgn : ∀ x, ‖g₀ x‖ = ‖x‖) (hgK : ∀ x ∈ S.K', g₀ x = x)
    {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {z w w' : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hw : ∀ l, ‖w l‖ ≤ 1) (hw' : ∀ l, ‖w' l‖ ≤ 1)
    (hgz : ∀ h : M, g₀ (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) (hgw : ∀ h, g₀ (Desingularization.NonarchimedeanAnalysis.evalTsum w' (S.ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum w (S.ex h))
    (hmov : MovesResiduePoint η S.ex S.K' δ 0 w') : MovesResiduePoint η S.ex S.K' δ z w := by
  intro r c h hc hle
  have := hmov r c h hc hle
  simp only [S.evalTsum_zero_expansion] at this
  rw [← hgn] at this
  convert this using 2
  rw [map_sub, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hgK _ (hc s), hgw]
  · exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hgK _ (S.base δ hδ _ (hc s)), hgz]

lemma distLtOne_map (g : P ≃+* P) (hgn : ∀ x, ‖g x‖ = ‖x‖) {Q Q' : M → P} (h : Desingularization.NonarchimedeanAnalysis.DistLtOne Q Q') :
    Desingularization.NonarchimedeanAnalysis.DistLtOne (fun x => g (Q x)) (fun x => g (Q' x)) := by
  obtain ⟨c, hc, hd⟩ := h
  exact ⟨c, hc, fun x => by simp only; rw [← map_sub, hgn, hgn]; exact hd x⟩

theorem movesResiduePoint_and_distLtOne_at_image (g₀ : P ≃+* P) (hgn : ∀ x, ‖g₀ x‖ = ‖x‖) (hgK : ∀ x ∈ S.K', g₀ x = x)
    (hgB : S.PreservesSupNorm (g₀ : P →+* P)) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hgz : ∀ h : M, g₀ (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) :
    (∀ δ ∈ S.Γ, ∃ w : Fin m → P, (∀ l, ‖w l‖ ≤ 1) ∧
      Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum w (S.ex h)) ∧ MovesResiduePoint η S.ex S.K' δ z w) ∧
    (∀ w : Fin m → P, (∀ l, ‖w l‖ ≤ 1) → Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum w (S.ex h)) →
      ∃ δ ∈ S.Γ, MovesResiduePoint η S.ex S.K' δ z w) := by
  constructor
  · intro δ hδ
    obtain ⟨w', hw', hnear, hmov⟩ := S.cls2 δ hδ
    obtain ⟨w, hw, hgw⟩ := S.exists_point_map_evalTsum_eq g₀ hgn hgB hw'
    refine ⟨w, hw, ?_, S.movesResiduePoint_of_ringEquiv_map g₀ hgn hgK hδ hz hw hw' hgz hgw hmov⟩
    have := distLtOne_map g₀ hgn hnear
    simp only [hgz, hgw] at this
    exact this
  · intro w hw hnear
    obtain ⟨w₁, hw₁, hgw₁⟩ := S.exists_point_map_evalTsum_eq g₀.symm (fun x => by rw [← hgn, RingEquiv.apply_symm_apply])
      (S.preservesSupNorm_symm g₀ hgB) hw
    have hnear₁ : Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum w₁ (S.ex h)) := by
      have := distLtOne_map g₀.symm (fun x => by rw [← hgn, RingEquiv.apply_symm_apply]) hnear
      simp only [← hgz, hgw₁, RingEquiv.symm_apply_apply] at this
      exact this
    obtain ⟨δ, hδ, hmov⟩ := S.cls1 w₁ hw₁ hnear₁
    refine ⟨δ, hδ, S.movesResiduePoint_of_ringEquiv_map g₀ hgn hgK hδ hz hw hw₁ hgz (fun h => ?_) hmov⟩
    rw [← hgw₁, RingEquiv.apply_symm_apply]

end ExpansionData

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion
