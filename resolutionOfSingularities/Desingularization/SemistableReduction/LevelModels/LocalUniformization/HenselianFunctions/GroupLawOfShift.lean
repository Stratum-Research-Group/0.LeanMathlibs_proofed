import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ShiftAlgHomNearIdentity
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : FormalFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

include hG hz in
theorem hasSum_map_aut (Φ : ParameterFamily L a) (hΦ : ∀ f : L, Φ.g f = shiftAlgHom A hG z' j hz f)
    (J : Ω ≃ₐ[k] Ω) (hJ : ∀ x, ‖J x‖ = ‖x‖) (P : L →ₐ[k] Ω) (hP : ∀ f : L, J f = P f)
    (hPz : P z' = z') {f : L} (hf : (f : Ω) ∈ A.Sg) :
    HasSum (fun e => P (coeffInField A e f) * ((z' : Ω) * J (a j)) ^ e) (J (Φ.g f)) := by
  have hs := hasSum_evalSeries A (coeffBounded_one_of_mem_axisRing A hf) (nnnorm_mul_gaussTuple_le A hG z' j hz) (nnnorm_scale_lt_one A z' hz)
  have hc : Continuous J := (AddMonoidHomClass.isometry_of_norm J hJ).continuous
  have hm := hs.map J hc
  rw [hΦ, shiftAlgHom_apply_of_mem_axisRing A hG z' j hz hf]
  convert hm using 1
  funext e
  simp only [Function.comp_apply, map_mul, map_pow]
  rw [← coe_coeffInField, hP, hP, hPz]

include hG hz in
theorem map_aut_eq_evalSeries (Φ : ParameterFamily L a) (hΦ : ∀ f : L, Φ.g f = shiftAlgHom A hG z' j hz f)
    (J : Ω ≃ₐ[k] Ω) (hJ : ∀ x, ‖J x‖ = ‖x‖) (hP : ∀ f : L, J f = f) (hb : ‖J (a j)‖₊ ≤ 1)
    {f : L} (hf : (f : Ω) ∈ A.Sg) : J (Φ.g f) = evalSeries A ((z' : Ω) * J (a j)) f := by
  have h1 := hasSum_map_aut A hG z' j hz Φ hΦ J hJ L.val (fun f => by simpa using hP f) (by simp) hf
  have hb' : ‖(z' : Ω) * J (a j)‖₊ ≤ 1 * ‖(z' : Ω)‖₊ := by
    rw [nnnorm_mul, one_mul, mul_comm]
    exact mul_le_of_le_one_left zero_le hb
  have h2 := hasSum_evalSeries A (coeffBounded_one_of_mem_axisRing A hf) hb' (nnnorm_scale_lt_one A z' hz)
  simp only [IntermediateField.coe_val, coe_coeffInField] at h1
  exact h1.unique h2

include hG hz in
theorem hasGroupLaw_of_aut_eq_shiftAlgHom (hzfix : A.τ z' = PowerSeries.C z') (Φ : ParameterFamily L a)
    (hΦ : ∀ f : L, Φ.g f = shiftAlgHom A hG z' j hz f) : Φ.HasGroupLaw := by
  have hz1 := nnnorm_scale_lt_one A z' hz
  refine ⟨fun i => if i = j then z' * A.lawc else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · push_cast
      rw [norm_mul]
      have h1 : ‖(z' : Ω)‖ ≤ 1 := by
        have : ‖(z' : Ω)‖₊ ≤ 1 := hz1.le
        exact_mod_cast this
      exact mul_le_one₀ h1 (norm_nonneg _) A.law_le
    · simp
  intro a' a'' hG2 Q₁ Q₂ Q₃ h1 h2 h3
  obtain ⟨j₁, hj₁, hP₁, ha₁, hQ₁⟩ := h1
  obtain ⟨j₂, hj₂, hP₂, ha₂, hQ₂⟩ := h2
  obtain ⟨j₃, hj₃, hP₃, ha₃, hQ₃⟩ := h3
  have ha' : ‖a' j‖₊ = 1 := by
    have := hG2.1 (Fin.castAdd N j); simpa [normValuation_apply] using this
  have ha'' : ‖a'' j‖₊ = 1 := by
    have := hG2.1 (Fin.natAdd N j); rw [Fin.append_right] at this; simpa [normValuation_apply] using this
  have hQ1 : ∀ f : L, (f : Ω) ∈ A.Sg → Q₁ f = evalSeries A ((z' : Ω) * a' j) f := fun f hf => by
    rw [hQ₁ f, if_pos rfl, map_aut_eq_evalSeries A hG z' j hz Φ hΦ j₁ hj₁ (fun f => by simpa using hP₁ f)
      (by rw [ha₁, ha']) hf, ha₁]
  have hQ1z : Q₁ z' = z' := by
    rw [hQ₁, if_pos rfl, hΦ, shiftAlgHom_eq_self_of_toPowerSeries_eq_C A hG z' j hz hzfix, hP₁]; rfl
  have hX : ‖(z' : Ω) * a' j‖₊ ≤ ‖(z' : Ω)‖₊ := by rw [nnnorm_mul, ha', mul_one]
  have hY : ‖(z' : Ω) * a'' j‖₊ ≤ ‖(z' : Ω)‖₊ := by rw [nnnorm_mul, ha'', mul_one]
  have hQ2 : ∀ f : L, (f : Ω) ∈ A.Sg → Q₂ f = evalSeries A ((z' : Ω) * a'' j + (z' : Ω) * a' j +
      (A.lawc : Ω) * ((z' : Ω) * a'' j) * ((z' : Ω) * a' j)) f := fun f hf => by
    have h := hasSum_map_aut A hG z' j hz Φ hΦ j₂ hj₂ Q₁ hP₂ hQ1z hf
    rw [ha₂] at h
    have hfun : (fun e => Q₁ (coeffInField A e f) * ((z' : Ω) * a'' j) ^ e) =
        fun e => evalSeries A ((z' : Ω) * a' j) (coeffInField A e f) * ((z' : Ω) * a'' j) ^ e :=
      funext fun e => by rw [hQ1 (coeffInField A e f) (A.Sg_co f e hf)]
    rw [hfun] at h
    rw [hQ₂ f, if_pos rfl]
    exact h.unique (hasSum_evalSeries_coeffInField_mul_pow A hf hz1 hX hY)
  have ha3 : j₃ (a j) = a' j + a'' j + (z' : Ω) * (A.lawc : Ω) * a' j * a'' j := by
    rw [ha₃ j]; simp
  have hb3 : ‖j₃ (a j)‖₊ ≤ 1 := by
    rw [ha3]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ha'.le ha''.le)
    · rw [nnnorm_mul, nnnorm_mul, nnnorm_mul, ha', ha'', mul_one, mul_one]
      exact mul_le_one' hz1.le (nnnorm_lawConstant_le_one A)
  have hQ3 : ∀ f : L, (f : Ω) ∈ A.Sg → Q₃ f = evalSeries A ((z' : Ω) * a'' j + (z' : Ω) * a' j +
      (A.lawc : Ω) * ((z' : Ω) * a'' j) * ((z' : Ω) * a' j)) f := fun f hf => by
    rw [hQ₃ f, if_pos rfl, map_aut_eq_evalSeries A hG z' j hz Φ hΦ j₃ hj₃ (fun f => by simpa using hP₃ f) hb3 hf, ha3]
    congr 1; ring
  have hsg : ∀ f : L, (f : Ω) ∈ A.Sg → Q₂ f = Q₃ f := fun f hf => by rw [hQ2 f hf, hQ3 f hf]
  have heq : ∀ f : L, Q₂ f = Q₃ f := by
    intro f
    obtain ⟨n, d, hn, hd, hd0, e⟩ := exists_mul_eq_of_mem_axisRing A f
    have hdL : d ≠ 0 := fun h => hd0 (by simp [h])
    have hQd : Q₂ d ≠ 0 := (map_ne_zero Q₂).mpr hdL
    have e2 := congrArg Q₂ e
    have e3 := congrArg Q₃ e
    rw [map_mul] at e2 e3
    rw [← hsg n hn, ← hsg d hd, ← e2] at e3
    exact (mul_right_cancel₀ hQd e3).symm
  exact ⟨0, zero_lt_one, fun f => by rw [heq f, sub_self]; simp⟩

end
end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
