import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.CenterShift
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism

variable {k : Type u} [Field k] {p : ℕ}

theorem exists_point (hV : fiberVolume k p) (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) {L P : Type u} [Field L] [Algebra k L]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L}
    {y : Fin m → L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hP : LargeAction k P)
    (hsep : IsRelativelySeparating B y) (hF : IsFibration B y η Ψ) (a : Fin m → P) (ha : GlobalFrames.IsInDomain a) :
    ‖evalAt a (GlobalFrames.jacobian fun i => Ψ (y i))‖ ≤ ‖linearPart fun i => Ψ (y i)‖ ∧
    (‖linearPart fun i => Ψ (y i)‖ ≤ ‖evalAt a (GlobalFrames.jacobian fun i => Ψ (y i))‖ →
      ∃ (g : P ≃ₐ[k] P) (τ : Fin m → MvPowerSeries (Fin m) P)
        (Ψa : L →ₐ[k] MvPowerSeries (Fin m) P), MemValueGroup g ∧ (∀ h, g (η h) = evalAt a (Ψ h)) ∧
        GlobalFrames.IsAutomorphism τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧
        (∀ h, GlobalFrames.comparison τ (Ψ h) = map (g : P →+* P) (Ψ h)) ∧
        (∀ h, Ψa h = GlobalFrames.comparison (fun l => C (a l) + X l) (Ψ h)) ∧
        IsFibration B y ((g : P →ₐ[k] P).comp η) Ψa) := by
  have : CompleteSpace P := isComplete_of_sphericallyComplete hP.sph
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  obtain ⟨g, hg, hgη⟩ := exists_series hL hP hF.ctr ha
  obtain ⟨ΨG, hΨG, hGfib⟩ := (hV L P m B y η Ψ hP hsep hF).1 P (g : P →ₐ[k] P) (isIso_of_mem_group hg)
  have hctr := center_shift hF.ctr hρ0 hρ1 hρ hg hgη
  have hV3 := (hV L P m B y ((g : P →ₐ[k] P).comp η) ΨG hP hsep hGfib).2.2.1 _ hctr
  have hlinG : ‖linearPart fun i => ΨG (y i)‖ = ‖linearPart fun i => Ψ (y i)‖ := by
    have : (linearPart fun i => ΨG (y i)) = g (linearPart fun i => Ψ (y i)) := by
      simp only [hΨG]; exact linearPart_map _ _
    rw [this]; exact isIso_of_mem_group hg _
  have hlin := linearPart_shift hF.ctr hρ0 hρ1 hρ ha y
  refine ⟨?_, fun hge => ?_⟩
  · rw [← hlin, ← hlinG]; exact hV3.1
  · have hfa := hV3.2 (by rw [hlinG, hlin]; exact hge)
    obtain ⟨τ₃, hτ₃, hτeq⟩ := hfa.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) ΨG
      (by rw [AlgHom.id_comp]; exact hGfib.ctr)
    have hτeq' : ∀ h, ΨG h = subst τ₃ (shiftHom hF.ctr hρ0 hρ1 hρ h) := fun h => by
      rw [hτeq h]; congr 1
    have hchain : (linearPart fun i => ΨG (y i)) =
        (linearPart fun i => shiftHom hF.ctr hρ0 hρ1 hρ (y i)) * linearPart τ₃ := by
      simp only [hτeq']; exact linearPart_subst (fun l => (hτ₃ l).2) _
    have hne : (linearPart fun i => Ψ (y i)) ≠ 0 := hF.et
    have heq : ‖linearPart fun i => shiftHom hF.ctr hρ0 hρ1 hρ (y i)‖ = ‖linearPart fun i => Ψ (y i)‖ := by
      rw [hlin]; exact le_antisymm (by rw [← hlin, ← hlinG]; exact hV3.1) hge
    have hτ1 : ‖linearPart τ₃‖ = 1 := by
      have h1 := congrArg norm hchain
      rw [norm_mul, hlinG, heq] at h1
      exact ((mul_eq_left₀ (norm_ne_zero_iff.2 hne)).1 h1.symm)
    refine ⟨g, fun l => C (a l) + τ₃ l, shiftHom hF.ctr hρ0 hρ1 hρ, hg, hgη, ⟨fun l =>
      ⟨isIntegral_C_add (ha l).le (fun I => (hτ₃ l).1 I) (hτ₃ l).2, ?_⟩, ?_⟩, fun l => ?_, fun h => ?_,
      fun h => rfl, hfa⟩
    · simp [(hτ₃ l).2]; exact ha l
    · rw [jacobian_C_add, constantCoeff_jacobian]; exact hτ1
    · simp [(hτ₃ l).2]
    · rw [← subst_comp_shift ha (fun l => fun I => (hτ₃ l).1 I) (fun l => (hτ₃ l).2)
        (hasBoundedCoeffs_of_center hF.ctr h), ← shiftRingHom_apply hF.ctr hρ0 hρ1 hρ h, ← hτeq' h, hΨG h]
      rfl

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism
