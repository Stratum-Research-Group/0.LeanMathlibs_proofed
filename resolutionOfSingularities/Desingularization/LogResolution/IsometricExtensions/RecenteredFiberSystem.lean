import Desingularization.LogResolution.IsometricExtensions.GradedTrivialAutomorphism
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityBound
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

variable {k : Type u} [Field k] {p : ℕ}

theorem norm_jacobian_le_and_exists_recentered_isFiberSystem (hV : FiberSystemBaseChangeAndVolume k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) {L P : Type u} [Field L] [Algebra k L]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L}
    {y : Fin m → L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hsep : IsRelativePBasis B y) (hF : IsFiberSystem B y η Ψ) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (a : Fin m → P)
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun i => Ψ (y i))‖ ≤ ‖jacobianAtOrigin fun i => Ψ (y i)‖ ∧
    (‖jacobianAtOrigin fun i => Ψ (y i)‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun i => Ψ (y i))‖ →
      ∃ (g : P ≃ₐ[k] P) (τ : Fin m → MvPowerSeries (Fin m) P)
        (Ψa : L →ₐ[k] MvPowerSeries (Fin m) P), Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h)) ∧
        Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧
        (∀ h, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Ψ h) = map (g : P →+* P) (Ψ h)) ∧
        (∀ h, Ψa h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (a l) + X l) (Ψ h)) ∧
        IsFiberSystem B y ((g : P →ₐ[k] P).comp η) Ψa) := by
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  obtain ⟨g, hg, hgη⟩ := exists_trivialOnGraded_algEquiv_apply_eq_evalTsum hL hP hF.ctr ha
  obtain ⟨ΨG, hΨG, hGfib⟩ := (hV L P m B y η Ψ hP hsep hF hSm).1 P (g : P →ₐ[k] P) (isIsometric_of_trivialOnGraded hg)
  have hctr := isContractingPolydisc_translateAlgHom hF.ctr hρ0 hρ1 hρ hg hgη
  have hV3 := (hV L P m B y ((g : P →ₐ[k] P).comp η) ΨG hP hsep hGfib
    (Desingularization.LogResolution.FiberSystems.ResidueFieldCardAlgEquiv.cardLtResidueField_range_comp_algEquiv η g hSm)).2.2.1 _ hctr
  have hlinG : ‖jacobianAtOrigin fun i => ΨG (y i)‖ = ‖jacobianAtOrigin fun i => Ψ (y i)‖ := by
    have : (jacobianAtOrigin fun i => ΨG (y i)) = g (jacobianAtOrigin fun i => Ψ (y i)) := by
      simp only [hΨG]; exact jacobianAtOrigin_map _ _
    rw [this]; exact isIsometric_of_trivialOnGraded hg _
  have hlin := jacobianAtOrigin_translateAlgHom hF.ctr hρ0 hρ1 hρ ha y
  refine ⟨?_, fun hge => ?_⟩
  · rw [← hlin, ← hlinG]; exact hV3.1
  · have hfa := hV3.2 (by rw [hlinG, hlin]; exact hge)
    obtain ⟨τ₃, hτ₃, hτeq⟩ := hfa.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) ΨG
      (by rw [AlgHom.id_comp]; exact hGfib.ctr)
    have hτeq' : ∀ h, ΨG h = subst τ₃ (translateAlgHom hF.ctr hρ0 hρ1 hρ h) := fun h => by
      rw [hτeq h]; congr 1
    have hchain : (jacobianAtOrigin fun i => ΨG (y i)) =
        (jacobianAtOrigin fun i => translateAlgHom hF.ctr hρ0 hρ1 hρ (y i)) * jacobianAtOrigin τ₃ := by
      simp only [hτeq']; exact jacobianAtOrigin_subst (fun l => (hτ₃ l).2) _
    have hne : (jacobianAtOrigin fun i => Ψ (y i)) ≠ 0 := hF.et
    have heq : ‖jacobianAtOrigin fun i => translateAlgHom hF.ctr hρ0 hρ1 hρ (y i)‖ = ‖jacobianAtOrigin fun i => Ψ (y i)‖ := by
      rw [hlin]; exact le_antisymm (by rw [← hlin, ← hlinG]; exact hV3.1) hge
    have hτ1 : ‖jacobianAtOrigin τ₃‖ = 1 := by
      have h1 := congrArg norm hchain
      rw [norm_mul, hlinG, heq] at h1
      exact ((mul_eq_left₀ (norm_ne_zero_iff.2 hne)).1 h1.symm)
    refine ⟨g, fun l => C (a l) + τ₃ l, translateAlgHom hF.ctr hρ0 hρ1 hρ, hg, hgη, ⟨fun l =>
      ⟨hasIntegralCoeffs_C_add (ha l).le (fun I => (hτ₃ l).1 I) (hτ₃ l).2, ?_⟩, ?_⟩, fun l => ?_, fun h => ?_,
      fun h => rfl, hfa⟩
    · simp [(hτ₃ l).2]; exact ha l
    · rw [jacobian_C_add, constantCoeff_jacobian]; exact hτ1
    · simp [(hτ₃ l).2]
    · rw [← subst_comp_translate ha (fun l => fun I => (hτ₃ l).1 I) (fun l => (hτ₃ l).2)
        (hasBoundedCoeffs_of_isContractingPolydisc hF.ctr h), ← translateAlgHom_apply hF.ctr hρ0 hρ1 hρ h, ← hτeq' h, hΨG h]
      rfl

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem
