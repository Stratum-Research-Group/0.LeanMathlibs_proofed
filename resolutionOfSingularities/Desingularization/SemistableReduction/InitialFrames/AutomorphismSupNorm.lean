import Desingularization.SemistableReduction.InitialFrames.SubstTaylorRingHom
import Desingularization.CompleteValuedFields.PolydiscAutomorphism
import Desingularization.CompleteValuedFields.FormalPartialDeriv
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

theorem isBounded_subst_and_supNorm_le_of_coeff_le_one {σ τ : Type} [Finite σ] [DecidableEq τ] {a : σ → MvPowerSeries τ E}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s J, ‖coeff J (a s)‖ ≤ 1)
    {F : MvPowerSeries σ E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a F) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst a F) ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := by
  have h : ∀ J, ‖coeff J (subst a F)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := fun J =>
    Desingularization.Ultralimits.CoefficientVanishing.norm_coeff_subst_le zero_le_one ha0 ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)
      (fun d => by rw [one_pow, mul_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF d) J
  exact ⟨⟨_, h⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) h⟩

theorem supNorm_subst_eq_of_automorphism [CompleteSpace E] {m : ℕ} {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) (h0 : ∀ l, constantCoeff (c l) = 0)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.supNorm (subst c F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  classical
  have hint : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c l) := fun l => (hc.1 l).1
  obtain ⟨hb, hle⟩ := isBounded_subst_and_supNorm_le_of_coeff_le_one h0 (fun s J => hint s J) hF
  refine le_antisymm hle ?_
  have hlin : ∀ a' b, coeff (Finsupp.single b 1) (c a') = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')) := by
    intro a' b
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add]
    simp
  have hdet : ‖(Matrix.of fun a' b => coeff (Finsupp.single b 1) (c a')).det‖ = 1 := by
    have : (Matrix.of fun a' b => coeff (Finsupp.single b 1) (c a')) =
        (Matrix.of fun a' b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')).map constantCoeff := by
      ext a' b; rw [Matrix.of_apply, hlin]; rfl
    rw [this, show ((Matrix.of fun a' b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')).map constantCoeff).det =
      constantCoeff (Matrix.of fun a' b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')).det from (RingHom.map_det _ _).symm]
    exact hc.2
  obtain ⟨G, hGA, -, hGc⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero hint h0 hdet
  have hG0 : ∀ l, constantCoeff (G l) = 0 := fun l => norm_le_zero_iff.1 (hGA l).2
  have hFe : subst G (subst c F) = F := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0) (hasSubst_of_constantCoeff_zero hG0)]
    have : (fun l => subst G (c l)) = fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E) := funext fun l => by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hG0]; exact hGc l
    rw [this]; exact congrFun subst_self F
  have := (isBounded_subst_and_supNorm_le_of_coeff_le_one hG0 (fun s J => (hGA s).1 J) hb).2
  rwa [hFe] at this
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
