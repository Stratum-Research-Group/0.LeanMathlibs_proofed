import Desingularization.SemistableReduction.PthRootSeries.RadicialOverSubst
open MvPowerSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasisOverSubst
variable (hB : IsOrthonormalBasisOverSubst w d bas)
include hB

lemma evalAt_subst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w c) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (w m)) c := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  rw [hB.subst_eq_comp]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB.admissible_zero hρ0) hρ0 hρ1 hρ hc

theorem exists_inD_evalAt_eq [IsAlgClosed P] {p : ℕ} (hp : 0 < p) (hrad : IsRadicialOverSubst p w) {z : Fin j → P}
    (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal (fiberIdeal w z) (hB.fiberIdeal_ne_top hz)
  obtain ⟨χ, -, hχ⟩ := hB.exists_algHom_eq_evalTsum_subst_of_fiberIdeal_le hz M hIM
  obtain ⟨a, ha, -, hf⟩ := exists_point_of_algHom_eq_evalAt_subst hB hp hrad hz χ hχ
  exact ⟨a, ha, hf⟩

lemma evalAlgHom_eq_zero_of_mem_fiberIdeal {z a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (haz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m) :
    ∀ x ∈ fiberIdeal w z, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a ha x = 0 := by
  intro x hx
  have hle : fiberIdeal w z ≤ RingHom.ker (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a ha) := by
    refine Ideal.span_le.2 fun y hy => ?_
    obtain ⟨c, hc, hyc, hcz⟩ := hy
    change Desingularization.NonarchimedeanAnalysis.evalTsum a (y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0
    rw [hyc, hB.evalAt_subst ha hc]
    simp only [haz]
    exact hcz
  exact hle hx

theorem finite_fiber {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m}.Finite := by
  have := hB.finite_quotient_of_fiberIdeal_le hz (fiberIdeal w z) le_rfl
  let F : {a // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m} → (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z →ₐ[P] P) :=
    fun a => Ideal.Quotient.liftₐ (fiberIdeal w z) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a.1 a.2.1) (hB.evalAlgHom_eq_zero_of_mem_fiberIdeal a.2.1 a.2.2)
  have hF : Function.Injective F := by
    intro a a' h
    apply Subtype.ext
    funext m
    have h2 := congrArg (fun φ => φ (Ideal.Quotient.mk (fiberIdeal w z) ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩)) h
    simp only [F, Ideal.Quotient.liftₐ_apply] at h2
    change Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (X m) = Desingularization.NonarchimedeanAnalysis.evalTsum a'.1 (X m) at h2
    rwa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at h2
  exact Set.finite_coe_iff.1 (Finite.of_injective F hF)

end IsOrthonormalBasisOverSubst
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal
