import Desingularization.SemistableReduction.LevelSubgroups.DifferenceIdeal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : RestrictedExpansionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.IsSmallSubfield A)
include hA

theorem exists_residue_sum_eq_one_of_one_eq_sum_reduction {d : ℕ} (w : Fin d → S.CoeffFieldCombination) (hw1 : ∀ i, ‖(w i).value‖ ≤ 1) (lm : Fin d → Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    (h1 : (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) = ∑ i, lm i • reduction (w i).expansion) :
    ∃ x : Fin d → P, (∀ i, x i ∈ S.K') ∧ (∀ i, ‖x i‖ ≤ 1) ∧ residue (∑ i, x i * (w i).value) = 1 := by
  classical
  set κ := unitBallResidueSubfield S.K'
  set W' : Fin (d + 1) → S.CoeffFieldCombination := Fin.cons (CoeffFieldCombination.one S) w with hW'
  have hW'1 : ∀ j, ‖(W' j).value‖ ≤ 1 := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [W', Fin.cons_zero, CoeffFieldCombination.one_value, norm_one, le_refl]
    · simp only [W', Fin.cons_succ]; exact hw1 i
  set g : Fin (d + 1) → Desingularization.NonarchimedeanAnalysis.NormResidueField P := fun j => residue (W' j).value with hg
  set V : Submodule κ (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := Submodule.span κ (Set.range g)
  haveI : FiniteDimensional κ V := FiniteDimensional.span_of_finite κ (Set.finite_range g)
  set b := Module.Basis.ofVectorSpace κ V
  set e := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex κ V)
  set N := Fintype.card (Module.Basis.ofVectorSpaceIndex κ V)
  set bt : Fin N → Desingularization.NonarchimedeanAnalysis.NormResidueField P := fun t => (b (e.symm t) : Desingularization.NonarchimedeanAnalysis.NormResidueField P) with hbt
  have hγ : ∀ t, ∃ γ : Fin (d + 1) → κ, ∑ j, γ j • g j = bt t := fun t =>
    (Submodule.mem_span_range_iff_exists_fun κ).1 (b (e.symm t)).2
  choose γ hγ using hγ
  have hγl : ∀ t j, ∃ x ∈ S.K', ‖x‖ ≤ 1 ∧ residue x = (γ t j : Desingularization.NonarchimedeanAnalysis.NormResidueField P) := fun t j => mem_unitBallResidueSubfield.1 (γ t j).2
  choose γt hγK hγ1 hγr using hγl
  set z : Fin N → S.CoeffFieldCombination := fun t => CoeffFieldCombination.linearCombination (γt t) (hγK t) W'
  have hz1 : ∀ t, ‖(z t).value‖ ≤ 1 := fun t => by
    simp only [z, CoeffFieldCombination.linearCombination_value]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
      rw [norm_mul]; nlinarith [hγ1 t j, hW'1 j, norm_nonneg (γt t j), norm_nonneg (W' j).value]
  have hzr : ∀ t, residue (z t).value = bt t := fun t => by
    simp only [z, CoeffFieldCombination.linearCombination_value]
    rw [residue_sum _ _ fun j _ => by
      rw [norm_mul]; nlinarith [hγ1 t j, hW'1 j, norm_nonneg (γt t j), norm_nonneg (W' j).value], ← hγ t]
    exact Finset.sum_congr rfl fun j _ => by rw [residue_mul (hγ1 t j) (hW'1 j), hγr]; rfl
  have hli : LinearIndependent κ (fun t => residue (z t).value) := by
    have h0 : LinearIndependent κ (fun i => (b i : Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have h2 := h0.comp e.symm e.symm.injective
    convert h2 using 1
    funext t; exact hzr t
  have hliE := linearIndependent_reduction_expansion hA z hz1 hli
  have hgV : ∀ j, g j ∈ V := fun j => Submodule.subset_span ⟨j, rfl⟩
  set β : Fin (d + 1) → Fin N → κ := fun j t => b.repr ⟨g j, hgV j⟩ (e.symm t) with hβdef
  have hgβ : ∀ j, g j = ∑ t, (β j t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) * bt t := fun j => by
    have := congrArg Subtype.val (b.sum_repr ⟨g j, hgV j⟩)
    rw [Submodule.coe_sum] at this
    change ∑ i, ((b.repr ⟨g j, hgV j⟩ i • b i : V) : Desingularization.NonarchimedeanAnalysis.NormResidueField P) = g j at this
    rw [← this, ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun t _ => by rw [Submodule.coe_smul]; rfl
  have hredW : ∀ j, reduction (W' j).expansion = ∑ t, (β j t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) • reduction (z t).expansion := fun j =>
    reduction_expansion_eq_sum_of_residue_eq hA (W' j) (hW'1 j) z hz1 (β j) (by
      rw [show residue (W' j).value = g j from rfl, hgβ j]; simp only [hzr])
  have h0red : reduction (W' 0).expansion = 1 := by
    simp only [W', Fin.cons_zero, CoeffFieldCombination.one_expansion]
    rw [show (1 : MvPowerSeries (Fin m) P) = C 1 from rfl, reduction_C, residue_one, map_one]
  have hsuc : ∀ i, reduction (W' i.succ).expansion = reduction (w i).expansion := fun i => by simp only [W', Fin.cons_succ]
  have hE : ∑ t, (β 0 t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) • reduction (z t).expansion = ∑ t, (∑ i, lm i * β i.succ t) • reduction (z t).expansion := by
    rw [← hredW 0, h0red, h1]
    simp_rw [← hsuc, hredW, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hcoef : ∀ t, (β 0 t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) = ∑ i, lm i * β i.succ t := by
    have := Fintype.linearIndependent_iff.1 hliE (fun t => (β 0 t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) - ∑ i, lm i * β i.succ t)
      (by simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, hE, sub_self])
    intro t; exact sub_eq_zero.1 (this t)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap κ (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (LinearMap.ker_eq_bot.2 (algebraMap κ (Desingularization.NonarchimedeanAnalysis.NormResidueField P)).injective)
  have hπc : ∀ c : κ, π (c : Desingularization.NonarchimedeanAnalysis.NormResidueField P) = c := fun c => by
    have := LinearMap.congr_fun hπ c; exact this
  set xb : Fin d → κ := fun i => π (lm i) with hxb
  have hβ0 : ∀ t, β 0 t = ∑ i, xb i * β i.succ t := fun t => by
    have := congrArg π (hcoef t)
    rw [hπc, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show lm i * (β i.succ t : Desingularization.NonarchimedeanAnalysis.NormResidueField P) = β i.succ t • lm i from by rw [mul_comm]; rfl, map_smul,
      smul_eq_mul, mul_comm]
  have hg0 : g 0 = 1 := by simp only [g, W', Fin.cons_zero, CoeffFieldCombination.one_value, residue_one]
  have hrel : ∑ i, (xb i : Desingularization.NonarchimedeanAnalysis.NormResidueField P) * g i.succ = 1 := by
    rw [← hg0, hgβ 0]
    simp_rw [hgβ, Finset.mul_sum, hβ0]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  choose x hxK hx1 hxr using fun i => mem_unitBallResidueSubfield.1 (xb i).2
  refine ⟨x, hxK, hx1, ?_⟩
  rw [residue_sum _ _ fun i _ => by rw [norm_mul]; nlinarith [hx1 i, hw1 i, norm_nonneg (x i), norm_nonneg (w i).value],
    ← hrel]
  exact Finset.sum_congr rfl fun i _ => by rw [residue_mul (hx1 i) (hw1 i), hxr]; rfl

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
