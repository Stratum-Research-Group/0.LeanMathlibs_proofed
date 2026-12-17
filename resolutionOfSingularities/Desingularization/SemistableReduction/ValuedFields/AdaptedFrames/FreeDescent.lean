import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.WeightIdeal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExtensionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.Smallness A)
include hA

theorem descent {d : ℕ} (w : Fin d → S.Representation) (hw1 : ∀ i, ‖(w i).coordinate‖ ≤ 1) (lm : Fin d → residue P)
    (h1 : (1 : MvPolynomial (Fin m) (residue P)) = ∑ i, lm i • reducedSeries (w i).basisElement) :
    ∃ x : Fin d → P, (∀ i, x i ∈ S.K') ∧ (∀ i, ‖x i‖ ≤ 1) ∧ residueElement (∑ i, x i * (w i).coordinate) = 1 := by
  classical
  set κ := residueField S.K'
  set W' : Fin (d + 1) → S.Representation := Fin.cons (Representation.one S) w with hW'
  have hW'1 : ∀ j, ‖(W' j).coordinate‖ ≤ 1 := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [W', Fin.cons_zero, Representation.one_y, norm_one, le_refl]
    · simp only [W', Fin.cons_succ]; exact hw1 i
  set g : Fin (d + 1) → residue P := fun j => residueElement (W' j).coordinate with hg
  set V : Submodule κ (residue P) := Submodule.span κ (Set.range g)
  haveI : FiniteDimensional κ V := FiniteDimensional.span_of_finite κ (Set.finite_range g)
  set b := Module.Basis.ofVectorSpace κ V
  set e := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex κ V)
  set N := Fintype.card (Module.Basis.ofVectorSpaceIndex κ V)
  set bt : Fin N → residue P := fun t => (b (e.symm t) : residue P) with hbt
  have hγ : ∀ t, ∃ γ : Fin (d + 1) → κ, ∑ j, γ j • g j = bt t := fun t =>
    (Submodule.mem_span_range_iff_exists_fun κ).1 (b (e.symm t)).2
  choose γ hγ using hγ
  have hγl : ∀ t j, ∃ x ∈ S.K', ‖x‖ ≤ 1 ∧ residueElement x = (γ t j : residue P) := fun t j => mem_residue.1 (γ t j).2
  choose γt hγK hγ1 hγr using hγl
  set z : Fin N → S.Representation := fun t => Representation.linearMap (γt t) (hγK t) W'
  have hz1 : ∀ t, ‖(z t).coordinate‖ ≤ 1 := fun t => by
    simp only [z, Representation.linear_y]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
      rw [norm_mul]; nlinarith [hγ1 t j, hW'1 j, norm_nonneg (γt t j), norm_nonneg (W' j).coordinate]
  have hzr : ∀ t, residueElement (z t).coordinate = bt t := fun t => by
    simp only [z, Representation.linear_y]
    rw [reduction_sum _ _ fun j _ => by
      rw [norm_mul]; nlinarith [hγ1 t j, hW'1 j, norm_nonneg (γt t j), norm_nonneg (W' j).coordinate], ← hγ t]
    exact Finset.sum_congr rfl fun j _ => by rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators.reduction_mul (hγ1 t j) (hW'1 j), hγr]; rfl
  have hli : LinearIndependent κ (fun t => residueElement (z t).coordinate) := by
    have h0 : LinearIndependent κ (fun i => (b i : residue P)) :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have h2 := h0.comp e.symm e.symm.injective
    convert h2 using 1
    funext t; exact hzr t
  have hliE := linearIndependent_reduction hA z hz1 hli
  have hgV : ∀ j, g j ∈ V := fun j => Submodule.subset_span ⟨j, rfl⟩
  set β : Fin (d + 1) → Fin N → κ := fun j t => b.repr ⟨g j, hgV j⟩ (e.symm t) with hβdef
  have hgβ : ∀ j, g j = ∑ t, (β j t : residue P) * bt t := fun j => by
    have := congrArg Subtype.val (b.sum_repr ⟨g j, hgV j⟩)
    rw [Submodule.coe_sum] at this
    change ∑ i, ((b.repr ⟨g j, hgV j⟩ i • b i : V) : residue P) = g j at this
    rw [← this, ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun t _ => by rw [Submodule.coe_smul]; rfl
  have hredW : ∀ j, reducedSeries (W' j).basisElement = ∑ t, (β j t : residue P) • reducedSeries (z t).basisElement := fun j =>
    reduction_relation hA (W' j) (hW'1 j) z hz1 (β j) (by
      rw [show residueElement (W' j).coordinate = g j from rfl, hgβ j]; simp only [hzr])
  have h0red : reducedSeries (W' 0).basisElement = 1 := by
    simp only [W', Fin.cons_zero, Representation.one_e]
    rw [show (1 : MvPowerSeries (Fin m) P) = C 1 from rfl, seriesReduction_C, reduction_one, map_one]
  have hsuc : ∀ i, reducedSeries (W' i.succ).basisElement = reducedSeries (w i).basisElement := fun i => by simp only [W', Fin.cons_succ]
  have hE : ∑ t, (β 0 t : residue P) • reducedSeries (z t).basisElement = ∑ t, (∑ i, lm i * β i.succ t) • reducedSeries (z t).basisElement := by
    rw [← hredW 0, h0red, h1]
    simp_rw [← hsuc, hredW, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hcoef : ∀ t, (β 0 t : residue P) = ∑ i, lm i * β i.succ t := by
    have := Fintype.linearIndependent_iff.1 hliE (fun t => (β 0 t : residue P) - ∑ i, lm i * β i.succ t)
      (by simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, hE, sub_self])
    intro t; exact sub_eq_zero.1 (this t)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap κ (residue P))
    (LinearMap.ker_eq_bot.2 (algebraMap κ (residue P)).injective)
  have hπc : ∀ c : κ, π (c : residue P) = c := fun c => by
    have := LinearMap.congr_fun hπ c; exact this
  set xb : Fin d → κ := fun i => π (lm i) with hxb
  have hβ0 : ∀ t, β 0 t = ∑ i, xb i * β i.succ t := fun t => by
    have := congrArg π (hcoef t)
    rw [hπc, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show lm i * (β i.succ t : residue P) = β i.succ t • lm i from by rw [mul_comm]; rfl, map_smul,
      smul_eq_mul, mul_comm]
  have hg0 : g 0 = 1 := by simp only [g, W', Fin.cons_zero, Representation.one_y, reduction_one]
  have hrel : ∑ i, (xb i : residue P) * g i.succ = 1 := by
    rw [← hg0, hgβ 0]
    simp_rw [hgβ, Finset.mul_sum, hβ0]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  choose x hxK hx1 hxr using fun i => mem_residue.1 (xb i).2
  refine ⟨x, hxK, hx1, ?_⟩
  rw [reduction_sum _ _ fun i _ => by rw [norm_mul]; nlinarith [hx1 i, hw1 i, norm_nonneg (x i), norm_nonneg (w i).coordinate],
    ← hrel]
  exact Finset.sum_congr rfl fun i _ => by rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators.reduction_mul (hx1 i) (hw1 i), hxr]; rfl

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
