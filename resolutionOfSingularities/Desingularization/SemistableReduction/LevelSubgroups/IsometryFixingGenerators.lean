import Desingularization.SemistableReduction.LevelSubgroups.ExpansionNormEstimate
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}

noncomputable def evalFiberAlgHom (Y : LevelData p η t j hj κ) {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ ≤ 1) :
    Y.S.M →ₐ[k] P :=
  haveI := completeSpace_of_levelData Y
  { toFun := fun h => Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)
    map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one z
    map_mul' := fun x y => by
      simp only [map_mul]; exact Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.evalAt_mul_of_isRestricted hz (Y.Hj.restr x) (Y.Hj.restr y)
    map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero z
    map_add' := fun x y => by
      simp only [map_add]; exact Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.evalAt_add_of_isRestricted hz (Y.Hj.restr x) (Y.Hj.restr y)
    commutes' := fun c => by
      simp only [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C z _ }

lemma evalFiberAlgHom_apply (Y : LevelData p η t j hj κ) {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ ≤ 1) (h : Y.S.M) :
    evalFiberAlgHom Y hz h = Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) := rfl

lemma evalAt_zero_expansion (Y : LevelData p η t j hj κ) (h : Y.S.M) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin (n - j) → P) (Y.Hj.ex h) = η h := by
  rw [evalAt_zero_eq_constantCoeff, Y.Hj.const]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}

theorem eq_one_of_isometry_of_fixes_generators (U : FrameSetting k p η j) (L : Subfield P)
    (hAA : (U.AA : Set P) = closure (Subring.closure ((L : Set P) ∪ Set.range η) : Set P))
    (δ : U.AA ≃+* U.AA) (hiso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖)
    (hfixη : ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩) (hfixL : ∀ y : U.AA, (y : P) ∈ L → δ y = y) :
    δ = 1 := by
  have hsubA : ∀ x ∈ Subring.closure ((L : Set P) ∪ Set.range η), x ∈ U.AA := fun x hx => by
    rw [← SetLike.mem_coe, hAA]; exact subset_closure hx
  let Fx : Subring P :=
    { carrier := {x | ∃ hx : x ∈ U.AA, ((δ ⟨x, hx⟩ : U.AA) : P) = x}
      mul_mem' := by
        rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
        refine ⟨U.AA.mul_mem ha hb, ?_⟩
        have := map_mul δ ⟨a, ha⟩ ⟨b, hb⟩
        rw [show (⟨a * b, U.AA.mul_mem ha hb⟩ : U.AA) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, this]
        push_cast; rw [hda, hdb]
      one_mem' := ⟨U.AA.one_mem, by
        rw [show (⟨1, U.AA.one_mem⟩ : U.AA) = 1 from rfl, map_one]; rfl⟩
      add_mem' := by
        rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
        refine ⟨U.AA.add_mem ha hb, ?_⟩
        have := map_add δ ⟨a, ha⟩ ⟨b, hb⟩
        rw [show (⟨a + b, U.AA.add_mem ha hb⟩ : U.AA) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, this]
        push_cast; rw [hda, hdb]
      zero_mem' := ⟨U.AA.zero_mem, by
        rw [show (⟨0, U.AA.zero_mem⟩ : U.AA) = 0 from rfl, map_zero]; rfl⟩
      neg_mem' := by
        rintro a ⟨ha, hda⟩
        refine ⟨U.AA.neg_mem ha, ?_⟩
        have := map_neg δ ⟨a, ha⟩
        rw [show (⟨-a, U.AA.neg_mem ha⟩ : U.AA) = -⟨a, ha⟩ from rfl, this]
        push_cast; rw [hda] }
  have hle : Subring.closure ((L : Set P) ∪ Set.range η) ≤ Fx := by
    rw [Subring.closure_le]
    rintro x (hx | ⟨g, rfl⟩)
    · have hxA := hsubA x (Subring.subset_closure (Or.inl hx))
      exact ⟨hxA, by rw [hfixL ⟨x, hxA⟩ hx]⟩
    · exact ⟨U.hL g, by rw [hfixη g]⟩
  have key : ∀ y : U.AA, δ y = y := by
    intro y
    apply Subtype.ext
    by_contra hne
    have hd : 0 < ‖(δ y : P) - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hy : (y : P) ∈ closure (Subring.closure ((L : Set P) ∪ Set.range η) : Set P) := by
      rw [← hAA]; exact y.2
    obtain ⟨b, hb, hyb⟩ := Metric.mem_closure_iff.1 hy _ hd
    obtain ⟨hbA, hδb⟩ := hle hb
    have e1 : ‖(δ y : P) - (δ ⟨b, hbA⟩ : P)‖ = ‖(y : P) - b‖ := by
      have := hiso (y - ⟨b, hbA⟩)
      rw [map_sub] at this; push_cast at this; exact this
    have e2 : (δ y : P) - y = ((δ y : P) - (δ ⟨b, hbA⟩ : P)) + (b - y) := by rw [hδb]; ring
    have : ‖(δ y : P) - y‖ ≤ max ‖(y : P) - b‖ ‖b - (y : P)‖ := by
      rw [e2, ← e1]; exact IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev b, max_self] at this
    rw [dist_eq_norm] at hyb
    linarith
  ext y
  simp [key]

end

end Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
