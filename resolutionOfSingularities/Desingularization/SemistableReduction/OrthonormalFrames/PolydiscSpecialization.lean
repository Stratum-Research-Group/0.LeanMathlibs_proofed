import Desingularization.SemistableReduction.OrthonormalFrames.OrbitProductCoefficients
open Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.PerfectClosureApproximation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

def restrictedSubring (P : Subfield H) (m : ℕ) : Subring (MvPowerSeries (Fin m) P) where
  carrier := {c | IsRestricted c}
  mul_mem' := fun ha hb => isRestricted_mul ha hb
  one_mem' := by simpa using isRestricted_C (σ := Fin m) (1 : P)
  add_mem' := fun ha hb => isRestricted_add ha hb
  zero_mem' := fun δ hδ => by simp [not_le.2 hδ]
  neg_mem' := fun ha => isRestricted_neg ha

noncomputable def evalAtPoint (hG : AffinoidFrames.IsGaussVariables P w) : restrictedSubring P m →+* H where
  toFun c := Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c.1)
  map_one' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' a b := by
    simp only [Subring.coe_mul, map_mul]
    exact evalAt_mul_of_isRestricted hG.1 (isRestr_map_subtype _ a.2) (isRestr_map_subtype _ b.2)
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' a b := by
    simp only [Subring.coe_add, map_add]
    exact evalAt_add_of_isRestricted hG.1 (isRestr_map_subtype _ a.2) (isRestr_map_subtype _ b.2)

lemma evalAtPoint_apply (hG : AffinoidFrames.IsGaussVariables P w) (c : restrictedSubring P m) :
    evalAtPoint hG c = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c.1) := rfl

lemma evalAtPoint_injective (hG : AffinoidFrames.IsGaussVariables P w) : Function.Injective (evalAtPoint hG) := by
  intro a b h
  have h2 := eq_of_evalAt_eq P w hG (isRestr_map_subtype _ a.2) (isRestr_map_subtype _ b.2)
    (fun J => by rw [MvPowerSeries.coeff_map]; exact Subtype.prop _)
    (fun J => by rw [MvPowerSeries.coeff_map]; exact Subtype.prop _) h
  apply Subtype.ext
  ext I
  have := congrArg (MvPowerSeries.coeff I) h2
  simp only [MvPowerSeries.coeff_map] at this
  exact this

variable [CompleteSpace P]

noncomputable def evalUnitPolydisc (ω : Fin m → P) (hω : ∀ l, ‖ω l‖ ≤ 1) : restrictedSubring P m →+* P where
  toFun c := Desingularization.NonarchimedeanAnalysis.evalTsum ω c.1
  map_one' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' c d := evalAt_mul_of_isRestricted hω c.2 d.2
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' c d := evalAt_add_of_isRestricted hω c.2 d.2

noncomputable def specialization (hG : AffinoidFrames.IsGaussVariables P w) (ω : Fin m → P) (hω : ∀ l, ‖ω l‖ ≤ 1) :
    (evalAtPoint hG).range →+* P :=
  (evalUnitPolydisc ω hω).comp (RingEquiv.ofBijective (evalAtPoint hG).rangeRestrict
    ⟨fun a b h => evalAtPoint_injective hG (congrArg Subtype.val h),
      (evalAtPoint hG).rangeRestrict_surjective⟩).symm.toRingHom

lemma specialization_apply (hG : AffinoidFrames.IsGaussVariables P w) (ω : Fin m → P) (hω : ∀ l, ‖ω l‖ ≤ 1) (c : restrictedSubring P m)
    (h : evalAtPoint hG c ∈ (evalAtPoint hG).range) : specialization hG ω hω ⟨evalAtPoint hG c, h⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum ω c.1 := by
  unfold specialization
  rw [RingHom.comp_apply]
  have : (RingEquiv.ofBijective (evalAtPoint hG).rangeRestrict
      ⟨fun a b h => evalAtPoint_injective hG (congrArg Subtype.val h),
        (evalAtPoint hG).rangeRestrict_surjective⟩).symm ⟨evalAtPoint hG c, h⟩ = c := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [this]; rfl

end

section
variable {H : Type u} [CommRing H] (T : Subring H)

noncomputable def liftOfCoeffMem (F : H[X]) : T[X] := by
  classical
  exact ∑ i ∈ Finset.range (F.natDegree + 1),
    monomial i (if h : F.coeff i ∈ T then (⟨_, h⟩ : T) else 0)

lemma liftOfCoeffMem_map_subtype (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) : (liftOfCoeffMem T F).map T.subtype = F := by
  classical
  apply Polynomial.ext
  intro i
  rw [coeff_map, liftOfCoeffMem, finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  by_cases hi : i ≤ F.natDegree
  · rw [Finset.sum_eq_single i]
    · simp [hF i]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h
  · rw [Finset.sum_eq_zero]
    · simp [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    · intro b hb
      have : b ≠ i := by
        intro e; rw [Finset.mem_range] at hb; omega
      simp [this]

lemma coeff_liftOfCoeffMem (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) (i : ℕ) :
    (liftOfCoeffMem T F).coeff i = ⟨F.coeff i, hF i⟩ := by
  apply Subtype.ext
  have := congrArg (fun G : H[X] => G.coeff i) (liftOfCoeffMem_map_subtype T F hF)
  simpa [coeff_map] using this

lemma natDegree_liftOfCoeffMem (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) :
    (liftOfCoeffMem T F).natDegree = F.natDegree := by
  conv_rhs => rw [← liftOfCoeffMem_map_subtype T F hF]
  exact (natDegree_map_eq_of_injective Subtype.val_injective _).symm

end
end Desingularization.SemistableReduction.AffinoidFrames.PerfectClosureApproximation
