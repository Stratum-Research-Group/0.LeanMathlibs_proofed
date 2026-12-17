import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.OrbitProductPower
open Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

def baseRing (P : Subfield H) (m : ℕ) : Subring (MvPowerSeries (Fin m) P) where
  carrier := {c | IsRestricted c}
  mul_mem' := fun ha hb => isRestricted_mul ha hb
  one_mem' := by simpa using isRestricted_C (σ := Fin m) (1 : P)
  add_mem' := fun ha hb => isRestricted_add ha hb
  zero_mem' := fun δ hδ => by simp [not_le.2 hδ]
  neg_mem' := fun ha => isRestricted_neg ha

noncomputable def evaluation (hG : AffineSemistableModels.GaussLemma P w) : baseRing P m →+* H where
  toFun c := evalAt w (MvPowerSeries.map P.subtype c.1)
  map_one' := by simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_one]
  map_mul' a b := by
    simp only [Subring.coe_mul, _root_.map_mul]
    exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_mul hG.1 (isRestricted_subtype _ a.2) (isRestricted_subtype _ b.2)
  map_zero' := by simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_zero]
  map_add' a b := by
    simp only [Subring.coe_add, _root_.map_add]
    exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_add hG.1 (isRestricted_subtype _ a.2) (isRestricted_subtype _ b.2)

lemma evalMap_apply (hG : AffineSemistableModels.GaussLemma P w) (c : baseRing P m) :
    evaluation hG c = evalAt w (MvPowerSeries.map P.subtype c.1) := rfl

lemma evalMap_injective (hG : AffineSemistableModels.GaussLemma P w) : Function.Injective (evaluation hG) := by
  intro a b h
  have h2 := tateAlgebra_expansion_unique P w hG (isRestricted_subtype _ a.2) (isRestricted_subtype _ b.2)
    (fun J => by rw [MvPowerSeries.coeff_map]; exact Subtype.prop _)
    (fun J => by rw [MvPowerSeries.coeff_map]; exact Subtype.prop _) h
  apply Subtype.ext
  ext I
  have hI := congrArg (MvPowerSeries.coeff I) h2
  simp only [MvPowerSeries.coeff_map] at hI
  exact hI

variable [CompleteSpace P]

noncomputable def evalIntegers (ω : Fin m → P) (hω : ∀ l, ‖ω l‖ ≤ 1) : baseRing P m →+* P where
  toFun c := evalAt ω c.1
  map_one' := by simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_one]
  map_mul' c d := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_mul hω c.2 d.2
  map_zero' := by simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_zero]
  map_add' c d := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_add hω c.2 d.2

noncomputable def specialization (hG : AffineSemistableModels.GaussLemma P w) (ω : Fin m → P) (hω : ∀ l, ‖ω l‖ ≤ 1) :
    (evaluation hG).range →+* P :=
  (evalIntegers ω hω).comp (RingEquiv.ofBijective (evaluation hG).rangeRestrict
    ⟨fun a b h => evalMap_injective hG (congrArg Subtype.val h),
      (evaluation hG).rangeRestrict_surjective⟩).symm.toRingHom

lemma specialize_apply (hG : AffineSemistableModels.GaussLemma P w) (ω : Fin m → P) (hω : ∀ l, ‖ω l‖ ≤ 1) (c : baseRing P m)
    (h : evaluation hG c ∈ (evaluation hG).range) : specialization hG ω hω ⟨evaluation hG c, h⟩ = evalAt ω c.1 := by
  unfold specialization
  rw [RingHom.comp_apply]
  have key : (RingEquiv.ofBijective (evaluation hG).rangeRestrict
      ⟨fun a b h => evalMap_injective hG (congrArg Subtype.val h),
        (evaluation hG).rangeRestrict_surjective⟩).symm ⟨evaluation hG c, h⟩ = c := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [key]; rfl

end

section
variable {H : Type u} [CommRing H] (T : Subring H)

noncomputable def lift (F : H[X]) : T[X] := by
  classical
  exact ∑ i ∈ Finset.range (F.natDegree + 1),
    Polynomial.monomial i (if h : F.coeff i ∈ T then (⟨_, h⟩ : T) else 0)

lemma lift_map (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) : (lift T F).map T.subtype = F := by
  classical
  apply Polynomial.ext
  intro i
  rw [coeff_map, lift, finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  by_cases hi : i ≤ F.natDegree
  · rw [Finset.sum_eq_single i]
    · simp [hF i]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h
  · rw [Finset.sum_eq_zero]
    · simp [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    · intro b hb
      have hbi : b ≠ i := by
        intro e; rw [Finset.mem_range] at hb; omega
      simp [hbi]

lemma coeff_lift (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) (i : ℕ) :
    (lift T F).coeff i = ⟨F.coeff i, hF i⟩ := by
  apply Subtype.ext
  have hc := congrArg (fun G : H[X] => G.coeff i) (lift_map T F hF)
  simpa [coeff_map] using hc

lemma natDegree_lift (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) :
    (lift T F).natDegree = F.natDegree := by
  conv_rhs => rw [← lift_map T F hF]
  exact (natDegree_map_eq_of_injective Subtype.val_injective _).symm

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields
