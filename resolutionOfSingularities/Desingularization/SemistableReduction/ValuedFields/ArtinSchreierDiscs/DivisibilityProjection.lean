import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuedFieldExtensions.NormNatCast
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ExpandExponentMap
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

noncomputable def projection (p : ℕ) (hp : 0 < p) [IsAlgClosed P] (x : P) : P :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x hp)

lemma projection_pow {p : ℕ} (hp : 0 < p) [IsAlgClosed P] (x : P) : projection p hp x ^ p = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hp)

lemma norm_projection_le {p : ℕ} (hp : 0 < p) [IsAlgClosed P] (x : P) {S : ℝ} (hS : ‖x‖ ≤ S) :
    ‖projection p hp x‖ ≤ max 1 S := by
  by_cases h : ‖projection p hp x‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · push Not at h
    have : ‖projection p hp x‖ ≤ ‖projection p hp x‖ ^ p := le_self_pow₀ h.le (by omega)
    rw [← norm_pow, projection_pow] at this
    exact this.trans (hS.trans (le_max_right _ _))

lemma exists_smul_of_dvd {p : ℕ} (hp : 0 < p) (K : Fin n →₀ ℕ) (hK : ∀ l, p ∣ K l) :
    ∃ J, p • J = K := by
  refine ⟨Finsupp.mapRange (fun x => x / p) (by simp) K, ?_⟩
  ext l; simp [Nat.mul_div_cancel' (hK l)]

lemma exponentMap_single (p : ℕ) (hp : 1 ≤ p) (i : Fin n) : structureIdeal p i (Finsupp.single i 1) = p • Finsupp.single i 1 := by
  classical
  ext t; rw [exponentMap_apply hp]
  by_cases ht : t = i
  · subst ht; simp
  · simp [ht, Finsupp.single_apply, Ne.symm ht]

variable {p : ℕ} [Fact p.Prime] [CharP P p] {F : GlobalFrames.series n P} {i : Fin n}
  {c0 : Fin n → GlobalFrames.series n P} {g : GlobalFrames.series n P}

lemma dvd_of_norm_lt_one (hg : g ^ p = subst (witness p i) (subst c0 F)) (J : Fin n →₀ ℕ) (l : Fin n) (hl : l ≠ i)
    (hJ : ¬ p ∣ J l) : coeff J (subst c0 F) = 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [← coeff_subst_expand hp1, ← hg]
  apply coeff_pow_of_not_dvd p g (i := l)
  rwa [exponentMap_apply hp1, if_neg hl]

lemma norm_le_of_dvd (hg : g ^ p = subst (witness p i) (subst c0 F)) :
    coeff (Finsupp.single i 1) (subst c0 F) = coeff (Finsupp.single i 1) g ^ p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [← coeff_subst_expand hp1, ← hg, exponentMap_single p hp1, coeff_pow_smul]

lemma dvd_pow_of_dvd {k : Type u} [Field k] [Algebra k P] [CharP k p] (hP : LargeAction k P) (hF : IsBounded F)
    (hc0 : ∀ m, IntegralityCondition (c0 m) ∧ constantCoeff (c0 m) = 0) {B : ℝ} (hB : 0 ≤ B)
    (hHN : ∀ l I, ‖coeff I (pairing l F)‖ ≤ B) (J : Fin n →₀ ℕ) (hJ : ¬ p ∣ J i) :
    ‖coeff J (subst c0 F)‖ ≤ B := by
  classical
  have : CompleteSpace P := HullDynamics.FiberHomeomorphism.isComplete_of_sphericallyComplete hP.sph
  have hJi : 1 ≤ J i := by
    rcases Nat.eq_zero_or_pos (J i) with h | h
    · exact absurd (h ▸ dvd_zero p) hJ
    · exact h
  set K := J - Finsupp.single i 1 with hK
  have hKJ : K + Finsupp.single i 1 = J := by
    apply tsub_add_cancel_of_le
    intro t; by_cases ht : t = i
    · subst ht; simpa using hJi
    · simp [Finsupp.single_apply, Ne.symm ht]
  have hKi : K i + 1 = J i := by
    have := congrArg (fun L => L i) hKJ; simpa using this
  have hcoef : coeff K (pairing i (subst c0 F)) = ((J i : ℕ) : P) * coeff J (subst c0 F) := by
    rw [SeriesComposition.coeff_pderiv, hKJ, hKi]
  have hnorm : ‖((J i : ℕ) : P)‖ = 1 := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension.norm_natCast_of_not_dvd p hJ
  have hadm : SeriesComposition.IsAdmissible 0 c0 := fun m => ⟨(hc0 m).1, by rw [(hc0 m).2, norm_zero]⟩
  have h0 : ∀ m, constantCoeff (c0 m) = 0 := fun m => (hc0 m).2
  have hpd := SeriesComposition.pderiv_comp hadm le_rfl zero_lt_one hF i
  rw [SeriesComposition.comp_eq_subst h0] at hpd
  have key : ‖coeff K (pairing i (subst c0 F))‖ ≤ B := by
    rw [hpd, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun j _ => ?_
    rw [SeriesComposition.comp_eq_subst h0]
    have h2 := SeriesComposition.norm_coeff_mul_le hB zero_le_one
      (norm_coeff_subst_le h0 (fun m => (hc0 m).1) hB (hHN j))
      (SeriesComposition.isIntegral_pderiv (hc0 j).1 i) K
    simpa using h2
  rw [hcoef, norm_mul, hnorm, one_mul] at key
  exact key

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation
