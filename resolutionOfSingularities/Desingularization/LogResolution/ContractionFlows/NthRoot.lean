import Desingularization.LogResolution.ContractionFlows.SubstPowVarExponent
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

noncomputable def nthRoot (p : ℕ) (hp : 0 < p) [IsAlgClosed P] (x : P) : P :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x hp)

lemma nthRoot_pow {p : ℕ} (hp : 0 < p) [IsAlgClosed P] (x : P) : nthRoot p hp x ^ p = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hp)

lemma norm_nthRoot_le_max {p : ℕ} (hp : 0 < p) [IsAlgClosed P] (x : P) {S : ℝ} (hS : ‖x‖ ≤ S) :
    ‖nthRoot p hp x‖ ≤ max 1 S := by
  by_cases h : ‖nthRoot p hp x‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · push Not at h
    have hle : ‖nthRoot p hp x‖ ≤ ‖nthRoot p hp x‖ ^ p := le_self_pow₀ h.le (by omega)
    rw [← norm_pow, nthRoot_pow] at hle
    exact hle.trans (hS.trans (le_max_right _ _))

lemma exists_smul_eq_of_dvd {p : ℕ} (hp : 0 < p) (K : Fin n →₀ ℕ) (hK : ∀ l, p ∣ K l) :
    ∃ J, p • J = K := by
  refine ⟨Finsupp.mapRange (fun x => x / p) (by simp) K, ?_⟩
  ext l
  simp [Nat.mul_div_cancel' (hK l)]

lemma substPowVarExponent_single_self (p : ℕ) (hp : 1 ≤ p) (i : Fin n) : substPowVarExponent p i (Finsupp.single i 1) = p • Finsupp.single i 1 := by
  classical
  ext t
  rw [substPowVarExponent_apply hp]
  by_cases ht : t = i
  · subst ht
    simp
  · simp [ht, Finsupp.single_apply, Ne.symm ht]

variable {p : ℕ} [Fact p.Prime] [CharP P p] {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {i : Fin n}
  {c0 : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}

lemma coeff_subst_eq_zero_of_not_dvd_of_pow_eq (hg : g ^ p = subst (substPowVar p i) (subst c0 F)) (J : Fin n →₀ ℕ) (l : Fin n) (hl : l ≠ i)
    (hJ : ¬ p ∣ J l) : coeff J (subst c0 F) = 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [← coeff_substPowVarExponent_subst_substPowVar hp1, ← hg]
  apply coeff_pow_eq_zero_of_not_dvd p g (i := l)
  rwa [substPowVarExponent_apply hp1, if_neg hl]

lemma coeff_single_subst_eq_pow_of_pow_eq (hg : g ^ p = subst (substPowVar p i) (subst c0 F)) :
    coeff (Finsupp.single i 1) (subst c0 F) = coeff (Finsupp.single i 1) g ^ p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [← coeff_substPowVarExponent_subst_substPowVar hp1, ← hg, substPowVarExponent_single_self p hp1, coeff_smul_pow]

lemma norm_coeff_subst_le_of_not_dvd {k : Type u} [Field k] [Algebra k P] [CharP k p] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    (hc0 : ∀ m, CoeffNormLeOne (c0 m) ∧ constantCoeff (c0 m) = 0) {B : ℝ} (hB : 0 ≤ B)
    (hHN : ∀ l I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l F)‖ ≤ B) (J : Fin n →₀ ℕ) (hJ : ¬ p ∣ J i) :
    ‖coeff J (subst c0 F)‖ ≤ B := by
  classical
  have : CompleteSpace P := FiberSystems.GenericTaylorFiberSystem.completeSpace_of_sphericallyComplete hP.sph
  have hJi : 1 ≤ J i := by
    rcases Nat.eq_zero_or_pos (J i) with h | h
    · exact absurd (h ▸ dvd_zero p) hJ
    · exact h
  set K := J - Finsupp.single i 1 with hK
  have hKJ : K + Finsupp.single i 1 = J := by
    apply tsub_add_cancel_of_le
    intro t
    by_cases ht : t = i
    · subst ht
      simpa using hJi
    · simp [Finsupp.single_apply, Ne.symm ht]
  have hKi : K i + 1 = J i := by
    have := congrArg (fun L => L i) hKJ
    simpa using this
  have hcoef : coeff K (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (subst c0 F)) = ((J i : ℕ) : P) * coeff J (subst c0 F) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, hKJ, hKi]
  have hnorm : ‖((J i : ℕ) : P)‖ = 1 := by
    have h1 : ((J i : ℕ) : P) = algebraMap k P ((J i : ℕ) : k) := by rw [map_natCast]
    rw [h1]
    apply hP.triv
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact hJ
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 c0 := fun m => ⟨(hc0 m).1, by rw [(hc0 m).2, norm_zero]⟩
  have h0 : ∀ m, constantCoeff (c0 m) = 0 := fun m => (hc0 m).2
  have hpd := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hadm le_rfl zero_lt_one hF i
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0] at hpd
  have key : ‖coeff K (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (subst c0 F))‖ ≤ B := by
    rw [hpd, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun j _ => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hB zero_le_one
      (norm_coeff_subst_le h0 (fun m => (hc0 m).1) hB (hHN j))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (hc0 j).1 i) K
    simpa using h2
  rw [hcoef, norm_mul, hnorm, one_mul] at key
  exact key

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution
