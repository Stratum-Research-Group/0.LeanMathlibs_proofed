import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TruncatedTaylorSeries
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorRootBound
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

lemma norm_le_bound (J : Fin j →₀ ℕ) : ∀ i, J i < p ^ (J.degree + 1) := fun i => by
  have h1 := Nat.lt_pow_self (n := J.degree + 1) hp.out.one_lt
  have h2 := Finsupp.le_degree i J
  omega

lemma coeff_pow_of_lt (N : ℕ) (Q : series j P) (J : Fin j →₀ ℕ) (hJ : ∀ i, J i < p ^ N) (h0 : J ≠ 0) :
    coeff J (Q ^ p ^ N) = 0 := by
  have := Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness.coeff_mul_pow_ringChar (p := p) N (1 : series j P) Q J hJ
  rw [one_mul] at this
  rw [this, coeff_one, if_neg h0, zero_mul]

lemma isRoot_initial (T : ReductionSetting p η n n' j) : ∀ N : ℕ, ∀ x ∈ T.P₀, ∃ y ∈ T.P₀, y ^ p ^ N = x
  | 0 => fun x hx => ⟨x, hx, by simp⟩
  | N + 1 => fun x hx => by
    obtain ⟨y, hy, rfl⟩ := isRoot_initial T N x hx
    obtain ⟨z, hz, rfl⟩ := T.P₀_perf y hy
    exact ⟨z, hz, by rw [← pow_mul, ← pow_succ']⟩

theorem taylor_C (T : ReductionSetting p η n n' j) (tay' : T.K' →+* series j P)
    (htc : ∀ x, constantCoeff (tay' x) = x) (x : T.K') (hx : (x : P) ∈ T.P₀) :
    tay' x = C (x : P) := by
  ext J
  by_cases h0 : J = 0
  · subst h0; rw [coeff_zero_eq_constantCoeff_apply, htc, coeff_zero_C]
  · obtain ⟨y, hy, hyx⟩ := isRoot_initial T (J.degree + 1) _ hx
    have e : x = (⟨y, T.le₁ hy⟩ : T.K') ^ p ^ (J.degree + 1) := Subtype.ext (by simp [hyx])
    rw [e, map_pow, coeff_pow_of_lt _ _ J (norm_le_bound J) h0, coeff_C, if_neg h0]

theorem taylor_mem (T : ReductionSetting p η n n' j) (tay' : T.K' →+* series j P)
    (htc : ∀ x, constantCoeff (tay' x) = x) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
    (x : T.K') (J : Fin j →₀ ℕ) : coeff J (tay' x) ∈ T.K' := by
  have : CharP T.K' p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff P p x]
    exact ⟨fun h => by simpa using congrArg Subtype.val h, fun h => Subtype.ext (by simpa using h)⟩⟩
  have hx := Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness.decomposition_unique (p := p) T.u T.opb J.degree x
  have hmon : ∀ e : Fin j → ℕ, tay' (Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness.monomial T.u e) =
      map T.K'.subtype (Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness.PowerIndex T.u e) := by
    intro e
    simp [Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness.monomial, Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness.PowerIndex, map_prod, map_pow, htu]
  rw [hx, map_sum, map_sum]
  refine T.K'.sum_mem fun I _ => ?_
  rw [map_mul, map_pow, hmon, Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness.coeff_mul_pow_ringChar (p := p) (J.degree + 1) _ _ J (norm_le_bound J),
    htc, coeff_map]
  exact T.K'.mul_mem (SetLike.coe_mem _) (T.K'.pow_mem (SetLike.coe_mem _) _)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorRootBound
