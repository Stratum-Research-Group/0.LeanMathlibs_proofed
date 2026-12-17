import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
import Desingularization.LogResolution.IsometricExtensions.TaylorMapCharacterization
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PerfectSubfieldCoefficients
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

lemma apply_lt_pow_degree_succ (J : Fin j →₀ ℕ) : ∀ i, J i < p ^ (J.degree + 1) := fun i => by
  have h1 := Nat.lt_pow_self (n := J.degree + 1) hp.out.one_lt
  have h2 := Finsupp.le_degree i J
  omega

lemma coeff_pow_char_pow_eq_zero_of_lt (N : ℕ) (Q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (J : Fin j →₀ ℕ) (hJ : ∀ i, J i < p ^ N) (h0 : J ≠ 0) :
    coeff J (Q ^ p ^ N) = 0 := by
  have := Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.coeff_mul_pow_char_pow (p := p) N (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) Q J hJ
  rw [one_mul] at this
  rw [this, coeff_one, if_neg h0, zero_mul]

lemma exists_pow_pow_eq_of_mem_perfectSubfield (T : UltrametricSetting p η n n' j) : ∀ N : ℕ, ∀ x ∈ T.P₀, ∃ y ∈ T.P₀, y ^ p ^ N = x
  | 0 => fun x hx => ⟨x, hx, by simp⟩
  | N + 1 => fun x hx => by
    obtain ⟨y, hy, rfl⟩ := exists_pow_pow_eq_of_mem_perfectSubfield T N x hx
    obtain ⟨z, hz, rfl⟩ := T.P₀_perf y hy
    exact ⟨z, hz, by rw [← pow_mul, ← pow_succ']⟩

theorem ringHom_apply_eq_C_of_mem_perfectSubfield (T : UltrametricSetting p η n n' j) (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (htc : ∀ x, constantCoeff (tay' x) = x) (x : T.K') (hx : (x : P) ∈ T.P₀) :
    tay' x = C (x : P) := by
  ext J
  by_cases h0 : J = 0
  · subst h0; rw [coeff_zero_eq_constantCoeff_apply, htc, coeff_zero_C]
  · obtain ⟨y, hy, hyx⟩ := exists_pow_pow_eq_of_mem_perfectSubfield T (J.degree + 1) _ hx
    have e : x = (⟨y, T.le₁ hy⟩ : T.K') ^ p ^ (J.degree + 1) := Subtype.ext (by simp [hyx])
    rw [e, map_pow, coeff_pow_char_pow_eq_zero_of_lt _ _ J (apply_lt_pow_degree_succ J) h0, coeff_C, if_neg h0]

theorem coeff_ringHom_apply_mem_coeffField (T : UltrametricSetting p η n n' j) (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (htc : ∀ x, constantCoeff (tay' x) = x) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
    (x : T.K') (J : Fin j →₀ ℕ) : coeff J (tay' x) ∈ T.K' := by
  have : CharP T.K' p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff P p x]
    exact ⟨fun h => by simpa using congrArg Subtype.val h, fun h => Subtype.ext (by simpa using h)⟩⟩
  have hx := Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.eq_sum_monomial_mul_levelComponents_pow (p := p) T.u T.opb J.degree x
  have hmon : ∀ e : Fin j → ℕ, tay' (Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.monomial T.u e) =
      map T.K'.subtype (Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.addXPow T.u e) := by
    intro e
    simp [Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.monomial, Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.addXPow, map_prod, map_pow, htu]
  rw [hx, map_sum, map_sum]
  refine T.K'.sum_mem fun I _ => ?_
  rw [map_mul, map_pow, hmon, Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.coeff_mul_pow_char_pow (p := p) (J.degree + 1) _ _ J (apply_lt_pow_degree_succ J),
    htc, coeff_map]
  exact T.K'.mul_mem (SetLike.coe_mem _) (T.K'.pow_mem (SetLike.coe_mem _) _)

end
end Desingularization.LogResolution.DeckTransformations.PerfectSubfieldCoefficients
