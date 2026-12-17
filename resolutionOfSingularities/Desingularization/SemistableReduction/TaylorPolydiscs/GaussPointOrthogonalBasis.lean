import Desingularization.SemistableReduction.TaylorPolydiscs.PowerExpansionNorms
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

section
variable {σ : Type} {R : Type u} [Field R] {p : ℕ} [Fact p.Prime] [CharP R p]

lemma vanishesBelowDegree_mul_pow {d : ℕ} {f : MvPowerSeries σ R} (hf : VanishesBelowDegree d f) : ∀ k : ℕ, VanishesBelowDegree (d * k) (f ^ k)
  | 0 => by simpa using vanishesBelowDegree_zero_left (1 : MvPowerSeries σ R)
  | k + 1 => by rw [pow_succ, Nat.mul_succ]; exact (vanishesBelowDegree_mul_pow hf k).mul hf

lemma eq_C_constantCoeff_of_forall_exists_pow_eq (f : MvPowerSeries σ R) (hf : ∀ N, ∃ g, g ^ (p ^ N) = f) :
    f = C (constantCoeff f) := by
  have : CharP (MvPowerSeries σ R) p :=
    charP_of_injective_algebraMap (algebraMap R (MvPowerSeries σ R)).injective p
  have hp := (Fact.out : p.Prime)
  refine eq_of_forall_vanishesBelowDegree_sub fun n => ?_
  obtain ⟨g, hg⟩ := hf n
  set h := g - C (constantCoeff g) with hh
  have h1 : VanishesBelowDegree 1 h := vanishesBelowDegree_one_iff.2 (by simp [hh])
  have hfg : f = C (constantCoeff g) ^ (p ^ n) + h ^ (p ^ n) := by
    rw [← add_pow_char_pow, hh, add_sub_cancel, hg]
  have hc : (C (constantCoeff f) : MvPowerSeries σ R) = C (constantCoeff g) ^ (p ^ n) := by
    rw [← hg, map_pow, map_pow]
  rw [hc, hfg, add_sub_cancel_left]
  have := vanishesBelowDegree_mul_pow h1 (p ^ n)
  rw [one_mul] at this
  exact this.mono (Nat.lt_pow_self hp.one_lt).le
end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {Om : Subfield H} {j : ℕ}
  {x : Fin j → H} {l : ℝ} {p : ℕ} [Fact p.Prime] [CharP H p] [CharP Om p] {lam : H}

theorem isOrthogonalPBasis_div_of_isGaussPoint [CompleteSpace H] (hg : IsGaussPoint Om l x) (hl : 0 < l)
    (hperf : ∀ c : Om, ∃ d : Om, d ^ p = c) (hlamO : lam ∈ Om) (hlaml : ‖lam‖ = l)
    (H₀ : Subfield H) (hH₀ : (H₀ : Set H) = closure (Om ⊔ Subfield.closure (Set.range x) : Subfield H))
    (hu : ∀ m, x m / lam ∈ H₀) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => (⟨x m / lam, hu m⟩ : H₀)) := by
  refine ⟨fun y => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · obtain ⟨a, ha, hy⟩ := exists_eq_sum_pow_of_mem_closure hg hl hperf hlamO hlaml H₀ hH₀ y.2
    refine ⟨fun I => ⟨a I, ha I⟩, Subtype.ext ?_⟩
    rw [hy]; push_cast; rfl
  · have h := norm_pow_le_norm_sum_of_mem_closure hg hl hlamO hlaml H₀ hH₀ (fun I => (a I : H)) (fun I => (a I).2) J
    refine h.trans (le_of_eq ?_)
    show _ = ‖((∑ I, (∏ m, (⟨x m / lam, hu m⟩ : H₀) ^ (I m : ℕ)) * a I ^ p : H₀) : H)‖
    congr 1; push_cast; rfl
  · show ‖x m / lam‖ ≤ 1
    rw [norm_div, hg.1 m, hlaml, div_self hl.ne']
end

end Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius
