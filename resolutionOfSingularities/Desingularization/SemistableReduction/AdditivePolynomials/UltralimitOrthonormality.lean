import Desingularization.SemistableReduction.AdditivePolynomials.GrowthUltralimit
open scoped NNReal Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K} (p : ℕ) [hp : Fact p.Prime]

lemma rpow_one_div_le_exp_div_mul_rpow {a μ s τ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hτ : 0 < τ)
    (h : a ≤ Real.exp μ * s) : a ^ (1 / τ) ≤ Real.exp (μ / τ) * s ^ (1 / τ) := by
  calc a ^ (1 / τ) ≤ (Real.exp μ * s) ^ (1 / τ) :=
        Real.rpow_le_rpow ha h (by positivity)
    _ = Real.exp (μ / τ) * s ^ (1 / τ) := by
        rw [Real.mul_rpow (Real.exp_pos μ).le hs, ← Real.exp_mul, mul_one_div]

theorem isOrthonormalPBasis_of_eventually_almost (hc : IsGrowthUltralimit H t U K Rg π) {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Rg)
    (μ : ℕ → ℝ) (hμt : ∀ n, μ n ≤ t n)
    (hμlim : Tendsto (fun n => μ n / t n) U (𝓝 0))
    (hA : ∀ n, IsAlmostOrthonormalPBasis p (fun i => evalRingHom Rg n (w i)) (Real.exp (μ n))) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => π (w i)) := by
  have hev : ∀ n (a : (ι → Fin p) → Rg), evalRingHom Rg n (∑ I, (∏ s, w s ^ (I s : ℕ)) * a I ^ p) =
      ∑ I, (∏ s, evalRingHom Rg n (w s) ^ (I s : ℕ)) * evalRingHom Rg n (a I) ^ p := fun n a => by
    simp only [map_sum, map_mul, map_prod, map_pow]
  have hπ : ∀ (a : (ι → Fin p) → Rg), π (∑ I, (∏ s, w s ^ (I s : ℕ)) * a I ^ p) =
      ∑ I, (∏ s, π (w s) ^ (I s : ℕ)) * π (a I) ^ p := fun a => by
    simp only [map_sum, map_mul, map_prod, map_pow]
  refine ⟨fun y => ?_, fun aK J => ⟨?_, fun s => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hc.surj y
    obtain ⟨C, hC⟩ := (hc.mem x).1 x.2
    choose a ha using fun n => (hA n).2.1 (evalRingHom Rg n x)
    have hb : ∀ I n, ‖a n I‖ ≤ Real.exp ((1 + |C|) * t n) := by
      intro I n
      have h1 := (hA n).2.2 (a n) I
      rw [← ha n] at h1
      have htn := hc.tpos n
      refine le_of_pow_le_of_one_le (Real.one_le_exp (by positivity)) hp.out.ne_zero (h1.trans ?_)
      calc Real.exp (μ n) * ‖evalRingHom Rg n x‖ ≤ Real.exp (μ n) * Real.exp (C * t n) :=
            mul_le_mul_of_nonneg_left (hC n) (Real.exp_pos _).le
        _ = Real.exp (μ n + C * t n) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by
            have := hμt n
            have : C * t n ≤ |C| * t n := mul_le_mul_of_nonneg_right (le_abs_self C) htn.le
            nlinarith)
    let A : (ι → Fin p) → Rg := fun I => ofExpBound hc (fun n => a n I) _ (hb I)
    refine ⟨fun I => π (A I), ?_⟩
    have : x = ∑ I, (∏ s, w s ^ (I s : ℕ)) * A I ^ p := ext_of_evalRingHom_eq fun n => by
      rw [hev, ha n]; rfl
    rw [this, hπ]
  · let A : (ι → Fin p) → Rg := fun I => Function.surjInv hc.surj (aK I)
    have hAK : ∀ I, π (A I) = aK I := fun I => Function.surjInv_eq hc.surj (aK I)
    set S := ∑ I, (∏ s, w s ^ (I s : ℕ)) * A I ^ p with hS
    have hπS : π S = ∑ I, (∏ s, π (w s) ^ (I s : ℕ)) * aK I ^ p := by
      rw [hS, hπ]; simp only [hAK]
    rw [← hπS, ← hAK J, ← norm_pow, ← map_pow]
    have hb : ∀ n, ‖(((A J ^ p : Rg)) : ∀ n, H n) n‖ ^ (1 / t n) ≤
        Real.exp (μ n / t n) * ‖(S : ∀ n, H n) n‖ ^ (1 / t n) := by
      intro n
      refine rpow_one_div_le_exp_div_mul_rpow (norm_nonneg _) (norm_nonneg _) (hc.tpos n) ?_
      have h1 := (hA n).2.2 (fun I => evalRingHom Rg n (A I)) J
      rw [← hev] at h1
      rw [← evalRingHom_apply, ← evalRingHom_apply, map_pow, norm_pow]
      exact h1
    have hlim2 : Tendsto (fun n => Real.exp (μ n / t n) * ‖(S : ∀ n, H n) n‖ ^ (1 / t n)) U
        (𝓝 (1 * ‖π S‖)) := by
      have he : Tendsto (fun n => Real.exp (μ n / t n)) U (𝓝 1) := by
        have := (Real.continuous_exp.tendsto 0).comp hμlim
        rwa [Real.exp_zero] at this
      exact he.mul (hc.lim S)
    rw [← one_mul ‖π S‖]
    exact le_of_tendsto_of_tendsto (hc.lim _) hlim2 (Eventually.of_forall hb)
  · exact norm_map_le_of_forall_rpow_le hc.lim _ 1 fun n =>
      Real.rpow_le_one (norm_nonneg _) ((hA n).1 s) (by have := hc.tpos n; positivity)

end

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K} (p : ℕ) [hp : Fact p.Prime]

lemma exists_mem_pow_pow_eq_of_exists_pow_eq {E : Type u} [Field E] (P : Subfield E) (perf : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x) :
    ∀ (e : ℕ) (x : E), x ∈ P → ∃ y ∈ P, y ^ p ^ e = x := by
  intro e
  induction e with
  | zero => intro x hx; exact ⟨x, hx, by simp⟩
  | succ e ih =>
    intro x hx
    obtain ⟨z, hz, rfl⟩ := ih x hx
    obtain ⟨y, hy, rfl⟩ := perf z hz
    exact ⟨y, hy, by rw [← pow_mul, pow_succ']⟩

theorem exists_norm_eq_forall_exists_pow_pow_eq (hc : IsGrowthUltralimit H t U K Rg π) {E : Type u} [NormedField E] (T : ∀ n, E →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (P : Subfield E) (perf : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P, ‖x‖ = ρ) :
    ∀ ρ : ℝ, 0 ≤ ρ → ∃ x : K, ‖x‖ = ρ ∧ ∀ e : ℕ, ∃ y, y ^ p ^ e = x := by
  intro ρ hρ
  rcases hρ.eq_or_lt with h0 | hpos
  · subst h0
    exact ⟨0, norm_zero, fun e => ⟨0, zero_pow (pow_ne_zero _ hp.out.ne_zero)⟩⟩
  choose xs hxsP hxs using fun n => onto (ρ ^ t n) (Real.rpow_nonneg hρ _)
  have hbd : ∀ n, ρ ^ t n ≤ Real.exp (|Real.log ρ| * t n) := fun n => by
    rw [Real.rpow_def_of_pos hpos]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (hc.tpos n).le)
  have hbx : ∀ n, ‖T n (xs n)‖ ≤ Real.exp (|Real.log ρ| * t n) := fun n => by
    rw [hT, hxs]; exact hbd n
  let X : Rg := ofExpBound hc (fun n => T n (xs n)) _ hbx
  refine ⟨π X, ?_, fun e => ?_⟩
  · refine norm_map_eq_of_eventually_rpow_eq hc.lim X ρ (Eventually.of_forall fun n => ?_)
    show ‖T n (xs n)‖ ^ (1 / t n) = ρ
    rw [hT, hxs, ← Real.rpow_mul hρ, mul_one_div_cancel (hc.tpos n).ne', Real.rpow_one]
  · choose ys hysP hys using fun n => exists_mem_pow_pow_eq_of_exists_pow_eq p P perf e (xs n) (hxsP n)
    have hby : ∀ n, ‖T n (ys n)‖ ≤ Real.exp (|Real.log ρ| * t n) := fun n => by
      rw [hT]
      refine le_of_pow_le_of_one_le (k := p ^ e) (Real.one_le_exp (by have := hc.tpos n; positivity))
        (pow_ne_zero _ hp.out.ne_zero) ?_
      rw [← norm_pow, hys n, hxs]; exact hbd n
    let Y : Rg := ofExpBound hc (fun n => T n (ys n)) _ hby
    refine ⟨π Y, ?_⟩
    rw [← map_pow]
    congr 1
    refine ext_of_evalRingHom_eq fun n => ?_
    rw [map_pow]
    show T n (ys n) ^ p ^ e = T n (xs n)
    rw [← map_pow, hys n]

lemma norm_eq_exp_one_of_eventually_norm_eq_exp (hc : IsGrowthUltralimit H t U K Rg π) (x : Rg)
    (h : ∀ᶠ n in U, ‖(x : ∀ n, H n) n‖ = Real.exp (t n)) : ‖π x‖ = Real.exp 1 :=
  norm_map_eq_of_eventually_rpow_eq hc.lim x _ (h.mono fun n hn => by
    rw [hn, ← Real.exp_mul, mul_one_div_cancel (hc.tpos n).ne'])

end
end Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis
