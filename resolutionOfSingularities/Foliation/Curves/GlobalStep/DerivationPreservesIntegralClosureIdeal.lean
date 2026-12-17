import Foliation.Curves.GlobalStep.DerivationIdealPowers

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Foliation.Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Foliation.Compat.Algebra Finset

universe u

section
variable {k L : Type u} [Field k] [CharZero k] [Desingularization.PerfectBaseField k] [Field L] [Algebra k L]

theorem derivation_mem_integralClosureIdeal {B : Subalgebra k L} (hB : IsAffineChart B) (θ : Derivation k L L) (hθB : ∀ x ∈ B, θ x ∈ B)
    {I : Set L} (hIB : I ⊆ B) (hθI : ∀ y ∈ Submodule.span B I, θ y ∈ Submodule.span B I) {x : L}
    (hx : x ∈ Desingularization.LogRegularModels.integralClosureIdeal B I) : θ x ∈ Desingularization.LogRegularModels.integralClosureIdeal B I := by
  set J : Submodule B L := Submodule.span B I with hJ
  have hD := Foliation.Curves.GlobalStep.GluingBlowupData.derivation_mem_pow_of_mem_pow θ hθB J hθI
  have hBn : IsNormal B := hB.2.2
  have hxB : x ∈ B := ((ChartProperties.integralClosureAxioms k).sub hBn hIB hx).1
  have hx' := hx
  obtain ⟨n, c, hn, hc, heq⟩ := hx'
  by_cases hI0 : ∃ g ∈ I, g ≠ 0
  swap
  · push Not at hI0
    have hJ0 : J = ⊥ := Submodule.span_eq_bot.2 hI0
    have hsum : ∑ i ∈ Finset.range n, c (n - i) * x ^ i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi' : i < n := Finset.mem_range.1 hi
      have := hc (n - i)
      change c (n - i) ∈ J ^ (n - i) at this
      rw [hJ0, show (⊥ : Submodule B L) = 0 from rfl, zero_pow (by omega)] at this
      rw [(Submodule.mem_bot _).1 this, zero_mul]
    rw [hsum, add_zero] at heq
    have hx0 : x = 0 := pow_eq_zero_iff (by omega) |>.1 heq
    rw [hx0, _root_.map_zero]
    exact (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.zero_mem _)
  obtain ⟨c₀, hc₀I, hc₀⟩ := hI0
  set ρ := c₀ ^ n with hρdef
  have hc₀J : c₀ ∈ J := Submodule.subset_span hc₀I
  have hρ : ∀ N, ρ * x ^ N ∈ J ^ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases hNn : N < n
      · have e : ρ * x ^ N = c₀ ^ (n - N) * (c₀ * x) ^ N := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hNn.le]
        rw [e]
        have hcx : c₀ * x ∈ J := by
          have := Submodule.smul_mem J (⟨x, hxB⟩ : B) hc₀J
          rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
        have := Submodule.smul_mem (J ^ N) (⟨c₀ ^ (n - N), B.pow_mem (hIB hc₀I) _⟩ : B)
          (Submodule.pow_mem_pow J hcx N)
        rwa [Subalgebra.smul_def, smul_eq_mul] at this
      · rw [not_lt] at hNn
        have hxn : x ^ n = - ∑ i ∈ Finset.range n, c (n - i) * x ^ i := eq_neg_of_add_eq_zero_left heq
        have e : ρ * x ^ N = - ∑ i ∈ Finset.range n, c (n - i) * (ρ * x ^ (N - n + i)) := by
          have : x ^ N = x ^ (N - n) * x ^ n := by rw [← pow_add, Nat.sub_add_cancel hNn]
          rw [this, hxn, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum, neg_inj]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [pow_add]; ring
        rw [e]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun i hi => ?_))
        have hi' : i < n := Finset.mem_range.1 hi
        have h1 : c (n - i) ∈ J ^ (n - i) := hc (n - i)
        have h2 := ih (N - n + i) (by omega)
        have := Submodule.mul_mem_mul h1 h2
        rwa [← pow_add, show n - i + (N - n + i) = N by omega] at this
  have hkey : ∀ kk, ρ * ρ * (θ x) ^ kk ∈ J ^ kk := Foliation.Curves.GlobalStep.GluingBlowupData.mul_mul_derivation_pow_mem_pow J θ hD ρ x hρ
  have hρ0 : ρ ≠ 0 := pow_ne_zero _ hc₀

  obtain ⟨T, hTI, hTfin, hTspan⟩ := (ChartProperties.subalgebraSpectrumProperties k).fin_span ((ChartProperties.subalgebraSpectrumProperties k).chart hB).1 hIB
  have hJT : Submodule.span B T = J := SetLike.coe_injective hTspan
  have hiclT : Desingularization.LogRegularModels.integralClosureIdeal B I = Desingularization.LogRegularModels.integralClosureIdeal B T := by
    rw [← ((ChartProperties.integralClosureAxioms k).span (R := B) (I := I)).2.1, ← ((ChartProperties.integralClosureAxioms k).span (R := B) (I := T)).2.1]
    unfold spanIn
    rw [hJT]
  have hT0 : ∃ g ∈ T, g ≠ 0 := by
    by_contra h
    push Not at h
    have hJ0 : J = ⊥ := by rw [← hJT]; exact Submodule.span_eq_bot.2 h
    have := hc₀J
    rw [hJ0] at this
    exact hc₀ ((Submodule.mem_bot _).1 this)
  rw [hiclT, ← ((ChartProperties.integralClosureAxioms k).span (R := B) (I := T)).1, (ChartProperties.subalgebraSpectrumProperties k).span_local]
  intro R hR
  rw [← (ChartProperties.integralClosureAxioms k).loc ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR).2]
  have hRpt : IsPoint R := ⟨B, hB, hR⟩
  have hBR : B ≤ R := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR).2.1
  rw [(ChartProperties.valuativeCriterion k).test hRpt hTfin hT0]
  intro w hwt hwc
  obtain ⟨g₀, hg₀T, hg₀0⟩ := hT0
  obtain ⟨gs, hgsT, hgsmax⟩ := hTfin.toFinset.exists_max_image (fun g => w.v g) ⟨g₀, hTfin.mem_toFinset.2 hg₀T⟩
  rw [Set.Finite.mem_toFinset] at hgsT
  have hmax : ∀ g ∈ T, w.v g ≤ w.v gs := fun g hg => hgsmax g (hTfin.mem_toFinset.2 hg)
  set γ := w.v gs with hγ
  have hγpos : 0 < γ := lt_of_lt_of_le (Foliation.Curves.GlobalStep.Seeing.pt_v_pos w hwt hg₀0) (hmax g₀ hg₀T)
  have hv0 : w.v 0 = 0 := by
    have := w.supp 0 (hwt ▸ trivial)
    exact this.2 (fun h => h.2.1 rfl)
  have hvB : ∀ b ∈ B, w.v b ≤ 1 := fun b hb => (hwc.2 b (hBR hb)).1
  have hadd : ∀ a b : L, w.v (a + b) ≤ Max.max (w.v a) (w.v b) := fun a b => w.add a (hwt ▸ trivial) b (hwt ▸ trivial)
  have hJ1 : ∀ z ∈ J, w.v z ≤ γ := by
    intro z hz
    rw [← hJT] at hz
    induction hz using Submodule.span_induction with
    | mem y hy => exact hmax y hy
    | zero => rw [hv0]; exact hγpos.le
    | add a b _ _ ha hb => exact (hadd a b).trans (_root_.max_le ha hb)
    | smul b y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul, Foliation.Curves.GlobalStep.Seeing.pt_v_mul w hwt]
      calc w.v b * w.v y ≤ 1 * γ := mul_le_mul (hvB b b.2) hy (w.nonneg _) zero_le_one
        _ = γ := one_mul γ
  have hbound : ∀ kk, ∀ z ∈ J ^ kk, w.v z ≤ γ ^ kk := by
    intro kk
    induction kk with
    | zero =>
      intro z hz
      rw [pow_zero, Submodule.mem_one] at hz
      obtain ⟨b, rfl⟩ := hz
      rw [pow_zero]; exact hvB _ b.2
    | succ kk ih =>
      intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [Foliation.Curves.GlobalStep.Seeing.pt_v_mul w hwt, pow_succ]
        exact mul_le_mul (ih a ha) (hJ1 b hb) (w.nonneg _) (pow_nonneg hγpos.le _)
      · exact (hadd a b).trans (_root_.max_le ha hb)
  refine ⟨gs, hgsT, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  set r := w.v (θ x) / γ with hr
  have hr1 : 1 < r := by rw [hr, one_lt_div hγpos]; exact hcon
  have hvρ : 0 < w.v (ρ * ρ) := Foliation.Curves.GlobalStep.Seeing.pt_v_pos w hwt (mul_ne_zero hρ0 hρ0)
  obtain ⟨kk, hkk⟩ := pow_unbounded_of_one_lt (1 / w.v (ρ * ρ)) hr1
  have hb := hbound kk _ (hkey kk)
  rw [Foliation.Curves.GlobalStep.Seeing.pt_v_mul w hwt, Foliation.Curves.GlobalStep.Seeing.pt_v_pow w hwt] at hb
  have hθx : w.v (θ x) = r * γ := by rw [hr]; field_simp
  rw [hθx, mul_pow] at hb
  have hγk : 0 < γ ^ kk := pow_pos hγpos kk
  have h1 : w.v (ρ * ρ) * r ^ kk ≤ 1 := by
    have : w.v (ρ * ρ) * r ^ kk * γ ^ kk ≤ 1 * γ ^ kk := by rw [one_mul]; linarith [hb]
    exact le_of_mul_le_mul_right this hγk
  rw [div_lt_iff₀ hvρ] at hkk
  linarith

end

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep.GluingBlowupData
export Foliation.Curves.GlobalStep (derivation_mem_integralClosureIdeal)
end Foliation.Curves.GlobalStep.GluingBlowupData
