import LargeCharacteristic.LimitLemma.Hasse.HasseRing

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

namespace CentreLeibniz

variable {n : ℕ} {K : Type*} [Field K]

private theorem degree_add_of_mem {μ : Fin n →₀ ℕ} {x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
    (hx : x ∈ Finset.HasAntidiagonal.antidiagonal μ) : x.1.degree + x.2.degree = μ.degree := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, map_add]

theorem mem_ideal_sub_of_leibniz (C : Centre (Fin n) K)
    (D : (Fin n →₀ ℕ) → MvPowerSeries (Fin n) K →+ MvPowerSeries (Fin n) K)
    (hD0 : ∀ f, D 0 f = f)
    (hD : ∀ μ f g, D μ (f * g) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ, D x.1 f * D x.2 g)
    {R : ℝ} (hR : 0 ≤ R) (hwR : ∀ s, C.w s ≤ R) {a : ℝ} {g : MvPowerSeries (Fin n) K}
    (hg : g ∈ C.ideal a) (μ : Fin n →₀ ℕ) :
    D μ g ∈ C.ideal (a - R * μ.degree) := by
  have hmono : ∀ (d : ℕ) (b : Fin n →₀ ℕ), b.degree = d → ∀ ν : Fin n →₀ ℕ,
      D ν (familyMonomial C.Y b) ∈ C.ideal (exponentWeight C.w b - R * ν.degree) := by
    intro d
    induction d with
    | zero =>
      intro b hb ν
      have hb0 : b = 0 := (Finsupp.degree_eq_zero_iff b).1 hb
      subst hb0
      have hν : (0 : ℝ) ≤ R * ν.degree := mul_nonneg hR (Nat.cast_nonneg _)
      rw [C.ideal_of_nonpos (by rw [exponentWeight_zero]; linarith)]
      exact Submodule.mem_top
    | succ d ih =>
      intro b hb ν
      obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
        by_contra h
        push Not at h
        have hb0 : b = 0 := Finsupp.ext h
        subst hb0
        simp at hb
      have hle : Finsupp.single s 1 ≤ b := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs)
      have hbb : b = (b - Finsupp.single s 1) + Finsupp.single s 1 :=
        (tsub_add_cancel_of_le hle).symm
      have hb' : (b - Finsupp.single s 1).degree = d := by
        have h1 := congrArg Finsupp.degree hbb
        rw [map_add, Finsupp.degree_single] at h1
        omega
      rw [hbb, familyMonomial_add, familyMonomial_single, hD, exponentWeight_add,
        exponentWeight_single]
      refine Ideal.sum_mem _ fun x hx => ?_
      have hx' := degree_add_of_mem hx
      have h1 := ih _ hb' x.1
      by_cases hx2 : x.2 = 0
      · have hx1 : x.1 = ν := by
          have h3 := (Finset.HasAntidiagonal.mem_antidiagonal).1 hx
          rwa [hx2, add_zero] at h3
        rw [hx2, hD0, hx1]
        rw [hx1] at h1
        have h4 := C.ideal_mul_le _ _ (Ideal.mul_mem_mul h1 (C.Y_mem_ideal s))
        convert h4 using 2
        ring
      · have hx2d : 1 ≤ x.2.degree :=
          Nat.one_le_iff_ne_zero.2 fun h => hx2 ((Finsupp.degree_eq_zero_iff _).1 h)
        refine C.ideal_antitone ?_ (Ideal.mul_mem_right _ _ h1)
        have h5 : (ν.degree : ℝ) = x.1.degree + x.2.degree := by exact_mod_cast hx'.symm
        have h6 : (1 : ℝ) ≤ x.2.degree := by exact_mod_cast hx2d
        have h7 := hwR s
        rw [h5]
        nlinarith
  have key : ∀ x ∈ C.ideal a, ∀ μ : Fin n →₀ ℕ, D μ x ∈ C.ideal (a - R * μ.degree) := by
    intro x hx
    rw [Centre.ideal] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      intro μ
      exact C.ideal_antitone (by linarith) (hmono _ b rfl μ)
    | zero =>
      intro μ
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      intro μ
      rw [map_add]
      exact Submodule.add_mem _ (hx μ) (hy μ)
    | smul r x _ hx =>
      intro μ
      rw [smul_eq_mul, hD]
      refine Ideal.sum_mem _ fun y hy => Ideal.mul_mem_left _ _ ?_
      have h1 := degree_add_of_mem hy
      refine C.ideal_antitone ?_ (hx y.2)
      have h2 : (y.2.degree : ℝ) ≤ μ.degree := by exact_mod_cast (by omega : y.2.degree ≤ μ.degree)
      nlinarith
  exact key g hg μ

theorem value_le_value_add_of_mem (C : Centre (Fin n) K) {G H : MvPowerSeries (Fin n) K} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a : ℝ, G ∈ C.ideal a → H ∈ C.ideal (a - c)) :
    C.value G ≤ C.value H + ENNReal.ofReal c := by
  refine iSup₂_le fun a ha => ?_
  by_cases hac : (a : ℝ) ≤ c
  · refine le_add_left ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hac
  · push Not at hac
    have hb : (0 : ℝ) ≤ a - c := by linarith
    have hH := C.le_value (a := ((a : ℝ) - c).toNNReal)
      (by rw [Real.coe_toNNReal _ hb]; exact h a ha)
    calc (a : ℝ≥0∞) = ENNReal.ofReal ((a : ℝ) - c) + ENNReal.ofReal c := by
          rw [← ENNReal.ofReal_add hb hc, sub_add_cancel, ENNReal.ofReal_coe_nnreal]
      _ ≤ C.value H + ENNReal.ofReal c := by
          gcongr
          exact hH

theorem mem_ideal_of_le_value (C : Centre (Fin n) K) {G : MvPowerSeries (Fin n) K} {b : ℝ}
    (h : ENNReal.ofReal b ≤ C.value G) : G ∈ C.ideal b := by
  rw [C.ideal_eq_iInf_lt]
  refine (Submodule.mem_iInf _).2 fun a' => (Submodule.mem_iInf _).2 fun ha' => ?_
  by_cases ha0 : a' ≤ 0
  · rw [C.ideal_of_nonpos ha0]
    exact Submodule.mem_top
  · push Not at ha0
    have hlt : ENNReal.ofReal a' < C.value G :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ha') h
    rw [Centre.value] at hlt
    obtain ⟨c, hc⟩ := lt_iSup_iff.1 hlt
    obtain ⟨hc1, hc2⟩ := lt_iSup_iff.1 hc
    refine C.ideal_antitone ?_ hc1
    by_contra hca
    push Not at hca
    exact absurd hc2 (not_lt.2 (by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hca.le))

theorem value_le_value_leibniz_add (C : Centre (Fin n) K)
    (D : (Fin n →₀ ℕ) → MvPowerSeries (Fin n) K →+ MvPowerSeries (Fin n) K)
    (hD0 : ∀ f, D 0 f = f)
    (hD : ∀ μ f g, D μ (f * g) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ, D x.1 f * D x.2 g)
    {R : ℝ} (hR : 0 ≤ R) (hwR : ∀ s, C.w s ≤ R) (μ : Fin n →₀ ℕ)
    (g : MvPowerSeries (Fin n) K) :
    C.value g ≤ C.value (D μ g) + ENNReal.ofReal (R * μ.degree) :=
  value_le_value_add_of_mem C (mul_nonneg hR (Nat.cast_nonneg _))
    fun _ ha => mem_ideal_sub_of_leibniz C D hD0 hD hR hwR ha μ

theorem value_le_value_conj_hasseDeriv_add (C : Centre (Fin n) K)
    (ρ : MvPowerSeries (Fin n) K ≃ₐ[K] MvPowerSeries (Fin n) K)
    {R : ℝ} (hR : 0 ≤ R) (hwR : ∀ s, C.w s ≤ R) (μ : Fin n →₀ ℕ)
    (g : MvPowerSeries (Fin n) K) :
    C.value g ≤ C.value (ρ (hasseDeriv μ (ρ.symm g))) + ENNReal.ofReal (R * μ.degree) := by
  classical
  let D : (Fin n →₀ ℕ) → MvPowerSeries (Fin n) K →+ MvPowerSeries (Fin n) K := fun ν =>
    { toFun := fun f => ρ (hasseDeriv ν (ρ.symm f))
      map_zero' := by
        rw [map_zero, ← HasseRing.hasseDerivRing_eq_hasseDeriv,
          HasseRing.hasseDerivRing_zero_right, map_zero]
      map_add' := fun f f' => by
        rw [map_add, ← HasseRing.hasseDerivRing_eq_hasseDeriv, HasseRing.hasseDerivRing_add,
          map_add, HasseRing.hasseDerivRing_eq_hasseDeriv, HasseRing.hasseDerivRing_eq_hasseDeriv] }
  have hD0 : ∀ f, D 0 f = f := fun f => by
    show ρ (hasseDeriv 0 (ρ.symm f)) = f
    rw [← HasseRing.hasseDerivRing_eq_hasseDeriv, HasseRing.hasseDerivRing_zero_left,
      AlgEquiv.apply_symm_apply]
  have hD : ∀ ν f f', D ν (f * f') =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ν, D x.1 f * D x.2 f' := fun ν f f' => by
    show ρ (hasseDeriv ν (ρ.symm (f * f'))) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ν,
        ρ (hasseDeriv x.1 (ρ.symm f)) * ρ (hasseDeriv x.2 (ρ.symm f'))
    rw [map_mul, hasseDeriv_mul, map_sum]
    simp only [map_mul]
  exact value_le_value_leibniz_add C D hD0 hD hR hwR μ g

end CentreLeibniz

end LimitLemma

end LargeCharacteristic

end
