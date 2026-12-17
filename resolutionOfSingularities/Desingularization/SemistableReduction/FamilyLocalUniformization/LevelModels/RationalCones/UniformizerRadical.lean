import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.UnitOrPrimeAtDvrOfChart
import Desingularization.SemistableReduction.LevelModels.RationalCones.OrthantSemistable
import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularLocalRing
open scoped BigOperators
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra

private theorem laurentMonomial_single_one {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Pi.single i 1) = e i := by
  classical
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]
  simp

private theorem laurentMonomial_const_one {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (fun _ => 1) = ∏ i, (e i : K) := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial; simp

theorem semistable_unit_or_prime_at_dvr_of_chart : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUnitOrPrimeAtDvrOfChart.{u} := by
  intro p _ kk _ _ _ Ks _ _ ϖ S ξ C C' φ hξpt hdvr hSξ hQ hu hφs hQ' hφ0 hφu hUnitMonomialExpMemFaceGroup
  classical
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  haveI := hdvr
  obtain ⟨h, d', hdim, hd', hsum⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.dimensionFormulaAtPoint kk p Ks ξ _ hξpt C'.dim
  have hres := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.trdeg_residueField_eq ξ C'.W C'.res
  have hh : h = 1 := by
    have h1 : ((h : ℕ) : WithBot ℕ∞) = 1 := hdim.symm.trans (IsDiscreteValuationRing.ringKrullDim_eq_one _)
    exact_mod_cast h1
  have hd : d' = C'.d := by
    have h1 : ((d' : ℕ) : Cardinal) = (C'.d : ℕ) := hd'.symm.trans hres
    exact_mod_cast h1
  have hrc : C'.r + C'.c = 1 := by omega
  let ε : Fin C.r → (Fin C.r → ℤ) := fun i => Pi.single i 1
  have hεQ : ∀ i, ε i ∈ C.Q := fun i => (hQ _).2 (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.piSingle_one_nonneg i)
  have hmQ : ∀ a ∈ C.Q, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ ξ := fun a ha => hSξ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C ha)
  have huξ : Desingularization.LogRegularModels.IsUnitIn ξ (ϖ * (∏ i, (C.e i : Ks))⁻¹) := ⟨hSξ hu.1, hu.2.1, hSξ hu.2.2⟩
  have hprod0 : (∏ i, (C.e i : Ks)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (C.e i).ne_zero
  have hϖe : ϖ = (ϖ * (∏ i, (C.e i : Ks))⁻¹) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (fun _ => 1) := by
    rw [laurentMonomial_const_one, mul_assoc, inv_mul_cancel₀ hprod0, mul_one]
  have h1Q : (fun _ => 1 : Fin C.r → ℤ) ∈ C.Q := (hQ _).2 fun _ => zero_le_one
  have hallU : φ (fun _ => 1) = 0 → Desingularization.LogRegularModels.IsUnitIn ξ ϖ := fun h0 => by
    rw [hϖe]; exact Desingularization.SemistableReduction.LevelSubrings.isUnitIn_mul_of_isUnitIn huξ ((hφ0 _ h1Q).1 h0)
  have hsum1 : (fun _ => 1 : Fin C.r → ℤ) = ∑ i, ε i := by
    funext j; simp [ε, Finset.sum_apply, Pi.single_apply]
  by_cases hall : ∀ i, φ (ε i) = 0
  · left
    apply hallU
    rw [hsum1, map_sum]; exact Finset.sum_eq_zero fun i _ => hall i
  push_neg at hall
  obtain ⟨i₁, hi₁⟩ := hall
  have hr1 : C'.r = 1 := by
    by_contra hne
    have hr0 : C'.r = 0 := by omega
    apply hi₁
    funext j
    exact absurd j.2 (by omega)
  have hc0 : C'.c = 0 := by omega
  have hnU : ¬ Desingularization.LogRegularModels.IsUnitIn ξ (C.e i₁ : Ks) := fun hU => hi₁ ((hφ0 _ (hεQ i₁)).2 (by rw [laurentMonomial_single_one]; exact hU))
  let i₀ : Fin C'.r := ⟨0, by omega⟩
  have hone : ∀ b : Fin C'.r → ℤ, b i₀ = 0 → b = 0 := fun b hb => by
    funext j
    have : j = i₀ := Fin.ext (by have := j.2; simp only [i₀]; omega)
    rw [this, hb]; rfl
  have hcoord : ∀ i, ¬ Desingularization.LogRegularModels.IsUnitIn ξ (C.e i : Ks) → ∀ b ∈ C.Q, Desingularization.LogRegularModels.IsUnitIn ξ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b) → b i = 0 := by
    intro i hi b hb hbU
    by_contra hbi
    have hb' := (hQ b).1 hb
    have hbi1 : 1 ≤ b i := by have := hb' i; omega
    have hsub : b - ε i ∈ C.Q := (hQ _).2 fun j => by
      by_cases hj : j = i
      · subst hj; simp [ε]; omega
      · simp [ε, Pi.single_apply, hj]; exact hb' j
    have h2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b = (C.e i : Ks) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (b - ε i) := by
      rw [← laurentMonomial_single_one, ← Desingularization.SemistableReduction.LevelSubrings.laurentMonomial_add_eq_mul]; congr 1; simp [ε]
    rw [h2] at hbU
    exact hi (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_of_mul_left (by rw [← laurentMonomial_single_one]; exact hmQ _ (hεQ i)) (hmQ _ hsub) hbU)
  have honly : ∀ j, j ≠ i₁ → φ (ε j) = 0 := by
    intro j hj
    by_contra hj0
    have hnUj : ¬ Desingularization.LogRegularModels.IsUnitIn ξ (C.e j : Ks) := fun hU => hj0 ((hφ0 _ (hεQ j)).2 (by rw [laurentMonomial_single_one]; exact hU))
    let a : Fin C.r → ℤ := (φ (ε j) i₀) • ε i₁ - (φ (ε i₁) i₀) • ε j
    have hφa : φ a = 0 := by
      apply hone
      simp only [a, map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have haU : Desingularization.LogRegularModels.IsUnitIn ξ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) := by
      have h1 := hφu a
      rw [hφa] at h1
      have h2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e 0 = 1 := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
      rwa [h2, div_one] at h1
    have hcl := hUnitMonomialExpMemFaceGroup a haU
    have hle : AddSubgroup.closure {b | b ∈ C.Q ∧ Desingularization.LogRegularModels.IsUnitIn ξ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b)} ≤
        (Pi.evalAddMonoidHom (fun _ : Fin C.r => ℤ) i₁).ker := by
      rw [AddSubgroup.closure_le]
      rintro b ⟨hb, hbU⟩
      exact hcoord i₁ hnU b hb hbU
    have ha0 : a i₁ = 0 := hle hcl
    have ha1 : a i₁ = φ (ε j) i₀ := by
      simp [a, ε, Pi.single_apply, Ne.symm hj]
    exact hj0 (hone _ (ha1 ▸ ha0))
  right
  have hrest : (fun _ => 1 : Fin C.r → ℤ) - ε i₁ ∈ C.Q := (hQ _).2 fun j => by
    by_cases hj : j = i₁
    · subst hj; simp [ε]
    · simp [ε, Pi.single_apply, hj]
  have hrestU : Desingularization.LogRegularModels.IsUnitIn ξ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e ((fun _ => 1 : Fin C.r → ℤ) - ε i₁)) := by
    refine (hφ0 _ hrest).1 ?_
    rw [map_sub, hsum1, map_sum, Finset.sum_eq_single i₁ (fun j _ hj => honly j hj) (fun h => absurd (Finset.mem_univ _) h), sub_self]
  have hϖ2 : ϖ = ((ϖ * (∏ i, (C.e i : Ks))⁻¹) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e ((fun _ => 1 : Fin C.r → ℤ) - ε i₁)) * (C.e i₁ : Ks) := by
    have h5 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (fun _ => 1) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e ((fun _ => 1 : Fin C.r → ℤ) - ε i₁) * (C.e i₁ : Ks) := by
      rw [← laurentMonomial_single_one C.e i₁, ← Desingularization.SemistableReduction.LevelSubrings.laurentMonomial_add_eq_mul]; congr 1; simp [ε]
    calc ϖ = (ϖ * (∏ i, (C.e i : Ks))⁻¹) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (fun _ => 1) := hϖe
      _ = _ := by rw [h5]; ring
  have hvU := Desingularization.SemistableReduction.LevelSubrings.isUnitIn_mul_of_isUnitIn huξ hrestU
  have heξ : (C.e i₁ : Ks) ∈ ξ := by rw [← laurentMonomial_single_one]; exact hmQ _ (hεQ i₁)
  have hϖξ : ϖ ∈ ξ := by rw [hϖ2]; exact ξ.mul_mem hvU.1 heξ
  have hϖ0 : ϖ ≠ 0 := by rw [hϖ2]; exact mul_ne_zero hvU.2.1 (C.e i₁).ne_zero
  have hϖnU : ¬ Desingularization.LogRegularModels.IsUnitIn ξ ϖ := fun hU => by
    rw [hϖ2, mul_comm] at hU
    exact hnU (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_of_mul_left heξ hvU.1 hU)
  have hmax : ∀ x ∈ Desingularization.LogRegularModels.nonUnits ξ, ∃ c ∈ ξ, x = c * ϖ := by
    intro x hx
    rw [C'.maxl] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨b, hb, hb0, rfl⟩ | ⟨i, rfl⟩
      · rw [hQ'] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        have ha' := (hQ a).1 ha
        have hai : a i₁ ≠ 0 := by
          intro h0
          apply hb0
          have h1 : a = ∑ i, a i • ε i := by
            funext j; simp [ε, Finset.sum_apply, Pi.single_apply]
          rw [h1, map_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i = i₁
          · rw [hi, h0, zero_smul, map_zero]
          · rw [map_zsmul, honly i hi, smul_zero]
        have hai1 : 1 ≤ a i₁ := by have := ha' i₁; omega
        have hsub : a - ε i₁ ∈ C.Q := (hQ _).2 fun j => by
          by_cases hj : j = i₁
          · subst hj; simp [ε]; omega
          · simp [ε, Pi.single_apply, hj]; exact ha' j
        have h2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a = (C.e i₁ : Ks) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (a - ε i₁) := by
          rw [← laurentMonomial_single_one, ← Desingularization.SemistableReduction.LevelSubrings.laurentMonomial_add_eq_mul]; congr 1; simp [ε]
        have h3 := hφu a
        have hne : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e (φ a) ≠ 0 := Units.ne_zero _
        have hne2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ≠ 0 := Units.ne_zero _
        refine ⟨(Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e (φ a))⁻¹ * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (a - ε i₁) *
          ((ϖ * (∏ i, (C.e i : Ks))⁻¹) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e ((fun _ => 1 : Fin C.r → ℤ) - ε i₁))⁻¹,
          ξ.mul_mem (ξ.mul_mem h3.2.2 (hmQ _ hsub)) hvU.2.2, ?_⟩
        have h4 : ((∏ i, C'.e i ^ (φ a) i : Ksˣ) : Ks) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e (φ a) := rfl
        rw [h4]
        have hv0 := hvU.2.1
        have he0 : (C.e i₁ : Ks) ≠ 0 := (C.e i₁).ne_zero
        have hm0 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (a - ε i₁) ≠ 0 := Units.ne_zero _
        have h5 := congrArg (fun z => (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e (φ a))⁻¹ * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (a - ε i₁) *
          ((ϖ * (∏ i, (C.e i : Ks))⁻¹) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e ((fun _ => 1 : Fin C.r → ℤ) - ε i₁))⁻¹ * z) hϖ2
        refine Eq.trans ?_ h5.symm
        generalize (ϖ * (∏ i, (C.e i : Ks))⁻¹) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e ((fun _ => 1 : Fin C.r → ℤ) - ε i₁) = vv at hv0 ⊢
        rw [h2]
        field_simp
      · exact absurd i.2 (by omega)
    | zero => exact ⟨0, ξ.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨c', hc', rfl⟩ := hy
      exact ⟨c + c', ξ.add_mem hc hc', by ring⟩
    | smul a x _ hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨a * c, ξ.mul_mem a.2 hc, by rw [Subalgebra.smul_def, smul_eq_mul]; ring⟩
  refine ⟨hϖξ, ?_⟩
  have hne : (⟨ϖ, hϖξ⟩ : ξ) ≠ 0 := fun h => hϖ0 (congrArg Subtype.val h)
  rw [← Ideal.span_singleton_prime hne]
  have : Ideal.span {(⟨ϖ, hϖξ⟩ : ξ)} = IsLocalRing.maximalIdeal ξ := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
      exact hϖnU
    · intro x hx
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff] at hx
      obtain ⟨c, hc, hxc⟩ := hmax x ⟨x.2, hx⟩
      exact Ideal.mem_span_singleton'.2 ⟨⟨c, hc⟩, Subtype.ext hxc.symm⟩
  rw [this]
  exact (IsLocalRing.maximalIdeal.isMaximal ξ).isPrime

theorem semistable_uniformizer_radical : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUniformizerRadical.{u} := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistableUniformizerRadical_of_semistableUnitOrPrimeAtDvrOfChart Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.semistable_unit_or_prime_at_dvr_of_chart

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
