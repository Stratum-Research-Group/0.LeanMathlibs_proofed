import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.ReductionData
universe u

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.Filtration

variable {C K : Type u} [Field C] [Field K] [Algebra C K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (y : ι → K)

noncomputable def monotoneFiltration (α : ι → ℕ) : K := ∏ i, y i ^ α i

def indexSet (d : ℕ) : Set K := {z | ∃ α : ι → ℕ, ∑ i, α i ≤ d ∧ z = monotoneFiltration y α}

noncomputable def filtration (d : ℕ) : Submodule C K := Submodule.span C (indexSet y d)

lemma monomial_add (α β : ι → ℕ) : monotoneFiltration y (α + β) = monotoneFiltration y α * monotoneFiltration y β := by
  simp [monotoneFiltration, pow_add, Finset.prod_mul_distrib]

lemma monomial_single (i : ι) : monotoneFiltration y (Pi.single i 1) = y i := by
  unfold monotoneFiltration
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma monomial_zero : monotoneFiltration y (0 : ι → ℕ) = 1 := by simp [monotoneFiltration]

lemma eq_sum_monomial (p : ℕ) (α : ι → ℕ) :
    monotoneFiltration y α = monotoneFiltration y (fun i => α i / p) ^ p * monotoneFiltration y (fun i => α i % p) := by
  unfold monotoneFiltration
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add]
  exact congrArg _ (Nat.div_add_mod' (α i) p).symm

lemma monomial_mem (α : ι → ℕ) : monotoneFiltration y α ∈ Algebra.adjoin C (Set.range y) :=
  Subalgebra.prod_mem _ fun i _ =>
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _

lemma generatingSet_finite (d : ℕ) : (indexSet y d).Finite := by
  refine (Set.finite_range (fun β : ι → Fin (d + 1) => monotoneFiltration y (fun i => (β i : ℕ)))).subset ?_
  rintro _ ⟨α, hα, rfl⟩
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j))
    (Finset.mem_univ i)).trans hα)⟩, rfl⟩

instance instFiniteDimensionalSubtypeMemSubmoduleF (d : ℕ) :
    FiniteDimensional C (filtration (C := C) y d) :=
  FiniteDimensional.span_of_finite C (generatingSet_finite y d)

lemma filtration_monotone {d e : ℕ} (h : d ≤ e) : filtration (C := C) y d ≤ filtration y e :=
  Submodule.span_mono (by rintro _ ⟨α, hα, rfl⟩; exact ⟨α, hα.trans h, rfl⟩)

lemma filtration_mul_le {d e : ℕ} {u w : K} (hu : u ∈ filtration (C := C) y d) (hw : w ∈ filtration (C := C) y e) :
    u * w ∈ filtration (C := C) y (d + e) := by
  have := Submodule.mul_mem_mul hu hw
  rw [filtration, filtration, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩
  refine ⟨α + β, ?_, (monomial_add y α β).symm⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  omega

lemma mem_filtration_of_mem_adjoin {x : K} (hx : x ∈ Algebra.adjoin C (Set.range y)) :
    ∃ d, x ∈ filtration (C := C) y d := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, Submodule.subset_span ⟨Pi.single i 1, by simp, (monomial_single y i).symm⟩⟩
  | algebraMap c =>
    refine ⟨0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, by simp, (monomial_zero y).symm⟩)
  | add u w _ _ hu hw =>
    obtain ⟨d, hd⟩ := hu
    obtain ⟨e, he⟩ := hw
    exact ⟨max d e, add_mem (filtration_monotone y (le_max_left _ _) hd) (filtration_monotone y (le_max_right _ _) he)⟩
  | mul u w _ _ hu hw =>
    obtain ⟨d, hd⟩ := hu
    obtain ⟨e, he⟩ := hw
    exact ⟨d + e, filtration_mul_le y hd he⟩

theorem filtration_stable_of_adjoin [IsAlgClosed C] {p : ℕ} (hp : 2 ≤ p) (φ : K → K)
    (hadd : ∀ f g, φ (f + g) = φ f + φ g) (hmul : ∀ b f, φ (b ^ p * f) = b * φ f)
    (hA : ∀ f ∈ Algebra.adjoin C (Set.range y), φ f ∈ Algebra.adjoin C (Set.range y))
    (x : K) (hx : x ∈ Algebra.adjoin C (Set.range y)) :
    ∃ W : Submodule C K, FiniteDimensional C W ∧ x ∈ W ∧ ∀ w ∈ W, φ w ∈ W := by
  have hdγ : ∀ γ : ι → Fin p, ∃ d, φ (monotoneFiltration y (fun i => (γ i : ℕ))) ∈ filtration (C := C) y d :=
    fun γ => mem_filtration_of_mem_adjoin y (hA _ (monomial_mem y _))
  choose dγ hdγ' using hdγ
  set c := Finset.univ.sup dγ
  obtain ⟨d0, hd0⟩ := mem_filtration_of_mem_adjoin y hx
  set d := max d0 (2 * c)
  have hφ0 : φ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    simpa using h
  refine ⟨filtration y d, inferInstance, filtration_monotone y (le_max_left _ _) hd0, ?_⟩
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨α, hα, rfl⟩ := hz
    set β : ι → ℕ := fun i => α i / p
    set γ : ι → Fin p := fun i => ⟨α i % p, Nat.mod_lt _ (by omega)⟩
    rw [eq_sum_monomial y p α, hmul]
    have h1 : monotoneFiltration y β ∈ filtration (C := C) y (∑ i, β i) := Submodule.subset_span ⟨β, le_rfl, rfl⟩
    have h2 : φ (monotoneFiltration y (fun i => (γ i : ℕ))) ∈ filtration (C := C) y c :=
      filtration_monotone y (Finset.le_sup (f := dγ) (Finset.mem_univ γ)) (hdγ' γ)
    have hb : (∑ i, β i) * p ≤ d := by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun i _ => Nat.div_mul_le_self (α i) p).trans hα
    have hb2 : (∑ i, β i) * 2 ≤ (∑ i, β i) * p := Nat.mul_le_mul_left _ hp
    have hc : 2 * c ≤ d := le_max_right _ _
    exact filtration_monotone y (by omega) (filtration_mul_le y h1 h2)
  | zero => rw [hφ0]; exact zero_mem _
  | add u w _ _ hu hw => rw [hadd]; exact add_mem hu hw
  | smul a u _ hu =>
    obtain ⟨a', ha'⟩ := IsAlgClosed.exists_pow_nat_eq a (by omega : 0 < p)
    rw [Algebra.smul_def, ← ha', map_pow, hmul, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hu

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.Filtration
