import Desingularization.LogResolution.UniformizationStates.NewtonIterationConvergence
open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

theorem map_inv_eq_inv (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {h : K} (hh : h ≠ 0) :
    θ h⁻¹ = (θ h)⁻¹ := by
  refine ((PowerSeries.inv_eq_iff_mul_eq_one ?_).2 ?_).symm
  · rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact hh
  · rw [← map_mul, inv_mul_cancel₀ hh, map_one]

theorem map_div_eq_mul_inv (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (a : K) {h : K}
    (hh : h ≠ 0) : θ (a / h) = θ a * (θ h)⁻¹ := by
  rw [div_eq_mul_inv, map_mul, map_inv_eq_inv θ hc hh]

theorem constantCoeffStrictlyDominates_one (ρ : ℝ≥0) : ConstantCoeffStrictlyDominates v ρ (1 : PowerSeries K) :=
  ⟨by simp, fun m hm => by simp [weightedValue, coeff_one, hm.ne']⟩

theorem ne_zero_of_constantCoeffStrictlyDominates {θ : K →ₐ[k] PowerSeries K} (hc : ∀ g, coeff 0 (θ g) = g) {ρ : ℝ≥0} {h : K}
    (hs : ConstantCoeffStrictlyDominates v ρ (θ h)) : h ≠ 0 := by
  have := hs.1; rwa [hc] at this

theorem constantCoeffStrictlyDominates_of_ne_zero (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {Λ : ℝ≥0}
    (hinZ : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g) {g : K} (hg : g ≠ 0) :
    ConstantCoeffStrictlyDominates v Λ (θ g) :=
  ⟨by rw [hc]; exact hg, fun m hm => by rw [weightedValue_zero_eq, hc]; exact hinZ g hg m hm⟩

theorem weightedCoeffTendsToZero_of_iterate_bounded (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {ρ Λ' : ℝ≥0}
    (hρ : ρ < Λ') {a : K} (hover : ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ a)))) * Λ' ^ (m + l) ≤ C) :
    WeightedCoeffTendsToZero v ρ (θ a) := by
  obtain ⟨C, hC⟩ := hover
  exact weightedCoeffTendsToZero_of_weightedValue_le_of_lt hρ (fun m => by have := hC 0 m; rwa [hc, add_zero] at this)

theorem constantCoeffStrictlyDominates_div (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {ρ : ℝ≥0} {a h : K}
    (ha : ConstantCoeffStrictlyDominates v ρ (θ a)) (hh : ConstantCoeffStrictlyDominates v ρ (θ h)) : ConstantCoeffStrictlyDominates v ρ (θ (a / h)) := by
  rw [map_div_eq_mul_inv θ hc a (ne_zero_of_constantCoeffStrictlyDominates hc hh)]; exact constantCoeffStrictlyDominates_mul ha (constantCoeffStrictlyDominates_inv hh)

theorem weightedCoeffTendsToZero_div (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {ρ : ℝ≥0} {a h : K}
    (ha : WeightedCoeffTendsToZero v ρ (θ a)) (hh : ConstantCoeffStrictlyDominates v ρ (θ h)) (hh' : WeightedCoeffTendsToZero v ρ (θ h)) : WeightedCoeffTendsToZero v ρ (θ (a / h)) := by
  rw [map_div_eq_mul_inv θ hc a (ne_zero_of_constantCoeffStrictlyDominates hc hh)]; exact weightedCoeffTendsToZero_mul ha (weightedCoeffTendsToZero_inv hh hh')

def strictDenominatorLocalization (θ : K →ₐ[k] PowerSeries K) (A : Subalgebra k K) (ρ : ℝ≥0) : Subalgebra k K where
  carrier := {g | ∃ a ∈ A, ∃ h ∈ A, ConstantCoeffStrictlyDominates v ρ (θ h) ∧ g = a / h}
  mul_mem' := by
    rintro _ _ ⟨a, ha, h, hh, hs, rfl⟩ ⟨a', ha', h', hh', hs', rfl⟩
    refine ⟨a * a', A.mul_mem ha ha', h * h', A.mul_mem hh hh', ?_, div_mul_div_comm _ _ _ _⟩
    rw [map_mul]; exact constantCoeffStrictlyDominates_mul hs hs'
  add_mem' := by
    rintro _ _ ⟨a, ha, h, hh, hs, rfl⟩ ⟨a', ha', h', hh', hs', rfl⟩
    have h0 : h ≠ 0 := by intro h0; rw [h0, map_zero] at hs; exact hs.1 (by simp)
    have h0' : h' ≠ 0 := by intro h0; rw [h0, map_zero] at hs'; exact hs'.1 (by simp)
    refine ⟨a * h' + h * a', A.add_mem (A.mul_mem ha hh') (A.mul_mem hh ha'), h * h',
      A.mul_mem hh hh', ?_, div_add_div _ _ h0 h0'⟩
    rw [map_mul]; exact constantCoeffStrictlyDominates_mul hs hs'
  algebraMap_mem' := fun c => ⟨algebraMap k K c, A.algebraMap_mem c, 1, A.one_mem,
    by rw [map_one]; exact constantCoeffStrictlyDominates_one ρ, by rw [div_one]⟩

theorem mem_strictDenominatorLocalization_of_mem {θ : K →ₐ[k] PowerSeries K} {A : Subalgebra k K} {ρ : ℝ≥0} {a : K}
    (ha : a ∈ A) : a ∈ strictDenominatorLocalization (v := v) θ A ρ :=
  ⟨a, ha, 1, A.one_mem, by rw [map_one]; exact constantCoeffStrictlyDominates_one ρ, by rw [div_one]⟩

theorem inv_mem_strictDenominatorLocalization {θ : K →ₐ[k] PowerSeries K} {A : Subalgebra k K} {ρ : ℝ≥0} {h : K}
    (hh : h ∈ A) (hs : ConstantCoeffStrictlyDominates v ρ (θ h)) : h⁻¹ ∈ strictDenominatorLocalization (v := v) θ A ρ :=
  ⟨1, A.one_mem, h, hh, hs, by rw [one_div]⟩

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (A : Subalgebra k K) {ρ : ℝ≥0}

include hc in
theorem isIndexZero_iff_constantCoeffStrictlyDominates (g : K) : IsIndexZero v θ ρ g ↔ ConstantCoeffStrictlyDominates v ρ (θ g) := by
  unfold IsIndexZero ConstantCoeffStrictlyDominates familyCoeff
  rw [weightedValue_zero_eq, hc]
  simp only [weightedValue]

include hc in
theorem weightedCoeffTendsToZero_of_mem_strictDenominatorLocalization {Λ' : ℝ≥0} (hρ : ρ < Λ')
    (hover : ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ g)))) * Λ' ^ (m + l) ≤ C) :
    ∀ g ∈ strictDenominatorLocalization (v := v) θ A ρ, WeightedCoeffTendsToZero v ρ (θ g) := by
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩
  exact weightedCoeffTendsToZero_div θ hc (weightedCoeffTendsToZero_of_iterate_bounded θ hc hρ (hover a ha)) hs (weightedCoeffTendsToZero_of_iterate_bounded θ hc hρ (hover h hh))

include hc in
theorem coeff_inv_mem_strictDenominatorLocalization {h : K} (hh : h ∈ A) (hs : ConstantCoeffStrictlyDominates v ρ (θ h))
    (hstab : ∀ g ∈ A, ∀ m, coeff m (θ g) ∈ A) (j : ℕ) :
    coeff j (θ h)⁻¹ ∈ strictDenominatorLocalization (v := v) θ A ρ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rw [coeff_inv]
  split_ifs with hj
  · rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact inv_mem_strictDenominatorLocalization hh hs
  · refine Subalgebra.mul_mem _ (Subalgebra.neg_mem _ ?_) (Subalgebra.sum_mem _ (fun x hx => ?_))
    · rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact inv_mem_strictDenominatorLocalization hh hs
    · split_ifs with h2
      · exact Subalgebra.mul_mem _ (mem_strictDenominatorLocalization_of_mem (hstab h hh _)) (ih _ h2)
      · exact Subalgebra.zero_mem _

include hc in
theorem coeff_mem_strictDenominatorLocalization (hstab : ∀ g ∈ A, ∀ m, coeff m (θ g) ∈ A) :
    ∀ g ∈ strictDenominatorLocalization (v := v) θ A ρ, ∀ l, coeff l (θ g) ∈ strictDenominatorLocalization (v := v) θ A ρ := by
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩ l
  rw [map_div_eq_mul_inv θ hc a (ne_zero_of_constantCoeffStrictlyDominates hc hs), coeff_mul]
  exact Subalgebra.sum_mem _ (fun p _ => Subalgebra.mul_mem _ (mem_strictDenominatorLocalization_of_mem (hstab a ha _))
    (coeff_inv_mem_strictDenominatorLocalization θ hc A hh hs hstab _))

include hc in
theorem inv_mem_strictDenominatorLocalization_of_isIndexZero : ∀ g ∈ strictDenominatorLocalization (v := v) θ A ρ, IsIndexZero v θ ρ g → g⁻¹ ∈ strictDenominatorLocalization (v := v) θ A ρ := by
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩ hg
  rw [isIndexZero_iff_constantCoeffStrictlyDominates θ hc] at hg
  have hh0 := ne_zero_of_constantCoeffStrictlyDominates hc hs
  have hsa : ConstantCoeffStrictlyDominates v ρ (θ a) := by
    have : a = a / h * h := by field_simp
    rw [this, map_mul]; exact constantCoeffStrictlyDominates_mul hg hs
  exact ⟨h, hh, a, ha, hsa, by rw [inv_div]⟩

include hc in
theorem exists_ne_zero_not_isIndexZero (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h)
    (hex : ∃ g : K, g ≠ 0 ∧ ¬ ConstantCoeffStrictlyDominates v ρ (θ g)) :
    ∃ g ∈ strictDenominatorLocalization (v := v) θ A ρ, g ≠ 0 ∧ ¬ IsIndexZero v θ ρ g := by
  obtain ⟨g, hg0, hgs⟩ := hex
  obtain ⟨a, ha, h, hh, rfl⟩ := hfrac g
  have ha0 : a ≠ 0 := by rintro rfl; simp at hg0
  have hh0 : h ≠ 0 := by rintro rfl; simp at hg0
  by_cases hsa : ConstantCoeffStrictlyDominates v ρ (θ a)
  · by_cases hsh : ConstantCoeffStrictlyDominates v ρ (θ h)
    · exact absurd (constantCoeffStrictlyDominates_div θ hc hsa hsh) hgs
    · exact ⟨h, mem_strictDenominatorLocalization_of_mem hh, hh0, by rw [isIndexZero_iff_constantCoeffStrictlyDominates θ hc]; exact hsh⟩
  · exact ⟨a, mem_strictDenominatorLocalization_of_mem ha, ha0, by rw [isIndexZero_iff_constantCoeffStrictlyDominates θ hc]; exact hsa⟩

theorem tendsto_of_weightedCoeffTendsToZero {f : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) :
    Tendsto (fun m => v (coeff m f) * ρ ^ m) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => absurd ha (not_lt_zero' ), fun a ha => ?_⟩
  obtain ⟨N, hN⟩ := hf a ha
  exact eventually_atTop.2 ⟨N, fun m hm => hN m hm⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap
