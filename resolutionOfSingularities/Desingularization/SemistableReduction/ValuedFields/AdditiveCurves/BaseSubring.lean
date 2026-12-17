import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ErrorTerms
open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

theorem theta_inv (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {h : K} (hh : h ≠ 0) :
    θ h⁻¹ = (θ h)⁻¹ := by
  refine ((PowerSeries.inv_eq_iff_mul_eq_one ?_).2 ?_).symm
  · rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact hh
  · rw [← map_mul, inv_mul_cancel₀ hh, map_one]

theorem theta_div (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (a : K) {h : K}
    (hh : h ≠ 0) : θ (a / h) = θ a * (θ h)⁻¹ := by
  rw [div_eq_mul_inv, map_mul, theta_inv θ hc hh]

theorem isStrict_one (ρ : ℝ≥0) : IsStrict v ρ (1 : PowerSeries K) :=
  ⟨by simp, fun m hm => by simp [weight, coeff_one, hm.ne']⟩

theorem ne_of_isStrict {θ : K →ₐ[k] PowerSeries K} (hc : ∀ g, coeff 0 (θ g) = g) {ρ : ℝ≥0} {h : K}
    (hs : IsStrict v ρ (θ h)) : h ≠ 0 := by
  have := hs.1; rwa [hc] at this

theorem isStrict_of_ne (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {Λ : ℝ≥0}
    (hinZ : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g) {g : K} (hg : g ≠ 0) :
    IsStrict v Λ (θ g) :=
  ⟨by rw [hc]; exact hg, fun m hm => by rw [weight_zero, hc]; exact hinZ g hg m hm⟩

theorem isNull_of_liesOver (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {ρ Λ' : ℝ≥0}
    (hρ : ρ < Λ') {a : K} (hover : ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ a)))) * Λ' ^ (m + l) ≤ C) :
    IsNull v ρ (θ a) := by
  obtain ⟨C, hC⟩ := hover
  exact isNull_of_isBounded hρ (fun m => by have := hC 0 m; rwa [hc, add_zero] at this)

theorem isStrict_quotient (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {ρ : ℝ≥0} {a h : K}
    (ha : IsStrict v ρ (θ a)) (hh : IsStrict v ρ (θ h)) : IsStrict v ρ (θ (a / h)) := by
  rw [theta_div θ hc a (ne_of_isStrict hc hh)]; exact isStrict_mul ha (isStrict_inv hh)

theorem isNull_quotient (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {ρ : ℝ≥0} {a h : K}
    (ha : IsNull v ρ (θ a)) (hh : IsStrict v ρ (θ h)) (hh' : IsNull v ρ (θ h)) : IsNull v ρ (θ (a / h)) := by
  rw [theta_div θ hc a (ne_of_isStrict hc hh)]; exact isNull_mul ha (isNull_inv hh hh')

def baseAlgebra (θ : K →ₐ[k] PowerSeries K) (A : Subalgebra k K) (ρ : ℝ≥0) : Subalgebra k K where
  carrier := {g | ∃ a ∈ A, ∃ h ∈ A, IsStrict v ρ (θ h) ∧ g = a / h}
  mul_mem' := by
    rintro _ _ ⟨a, ha, h, hh, hs, rfl⟩ ⟨a', ha', h', hh', hs', rfl⟩
    refine ⟨a * a', A.mul_mem ha ha', h * h', A.mul_mem hh hh', ?_, div_mul_div_comm _ _ _ _⟩
    rw [map_mul]; exact isStrict_mul hs hs'
  add_mem' := by
    rintro _ _ ⟨a, ha, h, hh, hs, rfl⟩ ⟨a', ha', h', hh', hs', rfl⟩
    have h0 : h ≠ 0 := by intro h0; rw [h0, map_zero] at hs; exact hs.1 (by simp)
    have h0' : h' ≠ 0 := by intro h0; rw [h0, map_zero] at hs'; exact hs'.1 (by simp)
    refine ⟨a * h' + h * a', A.add_mem (A.mul_mem ha hh') (A.mul_mem hh ha'), h * h',
      A.mul_mem hh hh', ?_, div_add_div _ _ h0 h0'⟩
    rw [map_mul]; exact isStrict_mul hs hs'
  algebraMap_mem' := fun c => ⟨algebraMap k K c, A.algebraMap_mem c, 1, A.one_mem,
    by rw [map_one]; exact isStrict_one ρ, by rw [div_one]⟩

theorem mem_baseSubring_of_mem {θ : K →ₐ[k] PowerSeries K} {A : Subalgebra k K} {ρ : ℝ≥0} {a : K}
    (ha : a ∈ A) : a ∈ baseAlgebra (v := v) θ A ρ :=
  ⟨a, ha, 1, A.one_mem, by rw [map_one]; exact isStrict_one ρ, by rw [div_one]⟩

theorem inv_mem_baseSubring {θ : K →ₐ[k] PowerSeries K} {A : Subalgebra k K} {ρ : ℝ≥0} {h : K}
    (hh : h ∈ A) (hs : IsStrict v ρ (θ h)) : h⁻¹ ∈ baseAlgebra (v := v) θ A ρ :=
  ⟨1, A.one_mem, h, hh, hs, by rw [one_div]⟩

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (A : Subalgebra k K) {ρ : ℝ≥0}

include hc in
theorem index_eq_zero_iff (g : K) : initialIndex v θ ρ g ↔ IsStrict v ρ (θ g) := by
  unfold initialIndex IsStrict coeffMap
  rw [weight_zero, hc]
  simp only [weight]

include hc in
theorem isNull_baseSubring {Λ' : ℝ≥0} (hρ : ρ < Λ')
    (hover : ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ g)))) * Λ' ^ (m + l) ≤ C) :
    ∀ g ∈ baseAlgebra (v := v) θ A ρ, IsNull v ρ (θ g) := by
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩
  exact isNull_quotient θ hc (isNull_of_liesOver θ hc hρ (hover a ha)) hs (isNull_of_liesOver θ hc hρ (hover h hh))

include hc in
theorem coeff_inv_mem {h : K} (hh : h ∈ A) (hs : IsStrict v ρ (θ h))
    (hstab : ∀ g ∈ A, ∀ m, coeff m (θ g) ∈ A) (j : ℕ) :
    coeff j (θ h)⁻¹ ∈ baseAlgebra (v := v) θ A ρ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rw [coeff_inv]
  split_ifs with hj
  · rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact inv_mem_baseSubring hh hs
  · refine Subalgebra.mul_mem _ (Subalgebra.neg_mem _ ?_) (Subalgebra.sum_mem _ (fun x hx => ?_))
    · rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact inv_mem_baseSubring hh hs
    · split_ifs with h2
      · exact Subalgebra.mul_mem _ (mem_baseSubring_of_mem (hstab h hh _)) (ih _ h2)
      · exact Subalgebra.zero_mem _

include hc in
theorem stable_baseSubring (hstab : ∀ g ∈ A, ∀ m, coeff m (θ g) ∈ A) :
    ∀ g ∈ baseAlgebra (v := v) θ A ρ, ∀ l, coeff l (θ g) ∈ baseAlgebra (v := v) θ A ρ := by
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩ l
  rw [theta_div θ hc a (ne_of_isStrict hc hs), coeff_mul]
  exact Subalgebra.sum_mem _ (fun p _ => Subalgebra.mul_mem _ (mem_baseSubring_of_mem (hstab a ha _))
    (coeff_inv_mem θ hc A hh hs hstab _))

include hc in
theorem isUnit_baseSubring : ∀ g ∈ baseAlgebra (v := v) θ A ρ, initialIndex v θ ρ g → g⁻¹ ∈ baseAlgebra (v := v) θ A ρ := by
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩ hg
  rw [index_eq_zero_iff θ hc] at hg
  have hh0 := ne_of_isStrict hc hs
  have hsa : IsStrict v ρ (θ a) := by
    have : a = a / h * h := by field_simp
    rw [this, map_mul]; exact isStrict_mul hg hs
  exact ⟨h, hh, a, ha, hsa, by rw [inv_div]⟩

include hc in
theorem nontrivial_baseSubring (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h)
    (hex : ∃ g : K, g ≠ 0 ∧ ¬ IsStrict v ρ (θ g)) :
    ∃ g ∈ baseAlgebra (v := v) θ A ρ, g ≠ 0 ∧ ¬ initialIndex v θ ρ g := by
  obtain ⟨g, hg0, hgs⟩ := hex
  obtain ⟨a, ha, h, hh, rfl⟩ := hfrac g
  have ha0 : a ≠ 0 := by rintro rfl; simp at hg0
  have hh0 : h ≠ 0 := by rintro rfl; simp at hg0
  by_cases hsa : IsStrict v ρ (θ a)
  · by_cases hsh : IsStrict v ρ (θ h)
    · exact absurd (isStrict_quotient θ hc hsa hsh) hgs
    · exact ⟨h, mem_baseSubring_of_mem hh, hh0, by rw [index_eq_zero_iff θ hc]; exact hsh⟩
  · exact ⟨a, mem_baseSubring_of_mem ha, ha0, by rw [index_eq_zero_iff θ hc]; exact hsa⟩

theorem tendsto_of_isNull {f : PowerSeries K} (hf : IsNull v ρ f) :
    Tendsto (fun m => v (coeff m f) * ρ ^ m) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => absurd ha (not_lt_zero' ), fun a ha => ?_⟩
  obtain ⟨N, hN⟩ := hf a ha
  exact eventually_atTop.2 ⟨N, fun m hm => hN m hm⟩

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
