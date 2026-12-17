import Desingularization.LogResolution.UniformizationStates.WeightedCoeffSize
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision

open Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma isIndexZero_of_dominant_zero (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {g : K} (hg0 : g ≠ 0)
    (h : ∀ m, m ≠ 0 → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g 0) : IsIndexZero v θ ρ g :=
  ⟨hg0, fun m hm => by have := h m hm.ne'; rwa [weightedCoeffSize_index_zero hS, weightedCoeffSize_def] at this⟩

lemma exists_minimal_prime_pow_dominant_index {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : AlmostIterativeTaylorExpansion v θ ρ A c) :
    ∃ (q a : ℕ) (W : K), q = p ^ a ∧ W ∈ A ∧ (∀ m, m ≠ q → weightedCoeffSize v θ ρ W m < weightedCoeffSize v θ ρ W q) ∧
      ∀ g ∈ A, ∀ j, 0 < j → j < q → ¬ ∀ m, m ≠ j → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g j := by
  classical
  have hex : ∃ i, 0 < i ∧ ∃ g ∈ A, ∀ m, m ≠ i → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g i := by
    obtain ⟨g, hg, hg0, hn⟩ := hS.nontriv
    obtain ⟨i, hi, -⟩ := exists_dominant_weightedCoeffSize_eq_gaussNorm hS hg hg0
    refine ⟨i, Nat.pos_of_ne_zero fun h0 => hn ?_, g, hg, hi⟩
    subst h0; exact isIndexZero_of_dominant_zero hS hg0 hi
  obtain ⟨hq0, W, hW, hWi⟩ := Nat.find_spec hex
  have hmin : ∀ g ∈ A, ∀ j, 0 < j → j < Nat.find hex →
      ¬ ∀ m, m ≠ j → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g j :=
    fun g hg j hj hjq hgj => Nat.find_min hex hjq ⟨hj, g, hg, hgj⟩
  obtain ⟨a, r, hr, hqr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0.ne' p hp.out.ne_one
  refine ⟨Nat.find hex, a, W, ?_, hW, hWi, hmin⟩
  by_contra hne
  have hr1 : r ≠ 1 := fun h => hne (by rw [hqr, h, mul_one])
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr; exact hr (dvd_zero p)
  have hpa : 0 < p ^ a := pow_pos hp.out.pos a
  have hlq : p ^ a < Nat.find hex := by
    rw [hqr]; exact lt_mul_of_one_lt_right hpa (by omega)
  have hC : v (((Nat.find hex).choose (p ^ a) : ℕ) : K) = 1 := by
    refine valuation_natCast_eq_one_of_ne_zero (p := p) ?_
    rw [Ne, CharP.cast_eq_zero_iff K p]
    intro hd
    have hmod := choose_prime_pow_mul_modEq (p := p) a r
    rw [← hqr] at hmod
    exact hr (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have hWq : 0 < weightedCoeffSize v θ ρ W (Nat.find hex) := lt_of_le_of_lt (by positivity) (hWi 0 hq0.ne)
  obtain ⟨hs1, -⟩ := dominant_weightedCoeffSize_familyCoeff hS hW hWi hWq hlq.le hC
  exact hmin _ (hS.stab W hW (p ^ a)) (Nat.find hex - p ^ a) (by omega) (by omega) hs1

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma exists_weightedCoeffNorm_sub_X_pow_le_of_dominant (hS : AlmostIterativeTaylorExpansion v θ ρ A c) {q : ℕ} (hq : 0 < q) {W : K} (hW : W ∈ A)
    (hWi : ∀ m, m ≠ q → weightedCoeffSize v θ ρ W m < weightedCoeffSize v θ ρ W q) :
    ∃ α ∈ A, ∃ ϑ : ℝ≥0, ϑ < 1 ∧
      ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q := by
  have hρ := hS.pos
  have hWq : 0 < weightedCoeffSize v θ ρ W q := lt_of_le_of_lt (by positivity) (hWi 0 hq.ne)
  have hC1 : v (((q.choose q : ℕ)) : K) = 1 := by rw [Nat.choose_self, Nat.cast_one, v.map_one]
  obtain ⟨ha'i, ha'v⟩ := dominant_weightedCoeffSize_familyCoeff hS hW hWi hWq le_rfl hC1
  rw [Nat.sub_self] at ha'i ha'v
  have hv' : v (familyCoeff θ q W) * ρ ^ q = weightedCoeffSize v θ ρ W q := by rw [← weightedCoeffSize_index_zero hS]; exact ha'v
  have ha'0 : familyCoeff θ q W ≠ 0 := by
    intro h; rw [h, map_zero, zero_mul] at hv'; exact hWq.ne hv'
  have hid : IsIndexZero v θ ρ (familyCoeff θ q W) := isIndexZero_of_dominant_zero hS ha'0 ha'i
  have hαA := hS.unit _ (hS.stab W hW q) hid
  set α := (familyCoeff θ q W)⁻¹ with hαdef
  have hα0 : α ≠ 0 := inv_ne_zero ha'0
  have hvα : 0 < v α := by rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hα0
  have hva : v α * v (familyCoeff θ q W) = 1 := by rw [← map_mul, inv_mul_cancel₀ ha'0, map_one]
  have ha'pos : 0 < weightedCoeffSize v θ ρ (familyCoeff θ q W) 0 := by
    rw [weightedCoeffSize_index_zero hS, pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact ha'0
  obtain ⟨j, hj, -⟩ := exists_dominant_weightedCoeffSize_eq_gaussNorm hS hαA hα0
  have hjpos : 0 < weightedCoeffSize v θ ρ α j := by
    by_cases h : j = 0
    · rw [h, weightedCoeffSize_index_zero hS]; exact hvα
    · exact lt_of_le_of_lt (by positivity) (hj 0 (Ne.symm h))
  have hj0 : j = 0 := by
    by_contra hjne
    have h := Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.valuation_coeff_mul_sub_dominant_lt hρ hjpos ha'pos hj ha'i j
    rw [if_pos (add_zero j).symm, ← map_mul, inv_mul_cancel₀ ha'0, map_one, PowerSeries.coeff_one,
      if_neg hjne, zero_sub, Valuation.map_neg, map_mul] at h
    have e : Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ α) j * Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (familyCoeff θ q W)) 0 = v (PowerSeries.coeff j (θ α)) *
        v (PowerSeries.coeff 0 (θ (familyCoeff θ q W))) * ρ ^ j := by
      simp only [Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm, pow_zero, mul_one]; ring
    rw [e] at h; exact lt_irrefl _ h
  subst hj0
  have hstr := Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.valuation_coeff_mul_sub_dominant_lt hρ hWq hjpos hWi hj
  have hR : weightedCoeffSize v θ ρ W q * weightedCoeffSize v θ ρ α 0 = ρ ^ q := by
    rw [← hv', weightedCoeffSize_index_zero hS]
    calc v (familyCoeff θ q W) * ρ ^ q * v α = (v α * v (familyCoeff θ q W)) * ρ ^ q := by ring
      _ = ρ ^ q := by rw [hva, one_mul]
  have h0α : PowerSeries.coeff 0 (θ α) = α := hS.const α
  have h1 : PowerSeries.coeff q (θ W) * α = 1 := mul_inv_cancel₀ ha'0
  have hcoef : ∀ n, PowerSeries.coeff n (θ (W * α) - PowerSeries.X ^ q) =
      PowerSeries.coeff n (θ W * θ α) - (if n = q + 0 then PowerSeries.coeff q (θ W) *
        PowerSeries.coeff 0 (θ α) else 0) := by
    intro n
    rw [map_sub, PowerSeries.coeff_X_pow, add_zero, map_mul]
    split_ifs
    · rw [h0α, h1]
    · rfl
  have hlt : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n < ρ ^ q := fun n => by
    unfold Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm; rw [hcoef n, ← hR]; exact hstr n
  have hu : W * α ∈ A := A.mul_mem hW hαA
  have hT : Filter.Tendsto (fun n => Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n) Filter.atTop
      (nhds 0) := by
    refine (hS.conv _ hu).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop q] with n hn
    show v (PowerSeries.coeff n (θ (W * α))) * ρ ^ n = _
    unfold Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm; rw [map_sub, PowerSeries.coeff_X_pow, if_neg hn.ne', sub_zero]
  obtain ⟨β, hβ, hβb⟩ := Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.exists_lt_forall_le_of_tendsto_zero (pow_pos hρ q) hlt hT
  refine ⟨α, hαA, β / ρ ^ q, (div_lt_one (pow_pos hρ q)).mpr hβ, fun n => ?_⟩
  rw [div_mul_cancel₀ _ (pow_pos hρ q).ne']; exact hβb n

end

end Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision
