import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.CharacterSums
universe u

section

noncomputable section

section

variable {κ : Type u} [Field κ] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter (n : Fin r → ℤ) : (Fin r → κˣ) →* κ where
  toFun l := ((∏ D, l D ^ n D : κˣ) : κ)
  map_one' := by simp
  map_mul' a b := by simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, Units.val_mul]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter_apply (n : Fin r → ℤ) (l : Fin r → κˣ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter n l = ((∏ D, l D ^ n D : κˣ) : κ) := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.exists_zpow_ne_one [Infinite κ] {k : ℤ} (hk : k ≠ 0) : ∃ x : κˣ, x ^ k ≠ 1 := by
  classical
  have hk' : 0 < k.natAbs := Int.natAbs_pos.2 hk
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
    (insert (0 : κ) (Polynomial.nthRoots k.natAbs (1 : κ)).toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_nthRoots hk'] at hx
  refine ⟨Units.mk0 x hx.1, fun h => hx.2 ?_⟩
  have h2 := congrArg Units.val ((pow_natAbs_eq_one).2 h)
  simpa [Units.val_pow_eq_pow_val] using h2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter_injective [Infinite κ] : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter (κ := κ) (r := r)) := by
  classical
  intro n m h
  by_contra hne
  obtain ⟨D, hD⟩ := Function.ne_iff.1 hne
  obtain ⟨x, hx⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.exists_zpow_ne_one (κ := κ) (sub_ne_zero.2 hD)
  have key : ∀ p : Fin r → ℤ, (∏ E, (Pi.mulSingle D x : Fin r → κˣ) E ^ p E) = x ^ p D := by
    intro p
    rw [Finset.prod_eq_single D (fun E _ hE => by rw [Pi.mulSingle_eq_of_ne hE, one_zpow])
      (fun h => absurd (Finset.mem_univ D) h), Pi.mulSingle_eq_same]
  have h1 := DFunLike.congr_fun h (Pi.mulSingle D x)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter_apply, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter_apply, key, key] at h1
  apply hx
  rw [zpow_sub, Units.ext h1, mul_inv_cancel]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.exists_character_sum_ne_zero [Infinite κ] (s : Finset (Fin r → ℤ)) (b : (Fin r → ℤ) → κ) {n₀ : Fin r → ℤ}
    (hn₀ : n₀ ∈ s) (hb : b n₀ ≠ 0) : ∃ l : Fin r → κˣ, ∑ n ∈ s, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter n l * b n ≠ 0 := by
  by_contra H
  push Not at H
  have hli := (linearIndependent_monoidHom (Fin r → κˣ) κ).comp _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter_injective (κ := κ) (r := r))
  refine hb (linearIndependent_iff'.1 hli s b ?_ n₀ hn₀)
  funext l
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← H l]
  exact Finset.sum_congr rfl fun n _ => mul_comm _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.hahnSeries_coeff_C_mul (c : κ) (x : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (g : NNReal) : (HahnSeries.C c * x).coeff g = c * x.coeff g := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.character_map_C (l : Fin r → κˣ) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter (fun D => Units.map (HahnSeries.C : κ →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ).toMonoidHom (l D)) (Multiplicative.ofAdd n) =
      HahnSeries.C (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter n l) := by
  have : (∏ D, Units.map (HahnSeries.C : κ →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ).toMonoidHom (l D) ^ n D) =
      Units.map (HahnSeries.C : κ →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ).toMonoidHom (∏ D, l D ^ n D) := by
    rw [map_prod]; simp only [map_zpow]
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter_apply, this, Units.coe_map, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.torusCharacter_apply]
  rfl

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.norm_coeff_le_of_forall_character_sum_le {κ : Type u} [Field κ] [Infinite κ] {r : ℕ} (s : Finset (Fin r → ℤ)) (a : (Fin r → ℤ) → _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
    (B : ℝ)
    (h : ∀ l : Fin r → κˣ, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (∑ n ∈ s, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter (fun D => Units.map (HahnSeries.C : κ →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ).toMonoidHom (l D))
      (Multiplicative.ofAdd n) * a n) ≤ B) :
    ∀ n ∈ s, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (a n) ≤ B := by
  classical
  have hB : 0 ≤ B := (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _).trans (h 1)
  by_cases hall : ∀ n ∈ s, a n = 0
  · intro n hn; rw [hall n hn, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero]; exact hB
  push Not at hall
  obtain ⟨n₁, hn₁s, hn₁⟩ := hall
  have hs' : (s.filter (fun n => a n ≠ 0)).Nonempty := ⟨n₁, Finset.mem_filter.2 ⟨hn₁s, hn₁⟩⟩
  obtain ⟨n₀, hn₀', ho⟩ := Finset.exists_mem_eq_inf' hs' (fun n => (a n).order)
  obtain ⟨hn₀s, hn₀⟩ := Finset.mem_filter.1 hn₀'
  set o := (s.filter (fun n => a n ≠ 0)).inf' hs' (fun n => (a n).order) with ho_def
  have hb : (a n₀).coeff o ≠ 0 := by
    rw [ho]; exact fun h0 => hn₀ (HahnSeries.coeff_order_eq_zero.1 h0)
  obtain ⟨l, hl⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.exists_character_sum_ne_zero s (fun n => (a n).coeff o) hn₀s hb
  have hc : (∑ n ∈ s, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.unitCharacter (fun D => Units.map (HahnSeries.C : κ →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ).toMonoidHom (l D))
      (Multiplicative.ofAdd n) * a n).coeff o ≠ 0 := by
    rw [HahnSeries.coeff_sum]
    simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.character_map_C, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.hahnSeries_coeff_C_mul]
    exact hl
  have hS0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  have hord := HahnSeries.order_le_of_coeff_ne_zero hc
  intro n hn
  by_cases han : a n = 0
  · rw [han, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero]; exact hB
  refine le_trans ((_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_hahnNorm_iff han hS0).2 (hord.trans ?_)) (h l)
  exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨hn, han⟩)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.CharacterSums
