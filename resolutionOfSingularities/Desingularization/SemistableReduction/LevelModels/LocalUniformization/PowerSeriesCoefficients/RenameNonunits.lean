import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {K : Type u} [Field K] {σ σ' : Type}

open Classical in
theorem coeff_rename (e : σ → σ') (F : MvPowerSeries σ K) (d : σ' →₀ ℕ) :
    coeff d (rename e F) = if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d then coeff h.choose F else 0 := by
  rfl

theorem coeff_rename_mapDomain {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff (Finsupp.mapDomain e d) (rename e F) = coeff d F := by
  rw [coeff_rename, dif_pos ⟨d, rfl⟩]
  exact congrArg (fun d' => coeff d' F)
    (Finsupp.mapDomain_injective he (Exists.choose_spec (⟨d, rfl⟩ : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = Finsupp.mapDomain e d)))

theorem coeff_rename_eq_zero_of_not_exists {e : σ → σ'} (F : MvPowerSeries σ K) {d : σ' →₀ ℕ}
    (h : ¬ ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d) : coeff d (rename e F) = 0 := by
  rw [coeff_rename, dif_neg h]

theorem rename_eq_rename_embedding {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K) :
    rename e F = MvPowerSeries.rename (⟨e, he⟩ : σ ↪ σ') F := by
  ext d
  by_cases h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d
  · obtain ⟨d₀, rfl⟩ := h
    rw [coeff_rename_mapDomain he]
    have : Finsupp.mapDomain e d₀ = Finsupp.embDomain (⟨e, he⟩ : σ ↪ σ') d₀ := by
      rw [Finsupp.embDomain_eq_mapDomain]; rfl
    rw [this, coeff_embDomain_rename]
  · rw [coeff_rename_eq_zero_of_not_exists F h, coeff_rename_eq_zero]
    rintro ⟨d₀, hd⟩
    exact h ⟨d₀, hd⟩

theorem rename_mul {e : σ → σ'} (he : Function.Injective e) (F G : MvPowerSeries σ K) :
    rename e (F * G) = rename e F * rename e G := by
  simp only [rename_eq_rename_embedding he, map_mul]

theorem rename_one {e : σ → σ'} (he : Function.Injective e) : rename e (1 : MvPowerSeries σ K) = 1 := by
  simp only [rename_eq_rename_embedding he, map_one]

theorem rename_C {e : σ → σ'} (he : Function.Injective e) (c : K) : rename e (C c : MvPowerSeries σ K) = C c := by
  rw [rename_eq_rename_embedding he, MvPowerSeries.rename_C]

theorem rename_X {e : σ → σ'} (he : Function.Injective e) (s : σ) : rename e (X s : MvPowerSeries σ K) = X (e s) := by
  rw [rename_eq_rename_embedding he, MvPowerSeries.rename_X]; rfl

theorem rename_pow {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K) (n : ℕ) :
    rename e (F ^ n) = rename e F ^ n := by
  simp only [rename_eq_rename_embedding he, map_pow]

theorem rename_prod {e : σ → σ'} (he : Function.Injective e) {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) :
    rename e (∏ i ∈ s, F i) = ∏ i ∈ s, rename e (F i) := by
  simp only [rename_eq_rename_embedding he, map_prod]

theorem rename_add {e : σ → σ'} (he : Function.Injective e) (F G : MvPowerSeries σ K) :
    rename e (F + G) = rename e F + rename e G := by
  simp only [rename_eq_rename_embedding he, map_add]

theorem rename_sum {e : σ → σ'} (he : Function.Injective e) {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) :
    rename e (∑ i ∈ s, F i) = ∑ i ∈ s, rename e (F i) := by
  simp only [rename_eq_rename_embedding he, map_sum]

end
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (z : Subalgebra vk.integer K)

theorem zero_mem_nonunitsIn : (0 : K) ∈ nonunitsIn z := ⟨z.zero_mem, fun h => h.2.1 rfl⟩

theorem isUnitIn_or_mem_nonunitsIn {x : K} (hx : x ∈ z) : IsUnitIn z x ∨ x ∈ nonunitsIn z := by
  by_cases h : IsUnitIn z x
  · exact Or.inl h
  · exact Or.inr ⟨hx, h⟩

theorem mul_mem_nonunitsIn {a b : K} (ha : a ∈ z) (hb : b ∈ nonunitsIn z) : a * b ∈ nonunitsIn z := by
  refine ⟨z.mul_mem ha hb.1, fun h => hb.2 ⟨hb.1, ?_, ?_⟩⟩
  · rintro rfl; exact h.2.1 (mul_zero a)
  · have ha0 : a ≠ 0 := by rintro rfl; exact h.2.1 (zero_mul b)
    have : b⁻¹ = a * (a * b)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    rw [this]; exact z.mul_mem ha h.2.2

theorem add_mem_nonunitsIn (hz : IsLocalSubalgebra z) {a b : K} (ha : a ∈ nonunitsIn z) (hb : b ∈ nonunitsIn z) : a + b ∈ nonunitsIn z := by
  refine ⟨z.add_mem ha.1 hb.1, fun h => ?_⟩
  have hu := h.2.2
  have h1 : a * (a + b)⁻¹ ∈ nonunitsIn z := by rw [mul_comm]; exact mul_mem_nonunitsIn z hu ha
  have h2 : b * (a + b)⁻¹ ∈ nonunitsIn z := by rw [mul_comm]; exact mul_mem_nonunitsIn z hu hb
  have h3 : 1 - a * (a + b)⁻¹ = b * (a + b)⁻¹ := by
    have : (a + b) * (a + b)⁻¹ = 1 := mul_inv_cancel₀ h.2.1
    rw [← this]; ring
  rcases hz _ h1.1 with h4 | h4
  · exact h1.2 h4
  · rw [h3] at h4; exact h2.2 h4

theorem sum_mem_nonunitsIn (hz : IsLocalSubalgebra z) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ nonunitsIn z) :
    ∑ i ∈ s, f i ∈ nonunitsIn z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_nonunitsIn z
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact add_mem_nonunitsIn z hz (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_iff_isUnit (x : z) : IsUnitIn z (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ h0
  · intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    have hy' : (x : K) * (y : K) = 1 := by simpa using congrArg Subtype.val hy
    have h0 : (x : K) ≠ 0 := by rintro h0; rw [h0, zero_mul] at hy'; exact zero_ne_one hy'
    refine ⟨x.2, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hy']; exact y.2

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
