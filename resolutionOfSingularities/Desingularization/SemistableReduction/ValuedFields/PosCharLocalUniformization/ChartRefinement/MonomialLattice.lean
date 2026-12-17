import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRefinement.FullChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRefinement.DenseValueGroup
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K : IntermediateField k Ω}

def monomialLatticeRat (C : MonomialChart w K) (ψ : Ω) (s : ℝ≥0) : Prop :=
  ∃ γ : k, γ ≠ 0 ∧ ∃ e ∈ C.R, w e = 1 ∧ ∃ a : Fin C.r → ℤ,
    ψ = algebraMap k Ω γ * e * ∏ i, C.x i ^ a i ∧ (w ψ < 1 → w ψ < s ^ monomialDegree a)

theorem monotone_of_rat (C : MonomialChart w K) {ψ : Ω} (h : C.monomial ψ) : ∃ t : ℝ≥0, t < 1 ∧ ∀ s, t ≤ s → monomialLatticeRat C ψ s := by
  obtain ⟨γ, hγ, e, he, he1, a, hψ⟩ := h
  by_cases hlt : w ψ < 1
  · obtain ⟨t, ht1, ht⟩ := exists_root_gt hlt (monomialDegree a)
    exact ⟨t, ht1, fun s hts =>
      ⟨γ, hγ, e, he, he1, a, hψ, fun _ => ht.trans_le (pow_le_pow_left₀ zero_le hts _)⟩⟩
  · exact ⟨0, zero_lt_one, fun s _ => ⟨γ, hγ, e, he, he1, a, hψ, fun h => absurd h hlt⟩⟩

theorem toricGroup : ToricGroup k Ω w := by
  intro hk K C Ψ hΨ δ hδ
  haveI : IsAlgClosed k := hk.1
  have hπ0 : 0 < w (algebraMap k Ω C.π) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 C.pi_ne
  have hd := valuation_denseRange hπ0 C.pi_lt
  obtain ⟨t, ht, ht1, htQ⟩ := exists_finite_choice (Q := monomialLatticeRat C) Ψ (fun ψ hψ => monotone_of_rat C (hΨ ψ hψ)) (max δ (1 / 2))
    (max_lt hδ (by norm_num))
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ((le_max_right δ (1 / 2)).trans ht)
  have pick : ∀ z : Ω, z ≠ 0 → w z < 1 → ∃ γ : k, γ ≠ 0 ∧ w z < w (algebraMap k Ω γ) ∧
      w (algebraMap k Ω γ) ≤ 1 ∧ t ≤ w z / w (algebraMap k Ω γ) := by
    intro z hz hz1
    have hz0 : 0 < w z := by rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hz
    have hlt : w z < min 1 (w z / t) :=
      lt_min hz1 (by rw [lt_div_iff₀ ht0]; exact mul_lt_of_lt_one_right hz0 ht1)
    obtain ⟨γ, hγ, h1, h2⟩ := hd (w z) (min 1 (w z / t)) hz0 hlt (min_le_left _ _)
    refine ⟨γ, hγ, h1, (h2.trans_le (min_le_left _ _)).le, ?_⟩
    rw [le_div_iff₀ (hz0.trans h1), mul_comm]
    exact ((lt_div_iff₀ ht0).1 (h2.trans_le (min_le_right _ _))).le
  have hx0 : C.x0 ≠ 0 := left_ne_zero_of_mul (by rw [C.prod_eq]; exact (map_ne_zero _).2 C.pi_ne)
  choose γ hγ using fun i => pick (C.x i) (C.valIndep.1 i) (C.x_mem i).2
  obtain ⟨γ₀, h0⟩ := pick C.x0 hx0 C.x0_mem.2
  have hne0 : algebraMap k Ω γ₀ ≠ 0 := (map_ne_zero _).2 h0.1
  have hne : ∀ i, algebraMap k Ω (γ i) ≠ 0 := fun i => (map_ne_zero _).2 (hγ i).1
  have hpos : ∀ z : Ω, z ≠ 0 → 0 < w z := fun z hz => by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hz
  let D : RefinementData C :=
    { γ₀ := γ₀, γ := γ, x0' := C.x0 / algebraMap k Ω γ₀, x' := fun i => C.x i / algebraMap k Ω (γ i),
      h0 := h0.1, hγ := fun i => (hγ i).1, hle0 := h0.2.2.1, hle := fun i => (hγ i).2.2.1,
      heq0 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hne0]
      heq := fun i => by rw [mul_div_assoc', mul_div_cancel_left₀ _ (hne i)]
      hlt0 := by rw [map_div₀, div_lt_one ((hpos _ hx0).trans h0.2.1)]; exact h0.2.1
      hlt := fun i => by
        rw [map_div₀, div_lt_one ((hpos _ (C.valIndep.1 i)).trans (hγ i).2.1)]; exact (hγ i).2.1 }
  have hs0 : t ≤ w D.x0' := by
    show t ≤ w (C.x0 / algebraMap k Ω γ₀); rw [map_div₀]; exact h0.2.2.2
  have hs : ∀ i, t ≤ w (D.x' i) := fun i => by
    show t ≤ w (C.x i / algebraMap k Ω (γ i)); rw [map_div₀]; exact (hγ i).2.2.2
  refine ⟨D.chart, D.chart_le, fun ψ hψ => ?_, fun i => D.monotone_coord i,
    ⟨Equiv.refl _, γ, γ₀, fun i => ⟨(hγ i).1, (hγ i).2.2.1, D.heq i⟩, h0.1, h0.2.2.1, D.heq0⟩,
    fun i => (le_max_left _ _).trans (ht.trans (hs i)), (le_max_left _ _).trans (ht.trans hs0), rfl, rfl⟩
  obtain ⟨γψ, hγψ, e, he, he1, a, hψe, hb⟩ := htQ t le_rfl ψ hψ
  exact D.chart_center_mem hs0 hs hγψ he he1 hψe hb

end Desingularization.SemistableReduction.RegularModels.LocalUniformization.ToricRefinement
