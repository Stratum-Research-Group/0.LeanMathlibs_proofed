import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedSubmoduleForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField)

theorem exists_common_factor_of_valuation_lt_one {n : ℕ} (c : Fin n → g.Eb) (hc : ∀ i, g.vE (c i) < 1) :
    ∃ c₀ : g.Eb, g.vE c₀ < 1 ∧ ∃ d : Fin n → g.Eb, (∀ i, g.vE (d i) ≤ 1) ∧ ∀ i, c i = c₀ * d i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => g.vE (c i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  by_cases h0 : c i₀ = 0
  · refine ⟨0, by simp, fun _ => 0, fun _ => by simp, fun i => ?_⟩
    have := hi₀ i (Finset.mem_univ _)
    rw [h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at this
    simp [this]
  · refine ⟨c i₀, hc i₀, fun i => c i / c i₀, fun i => ?_, fun i => by field_simp⟩
    rw [map_div₀]
    exact div_le_one_of_le₀ (hi₀ i (Finset.mem_univ _)) zero_le

theorem FunctionFieldForm.exists_eq_inclusion_add_mul_of_mem_baseChangeSubalgebra {x : K} (hx : x ∈ L.baseChangeSubalgebra S) : ∃ s ∈ S, ∃ c₀ : g.Eb, g.vE c₀ < 1 ∧ ∃ w ∈ L.baseChangeSubalgebra S,
    x = L.incl s + algebraMap g.Eb K c₀ * w := by
  obtain ⟨s, hs, n, c, t, hc, ht, hx⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra S hx
  obtain ⟨c₀, hc₀, d, hd, hcd⟩ := exists_common_factor_of_valuation_lt_one c hc
  refine ⟨s, hs, c₀, hc₀, ∑ i, algebraMap g.Eb K (d i) * L.incl (t i),
    Subalgebra.sum_mem _ fun i _ => (L.baseChangeSubalgebra S).mul_mem (L.algebraMap_mem_baseChangeSubalgebra S (hd i)) (L.inclusion_mem_baseChangeSubalgebra S (ht i)), ?_⟩
  rw [hx, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hcd i, map_mul]; ring

theorem FunctionFieldForm.exists_mul_eq_one_sub_uniformizer_pow_mul_of_not_mem (n : ℕ) {b : K} (hb : b ∈ L.baseChangeSubalgebra S) (hbn : (⟨b, hb⟩ : L.baseChangeSubalgebra S) ∉ L.extendedMaxIdeal S) :
    ∃ b' ∈ L.baseChangeSubalgebra S, ∃ z ∈ L.baseChangeSubalgebra S, b * b' = 1 - algebraMap g.Eb K (L.ϖ ^ n) * z := by
  obtain ⟨s, hs, c₀, hc₀, w, hw, hbe⟩ := L.exists_eq_inclusion_add_mul_of_mem_baseChangeSubalgebra S hb
  have hsn : s ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := by
    intro hn
    apply hbn
    have h1 := L.inclusion_mem_extendedMaxIdeal_of_mem_nonunitsIn S hn
    have h2 := Ideal.mul_mem_right (⟨w, hw⟩ : L.baseChangeSubalgebra S) _ (L.algebraMap_mem_extendedMaxIdeal S hc₀)
    have : (⟨b, hb⟩ : L.baseChangeSubalgebra S) = ⟨L.incl s, L.inclusion_mem_baseChangeSubalgebra S hn.1⟩ + ⟨algebraMap g.Eb K c₀, L.algebraMap_mem_baseChangeSubalgebra S hc₀.le⟩ * ⟨w, hw⟩ :=
      Subtype.ext (by push_cast; exact hbe)
    rw [this]; exact Ideal.add_mem _ h1 h2
  obtain ⟨hs0, hsi⟩ := ne_zero_and_inv_mem_of_notMem_nonunitsIn S hs hsn
  have hϖpos : 0 < g.vE (L.ϖ ^ n) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ L.ne))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hϖpos hc₀
  have hq : g.vE (c₀ ^ N / L.ϖ ^ n) ≤ 1 := by
    rw [map_div₀, map_pow g.vE]; exact (div_le_one hϖpos).2 hN.le
  set v : K := algebraMap g.Eb K c₀ * (L.incl s⁻¹ * w) with hv
  have hvA : v ∈ L.baseChangeSubalgebra S :=
    (L.baseChangeSubalgebra S).mul_mem (L.algebraMap_mem_baseChangeSubalgebra S hc₀.le) ((L.baseChangeSubalgebra S).mul_mem (L.inclusion_mem_baseChangeSubalgebra S hsi) hw)
  refine ⟨L.incl s⁻¹ * ∑ i ∈ Finset.range N, (-v) ^ i,
    (L.baseChangeSubalgebra S).mul_mem (L.inclusion_mem_baseChangeSubalgebra S hsi) (Subalgebra.sum_mem _ fun i _ => (L.baseChangeSubalgebra S).pow_mem ((L.baseChangeSubalgebra S).neg_mem hvA) _),
    (-1) ^ N * algebraMap g.Eb K (c₀ ^ N / L.ϖ ^ n) * (L.incl s⁻¹ * w) ^ N,
    (L.baseChangeSubalgebra S).mul_mem ((L.baseChangeSubalgebra S).mul_mem ((L.baseChangeSubalgebra S).pow_mem ((L.baseChangeSubalgebra S).neg_mem (L.baseChangeSubalgebra S).one_mem) _)
      (L.algebraMap_mem_baseChangeSubalgebra S hq)) ((L.baseChangeSubalgebra S).pow_mem ((L.baseChangeSubalgebra S).mul_mem (L.inclusion_mem_baseChangeSubalgebra S hsi) hw) _), ?_⟩
  have hbv : b = L.incl s * (1 + v) := by
    rw [hbe, hv, map_inv₀]; field_simp [(map_ne_zero L.incl).2 hs0]
  have hgeom := geom_sum_mul_neg (-v) N
  rw [sub_neg_eq_add] at hgeom
  have hc : algebraMap g.Eb K (L.ϖ ^ n) * algebraMap g.Eb K (c₀ ^ N / L.ϖ ^ n) = algebraMap g.Eb K c₀ ^ N := by
    rw [← map_mul, ← map_pow]; congr 1; have := L.ne; field_simp
  calc b * (L.incl s⁻¹ * ∑ i ∈ Finset.range N, (-v) ^ i)
      = (L.incl s * L.incl s⁻¹) * ((∑ i ∈ Finset.range N, (-v) ^ i) * (1 + v)) := by rw [hbv]; ring
    _ = 1 - (-v) ^ N := by rw [← map_mul, mul_inv_cancel₀ hs0, map_one, one_mul, hgeom]
    _ = _ := by rw [neg_pow, hv, mul_pow, ← hc]; ring

theorem FunctionFieldForm.quotientPowUniformizer_baseChangePoint_eq (n : ℕ) :
    (∀ x ∈ L.baseChangePoint S, ∃ y ∈ L.baseChangeSubalgebra S, x - y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.baseChangePoint S) {algebraMap g.Eb K (L.ϖ ^ n)}) ∧
    (∀ y ∈ L.baseChangeSubalgebra S, y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.baseChangePoint S) {algebraMap g.Eb K (L.ϖ ^ n)} →
      y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.baseChangeSubalgebra S) {algebraMap g.Eb K (L.ϖ ^ n)}) := by
  by_cases htop : L.extendedMaxIdeal S = ⊤
  · rw [L.baseChangePoint_eq_of_extendedMaxIdeal_eq_top S htop]
    exact ⟨fun x hx => ⟨x, hx, by rw [sub_self]; exact Submodule.zero_mem _⟩, fun y _ h => h⟩
  have hmax := L.extendedMaxIdeal_isMaximal_of_one_notMem S fun h1 => htop ((Ideal.eq_top_iff_one _).2 h1)
  constructor
  · intro x hx
    obtain ⟨a, b, hb, h⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hmax.isPrime (show x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra S) (L.extendedMaxIdeal S) from hx)
    obtain ⟨b', hb', z, hz, hbb⟩ := L.exists_mul_eq_one_sub_uniformizer_pow_mul_of_not_mem S n b.2 hb
    refine ⟨a * b', (L.baseChangeSubalgebra S).mul_mem a.2 hb', ?_⟩
    refine Submodule.mem_span_singleton.2 ⟨⟨x * z, (L.baseChangePoint S).mul_mem hx (L.mem_baseChangePoint_of_mem_baseChangeSubalgebra S hz)⟩, ?_⟩
    rw [Subalgebra.smul_def]
    show x * z * algebraMap g.Eb K (L.ϖ ^ n) = x - a * b'
    rw [← h]; linear_combination x * hbb
  · intro y hy hyR
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hyR
    obtain ⟨a, b, hb, h⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hmax.isPrime (show (r : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra S) (L.extendedMaxIdeal S) from r.2)
    obtain ⟨b', hb', z, hz, hbb⟩ := L.exists_mul_eq_one_sub_uniformizer_pow_mul_of_not_mem S n b.2 hb
    refine Submodule.mem_span_singleton.2 ⟨⟨a * b' + y * z, (L.baseChangeSubalgebra S).add_mem ((L.baseChangeSubalgebra S).mul_mem a.2 hb')
      ((L.baseChangeSubalgebra S).mul_mem hy hz)⟩, ?_⟩
    rw [Subalgebra.smul_def]
    show (a * b' + y * z) * algebraMap g.Eb K (L.ϖ ^ n) = y
    have hr' : (r : K) * algebraMap g.Eb K (L.ϖ ^ n) = y := by rw [← hr]; rfl
    rw [← hr', ← h]
    linear_combination ((r : K) * algebraMap g.Eb K (L.ϖ ^ n)) * hbb
end

theorem quotientPowUniformizerEqForm : QuotientPowUniformizerEqForm.{u} := by
  intro kk _ g K _ _ L R _ hP n
  have := L.quotientPowUniformizer_baseChangePoint_eq (L.restrictSubalgebra R) n
  rw [← hP] at this
  exact this

end Desingularization.SemistableReduction.LevelIdeals
