import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelSubringWithIntegers
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegralityOverNormalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.IdealOperationsDefinedOver
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_levelSubringWithIntegers_of_uniformizer_pow_mul_mem (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (hO : L.subfieldIntegers ⊆ (BL : Set L.formField)) (L' : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g)
    (hLL : L.E ≤ L'.E)
    (hred : ∀ x ∈ BL, ∀ m : ℕ, 0 < m → (∃ y ∈ BL, x ^ m = L.formUniformizer * y) → ∃ y ∈ BL, x = L.formUniformizer * y)
    (f : K) (m : ℕ) (a : ℕ → K) (ha : ∀ i, i < m → a i ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E)
    (heq : f ^ m = ∑ i ∈ Finset.range m, a i * f ^ i) :
    ∀ M : ℕ, algebraMap g.Eb K L'.ϖ ^ M * f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E → f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at heq
    · exact hm
  have hϖ : algebraMap g.Eb K L'.ϖ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_levelSubringWithIntegers L BL L'.E L'.mem L'.lt.le
  have hϖ0 : algebraMap g.Eb K L'.ϖ ≠ 0 := fun h => L'.ne ((map_eq_zero _).1 h)
  intro M
  induction M with
  | zero => intro h; simpa using h
  | succ M ih =>
    intro hy
    apply ih
    have key : (algebraMap g.Eb K L'.ϖ ^ (M + 1) * f) ^ m = algebraMap g.Eb K L'.ϖ *
        ∑ i ∈ Finset.range m, a i * (algebraMap g.Eb K L'.ϖ ^ M * (algebraMap g.Eb K L'.ϖ ^ (M + 1)) ^ (m - i - 1)) *
          (algebraMap g.Eb K L'.ϖ ^ (M + 1) * f) ^ i := by
      rw [mul_pow, heq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < m := Finset.mem_range.1 hi
      obtain ⟨j, hj⟩ : ∃ j, m = i + j + 1 := ⟨m - i - 1, by omega⟩
      have hj' : m - i - 1 = j := by omega
      rw [hj', hj]; ring
    obtain ⟨z', hz', hyz⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_uniformizer_mul_of_pow_eq_uniformizer_mul L BL hO L' hLL hred hy m hm
      (sum_mem fun i hi => mul_mem (mul_mem (ha i (Finset.mem_range.1 hi))
        (mul_mem (pow_mem hϖ _) (pow_mem (pow_mem hϖ _) _))) (pow_mem hy _)) key
    have : algebraMap g.Eb K L'.ϖ ^ M * f = z' := by
      apply mul_left_cancel₀ hϖ0
      rw [← hyz]; ring
    rw [this]; exact hz'

theorem exists_pow_eq_sum_of_isIntegral (A : Subalgebra g.vE.integer K) (f : K) (hf : IsIntegral A f) :
    ∃ (m : ℕ) (a : ℕ → K), (∀ i, a i ∈ A) ∧ f ^ m = ∑ i ∈ Finset.range m, a i * f ^ i := by
  obtain ⟨p, hp, h⟩ := hf
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at h
  refine ⟨p.natDegree, fun i => -(p.coeff i : K), fun i => neg_mem (p.coeff i).2, ?_⟩
  simp only [neg_mul, Finset.sum_neg_distrib]
  have h2 : ∑ x ∈ Finset.range p.natDegree, (algebraMap A K) (p.coeff x) * f ^ x =
      ∑ x ∈ Finset.range p.natDegree, (p.coeff x : K) * f ^ x := rfl
  rw [h2] at h
  linear_combination h

theorem exists_mem_levelSubringWithIntegers_of_mem_baseChange (hdir : _root_.Desingularization.SemistableReduction.LevelSubrings.FormsDirected.{u}) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (z : K) (hz : z ∈ L.baseChangeSubalgebra BL) :
    ∃ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' ∧ z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E := by
  obtain ⟨hd, -, hc⟩ := hdir kk g K
  unfold Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.baseChangeSubalgebra at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨L, le_rfl, Subring.subset_closure (Or.inl hx)⟩
  | algebraMap c =>
    obtain ⟨L', hL', hcE⟩ := hc L (c : g.Eb)
    exact ⟨L', hL', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_levelSubringWithIntegers L BL _ hcE c.2⟩
  | add x y _ _ hx hy =>
    obtain ⟨L₁, h₁, hx⟩ := hx
    obtain ⟨L₂, h₂, hy⟩ := hy
    obtain ⟨L₃, h₁₃, h₂₃⟩ := hd L₁ L₂
    exact ⟨L₃, h₁.trans h₁₃, add_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers_mono L BL h₁₃.1 hx) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers_mono L BL h₂₃.1 hy)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨L₁, h₁, hx⟩ := hx
    obtain ⟨L₂, h₂, hy⟩ := hy
    obtain ⟨L₃, h₁₃, h₂₃⟩ := hd L₁ L₂
    exact ⟨L₃, h₁.trans h₁₃, mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers_mono L BL h₁₃.1 hx) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers_mono L BL h₂₃.1 hy)⟩

theorem exists_forall_lt_mem_levelSubringWithIntegers (hdir : _root_.Desingularization.SemistableReduction.LevelSubrings.FormsDirected.{u}) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (BL : Subalgebra kk L.formField) (a : ℕ → K)
    (ha : ∀ i, a i ∈ L.baseChangeSubalgebra BL) : ∀ m : ℕ, ∃ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' ∧ ∀ i, i < m → a i ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers L BL L'.E := by
  intro m
  induction m with
  | zero => exact ⟨L, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    obtain ⟨L₁, h₁, hx⟩ := ih
    obtain ⟨L₂, h₂, hy⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mem_levelSubringWithIntegers_of_mem_baseChange hdir L BL (a m) (ha m)
    obtain ⟨L₃, h₁₃, h₂₃⟩ := (hdir kk g K).1 L₁ L₂
    refine ⟨L₃, h₁.trans h₁₃, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers_mono L BL h₁₃.1 (hx i hi)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers_mono L BL h₂₃.1 hy
end

theorem normalizationFG_of_reducedLevelFiber_of_formsDirected (hdir : _root_.Desingularization.SemistableReduction.LevelSubrings.FormsDirected.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationFGOfReducedFiber.{u} := by
  intro kk _ _ g K _ _ A hA hF hgen L hc ht hred
  obtain ⟨t, ht⟩ := ht
  have hAB : L.comapSubalgebra A ≤ L.familyNormalizationOfLevelForm A := fun x hx =>
    Algebra.subset_adjoin (isIntegral_algebraMap (R := L.comapSubalgebra A) (x := (⟨x, hx⟩ : L.comapSubalgebra A)))
  have hO : L.subfieldIntegers ⊆ (L.familyNormalizationOfLevelForm A : Set L.formField) := by
    rintro y ⟨x, -, h1, hy⟩
    refine hAB ?_
    show L.incl y ∈ A
    rw [hy]; exact A.algebraMap_mem (⟨x, h1⟩ : g.vE.integer)
  have hAup : A ≤ L.baseChangeSubalgebra (L.familyNormalizationOfLevelForm A) := by
    have h1 : L.baseChangeSubalgebra (L.comapSubalgebra A) ≤ L.baseChangeSubalgebra (L.familyNormalizationOfLevelForm A) := Algebra.adjoin_mono (Set.image_mono hAB)
    intro x hx
    have hc' : A = L.baseChangeSubalgebra (L.comapSubalgebra A) := hc
    rw [hc'] at hx
    exact h1 hx
  have hNormalizationEq : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A = L.baseChangeSubalgebra (L.familyNormalizationOfLevelForm A) := by
    apply le_antisymm
    · intro f hf
      have hfi : IsIntegral A f := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.memNormalizeIffIsIntegral g.Eb g.vE K A f).1 hf
      obtain ⟨m, a, ha, heq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_eq_sum_of_isIntegral A f hfi
      obtain ⟨N, hN⟩ := hgen f hfi
      obtain ⟨L₁, h₁, ha₁⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_forall_lt_mem_levelSubringWithIntegers hdir L (L.familyNormalizationOfLevelForm A) a (fun i => hAup (ha i)) m
      obtain ⟨L₂, h₂, hN₂⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mem_levelSubringWithIntegers_of_mem_baseChange hdir L (L.familyNormalizationOfLevelForm A) _ (hAup hN)
      obtain ⟨L₃, h₁₃, h₂₃⟩ := (hdir kk g K).1 L₁ L₂
      have hπ0 : g.vE g.π ≠ 0 := (Valuation.ne_zero_iff _).2 g.π_ne
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (pow_pos (pos_iff_ne_zero.2 hπ0) N) L₃.lt
      have hcE : L₃.ϖ ^ M / g.π ^ N ∈ L₃.E := div_mem (pow_mem L₃.mem M) (pow_mem (L₃.le g.π_mem) N)
      have hc1 : g.vE (L₃.ϖ ^ M / g.π ^ N) ≤ 1 := by
        rw [map_div₀, map_pow, map_pow]
        exact div_le_one_of_le₀ hM.le zero_le
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_baseChangeSubalgebra_of_mem_levelSubring L (L.familyNormalizationOfLevelForm A) L₃.E (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelSubringWithIntegers_of_uniformizer_pow_mul_mem L (L.familyNormalizationOfLevelForm A) hO L₃.toDiscretelyValuedSubfield (h₁.trans h₁₃).1 hred f m a
        (fun i hi => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers_mono L _ h₁₃.1 (ha₁ i hi)) heq M ?_)
      have : algebraMap g.Eb K L₃.ϖ ^ M * f =
          algebraMap g.Eb K (L₃.ϖ ^ M / g.π ^ N) * (algebraMap g.Eb K g.π ^ N * f) := by
        rw [map_div₀, map_pow, map_pow]
        have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_ne_zero g K
        field_simp
      rw [this]
      exact mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_levelSubringWithIntegers L _ _ hcE hc1) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelSubringWithIntegers_mono L _ h₂₃.1 hN₂)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨b, hb, rfl⟩
      have hbi : IsIntegral (L.comapSubalgebra A) b := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIntegral_of_mem_normalization_over_field _ b hb
      have h : (algebraMap A K).comp (L.comapSubalgebraHom A) = L.incl.comp (algebraMap (L.comapSubalgebra A) L.formField) :=
        RingHom.ext fun _ => rfl
      exact Algebra.subset_adjoin (IsIntegral.map_of_comp_eq (L.comapSubalgebraHom A) L.incl h hbi)
  refine ⟨hNormalizationEq, ?_⟩
  rw [hNormalizationEq]
  have hfg : L.baseChangeSubalgebra (L.familyNormalizationOfLevelForm A) = A ⊔ Algebra.adjoin g.vE.integer (L.incl '' (t : Set L.formField)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨b, hb, rfl⟩
      have hb' : b ∈ Algebra.adjoin kk ((L.comapSubalgebra A : Set L.formField) ∪ (t : Set L.formField)) := by
        rw [← ht]; exact hb
      clear hb
      induction hb' using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | hx
        · exact (le_sup_left : A ≤ _) hx
        · exact (le_sup_right : _ ≤ A ⊔ _) (Algebra.subset_adjoin ⟨x, hx, rfl⟩)
      | algebraMap κ =>
        show L.incl (algebraMap kk L.formField κ) ∈ _
        rw [L.compat]
        exact Subalgebra.algebraMap_mem _ (⟨algebraMap kk g.Eb κ, g.valuation_algebraMap_le_one κ⟩ : g.vE.integer)
      | add x y _ _ hx hy => rw [SetLike.mem_coe, map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [SetLike.mem_coe, map_mul]; exact mul_mem hx hy
    · refine sup_le hAup (Algebra.adjoin_mono (Set.image_mono ?_))
      intro x hx
      show x ∈ L.familyNormalizationOfLevelForm A
      rw [ht]; exact Algebra.subset_adjoin (Or.inr hx)
  rw [hfg]
  classical
  exact hA.sup ⟨t.image L.incl, by rw [Finset.coe_image]⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
