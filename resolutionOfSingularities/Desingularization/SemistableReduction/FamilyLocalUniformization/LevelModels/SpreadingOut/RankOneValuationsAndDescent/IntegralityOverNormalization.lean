import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.UniformizerPowerAdjoin
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem isIntegral_of_mem_normalization_over_field {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) (x : K)
    (hx : x ∈ Desingularization.LogRegularModels.normalization A) : IsIntegral A x := by
  unfold Desingularization.LogRegularModels.normalization at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hy
  | algebraMap r =>
    have : algebraMap k K r = algebraMap A K (algebraMap k A r) := rfl
    rw [this]; exact isIntegral_algebraMap
  | add y z _ _ hy hz => exact hy.add hz
  | mul y z _ _ hy hz => exact hy.mul hz

theorem isIntegral_iff_of_le_of_isIntegral {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    {A A₁ : Subalgebra vk.integer K} (hle : A ≤ A₁) (hint : ∀ y ∈ A₁, IsIntegral A y) (x : K) :
    IsIntegral A₁ x ↔ IsIntegral A x := by
  let _ : Algebra A A₁ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower A A₁ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral A A₁ :=
    ⟨fun z => (isIntegral_algebraMap_iff (A := A₁) (B := K)).1 (hint z z.2)⟩
  exact ⟨fun h => isIntegral_trans x h, fun h => h.tower_top⟩

theorem exists_fg_uniformizer_pow_mul_mem_of_isIntegral {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite g.Eb) (K : Type u) [Field K]
    [Algebra g.Eb K] (A : Subalgebra g.vE.integer K) (hA : A.FG) (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A) :
    ∃ A₁ : Subalgebra g.vE.integer K, A ≤ A₁ ∧ A₁.FG ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A₁ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ∧
      ∀ x : K, IsIntegral A₁ x → ∃ n : ℕ, algebraMap g.Eb K g.π ^ n * x ∈ A₁ := by
  classical
  have hAEfg : (Algebra.adjoin g.Eb (A : Set K)).FG := by
    obtain ⟨s, hs⟩ := hA
    refine ⟨s, le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)⟩
    · rw [← hs]; exact Algebra.subset_adjoin
    · intro y hy
      have hy' : y ∈ Algebra.adjoin g.vE.integer (s : Set K) := by rw [hs]; exact hy
      induction hy' using Algebra.adjoin_induction with
      | mem z hz => exact Algebra.subset_adjoin hz
      | algebraMap r => exact (Algebra.adjoin g.Eb (s : Set K)).algebraMap_mem (r : g.Eb)
      | add a b ha' hb' ha hb => exact add_mem (ha (by rw [← hs]; exact ha')) (hb (by rw [← hs]; exact hb'))
      | mul a b ha' hb' ha hb => exact mul_mem (ha (by rw [← hs]; exact ha')) (hb (by rw [← hs]; exact hb'))
  have hAEfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (Algebra.adjoin g.Eb (A : Set K)) := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
    exact ⟨a, Algebra.subset_adjoin ha, b, Algebra.subset_adjoin hb, hb0, rfl⟩
  obtain ⟨-, T, hTfin, hT⟩ := hN hAEfg hAEfrac
  have hmul : ∀ t ∈ T, ∃ n : ℕ, IsIntegral A (algebraMap g.Eb K g.π ^ n * t) := by
    intro t ht
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isIntegral_uniformizer_pow_mul A t (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIntegral_of_mem_normalization_over_field _ t ?_)
    have : t ∈ (Desingularization.LogRegularModels.normalization (Algebra.adjoin g.Eb (A : Set K)) : Set K) := by
      rw [hT]; exact Submodule.subset_span ht
    exact this
  choose! n hn using hmul
  have hT'fin : ((fun t => algebraMap g.Eb K g.π ^ n t * t) '' T).Finite := hTfin.image _
  refine ⟨Algebra.adjoin g.vE.integer ((A : Set K) ∪ (fun t => algebraMap g.Eb K g.π ^ n t * t) '' T), ?_, ?_, ?_, ?_⟩
  · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  · rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hA.sup ⟨hT'fin.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  all_goals
    have hle : A ≤ Algebra.adjoin g.vE.integer ((A : Set K) ∪ (fun t => algebraMap g.Eb K g.π ^ n t * t) '' T) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hint : ∀ y ∈ Algebra.adjoin g.vE.integer ((A : Set K) ∪ (fun t => algebraMap g.Eb K g.π ^ n t * t) '' T),
        IsIntegral A y := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with hz | ⟨t, ht, rfl⟩
        · exact isIntegral_algebraMap (R := A) (x := (⟨z, hz⟩ : A))
        · exact hn t ht
      | algebraMap r =>
        have : algebraMap g.vE.integer K r = algebraMap A K (algebraMap g.vE.integer A r) := rfl
        rw [this]; exact isIntegral_algebraMap
      | add a b _ _ ha hb => exact ha.add hb
      | mul a b _ _ ha hb => exact ha.mul hb
  · ext x
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.memNormalizeIffIsIntegral, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.memNormalizeIffIsIntegral]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIntegral_iff_of_le_of_isIntegral hle hint x
  · intro x hx
    have hxA : IsIntegral A x := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIntegral_iff_of_le_of_isIntegral hle hint x).1 hx
    have hxE : IsIntegral (Algebra.adjoin g.Eb (A : Set K)) x := by
      let _ : Algebra A (Algebra.adjoin g.Eb (A : Set K)) := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toAdjoinBaseField A).toAlgebra
      have : IsScalarTower A (Algebra.adjoin g.Eb (A : Set K)) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact hxA.tower_top
    have hxN : x ∈ (Desingularization.LogRegularModels.normalization (Algebra.adjoin g.Eb (A : Set K)) : Set K) := Algebra.subset_adjoin hxE
    rw [hT] at hxN
    have hxS : x ∈ Submodule.span (Algebra.adjoin g.Eb (A : Set K)) T := hxN
    clear hxN hxE hxA hx
    induction hxS using Submodule.span_induction with
    | mem t ht => exact ⟨n t, Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨m₁, h₁⟩ := hy
      obtain ⟨m₂, h₂⟩ := hz
      refine ⟨m₁ + m₂, ?_⟩
      have : algebraMap g.Eb K g.π ^ (m₁ + m₂) * (y + z) =
          algebraMap g.Eb K g.π ^ m₂ * (algebraMap g.Eb K g.π ^ m₁ * y) +
          algebraMap g.Eb K g.π ^ m₁ * (algebraMap g.Eb K g.π ^ m₂ * z) := by ring
      rw [this]
      exact add_mem (mul_mem (pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizer_mem _) m₂) h₁) (mul_mem (pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizer_mem _) m₁) h₂)
    | smul a y _ hy =>
      obtain ⟨m₁, h₁⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_uniformizer_pow_mul_mem_of_mem_adjoin A a a.2
      obtain ⟨m₂, h₂⟩ := hy
      refine ⟨m₁ + m₂, ?_⟩
      have : algebraMap g.Eb K g.π ^ (m₁ + m₂) * (a • y) =
          (algebraMap g.Eb K g.π ^ m₁ * (a : K)) * (algebraMap g.Eb K g.π ^ m₂ * y) := by
        rw [Subalgebra.smul_def, smul_eq_mul]; ring
      rw [this]
      exact mul_mem (hle h₁) h₂

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
