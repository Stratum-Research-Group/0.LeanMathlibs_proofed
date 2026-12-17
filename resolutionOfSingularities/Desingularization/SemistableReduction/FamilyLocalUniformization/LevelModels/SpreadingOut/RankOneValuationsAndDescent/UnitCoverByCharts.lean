import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLevelChart
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonvanishingIdeal
open Polynomial Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks]

theorem normalizedBlowup_oneIdeal_subset {W : Desingularization.LogRegularModels.Model kk Ks} (hW : ∀ R ∈ W, ∀ x : Ks, IsIntegral R x → x ∈ R) : Desingularization.LogRegularModels.normalizedBlowup W Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal ⊆ W := by
  rintro S ⟨R, hR, f, hf, f0, A, rfl, ⟨p, hp, rfl⟩, d⟩
  have un : ∀ x ∈ R, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt _ p) x → Desingularization.LogRegularModels.IsUnitIn R x := fun x hx u => by
    by_contra h
    exact (d.2 ⟨hx, h⟩).2 u
  have uf : Desingularization.LogRegularModels.IsUnitIn R f := un f hf ⟨d.1 hf, f0, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ p (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 (isIntegral_algebraMap
    (R := Algebra.adjoin kk ((R : Set Ks) ∪ (fun g => g / f) '' Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R))
    (x := ⟨f⁻¹, Algebra.subset_adjoin (Or.inr ⟨1, one_mem R, one_div f⟩)⟩)))⟩
  have a0 : Algebra.adjoin kk ((R : Set Ks) ∪ (fun g => g / f) '' Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R) ≤ R := Algebra.adjoin_le (by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hx
    · show y / f ∈ R
      rw [div_eq_mul_inv]
      exact mul_mem hy uf.2.2)
  have a1 : Desingularization.LogRegularModels.normalization (Algebra.adjoin kk ((R : Set Ks) ∪ (fun g => g / f) '' Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R)) ≤ R :=
    fun x hx => hW R hR x
      (IsIntegral.map_of_comp_eq (Subalgebra.inclusion a0).toRingHom (RingHom.id Ks) (by ext; rfl)
        (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 hx))
  have : Desingularization.LogRegularModels.localizationAt _ p = R := le_antisymm (Algebra.adjoin_le (by
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact a1 hx
    · exact (un b (a1 b.2) (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.isUnitIn_localizationAt hb)).2.2)) d.1
  rw [this]
  exact hR
end

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem LevelFrame.variety_subset_model {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) : D.F.X ⊆ D.spr.𝒳 := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨-, hid, -, hdn, hX⟩ := D.sp
  have hpt : ∀ R ∈ D.spr.𝒳, ∃ C, Desingularization.LogRegularModels.IsAffineChart C ∧ R ∈ Desingularization.LogRegularModels.spec C ∧ Desingularization.LogRegularModels.spec C ⊆ D.spr.𝒳 := by
    intro R hR
    obtain ⟨⟨t, -, -, htc, ht⟩, -⟩ := D.spr.var
    have hR' := hR
    rw [ht] at hR'
    obtain ⟨C, hC, hRC⟩ := Set.mem_iUnion₂.1 hR'
    exact ⟨C, htc C hC, hRC, by rw [ht]; exact Set.subset_biUnion_of_mem hC⟩
  have hone : ∀ R ∈ D.spr.𝒳, D.𝔰 R = Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R := by
    intro R hR
    obtain ⟨C, hC, hRC, hCX⟩ := hpt R hR
    obtain ⟨T, -, hTC, -, hT⟩ := hid C hC hCX
    have hCR : C ≤ R := (hB.spec_iff.1 hRC).2.1
    have h1 : (1 : L.formField) ∈ D.𝔰 R := by
      by_cases hu : Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer
      · exact hdn.2 R hR hu
      · obtain ⟨R₀, hR₀, -, rfl⟩ := D.spr.vert R hR ⟨D.spr.pin R hR, hu⟩
        rw [(hdn.1 R₀ hR₀).2]
        show L.incl 1 ∈ R₀
        rw [map_one]
        exact R₀.one_mem
    rw [hT R hRC] at h1 ⊢
    ext x
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun x _ => x ∈ R) ?_ R.zero_mem
        (fun _ _ _ _ => R.add_mem) ?_ hx
      · intro y hy
        exact hCR (hTC hy)
      · intro r y _ hy
        rw [Subalgebra.smul_def, smul_eq_mul]
        exact R.mul_mem r.2 hy
    · intro hx
      have := Submodule.smul_mem (Submodule.span R T) (⟨x, hx⟩ : R) h1
      rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
  rw [hX, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_congr hone]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_oneIdeal_subset fun R hR => by
    obtain ⟨C, hC, hRC, -⟩ := hpt R hR
    exact (hB.pt ⟨C, hC, hRC⟩).2.1

theorem existsUnitCoverByCharts (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsUnitCoverByCharts g := by
  intro A L D s _ hs hcov
  obtain ⟨f, hf, k⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_aeval_isUnitIn_mem_spec_of_spreadingOut (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk) D.spr (fun B hB' => (hs B hB').1) hcov
  obtain ⟨h0, h1, h2⟩ := Desingularization.SemistableReduction.LevelSubrings.aeval_formUniformizer_mem_subfieldIntegers_inv_mem L hf
  refine ⟨aeval L.formUniformizer f, h0, h1, h2, fun S hS => ?_, fun S hS hu => k S (D.variety_subset_model hS) hu⟩
  exact (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 (D.spr.pin S (D.variety_subset_model hS))))
    (aeval_mem_adjoin_singleton kk _)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
