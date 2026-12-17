import Desingularization.SemistableReduction.EquivariantFamilies.ChartSupTranslations
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

variable {Z : LaterGaussExtension Y}

theorem norm_le_one_of_mem_productChartRing (f : Ω) (hf : f ∈ productChartRing Z.R₁ (Fin.append a Y.c)) : ‖f‖ ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
  have h1' : ‖h‖ = 1 := by
    have : ‖h‖₊ = 1 := h1
    rw [← coe_nnnorm, this]; rfl
  rw [norm_div, h1', div_one]
  exact chartSupTranslations_norm_le_one ⟨g, hg⟩

theorem exists_eq_div_of_mem_localizationAtCenter (f : Ω) (hf : f ∈ localizationSetAtCenter (normValuation Ω) (productChartRing Z.R₁ (Fin.append a Y.c))) :
    ∃ p ∈ chartSupTranslations Z, ∃ q ∈ chartSupTranslations Z, ‖q‖ = 1 ∧ f = p / q := by
  have hf' : f ∈ localizationAtCenterSubalgebra (normValuation Ω) (localizationAtCenterSubalgebra (normValuation Ω) (chartSupTranslations Z)) := hf
  rw [Desingularization.SemistableReduction.LocalMonomialization.localizationAtCenterSubalgebra_idem] at hf'
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf'
  refine ⟨g, hg, h, hh, ?_, rfl⟩
  have : ‖h‖₊ = 1 := h1
  rw [← coe_nnnorm, this]; rfl

theorem norm_le_one_of_mem_localizationAtUnitNorm (σ₀ : chartSupTranslations Z →ₐ[k] Ω) (hsm : ∀ q : chartSupTranslations Z, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1) :
    ∀ f ∈ localizationAtUnitNorm (chartSupTranslations Z) σ₀, ‖f‖ ≤ 1 := fun f hf =>
  norm_le_one_of_mem_productChartRing f (localizationAtUnitNorm_le_centerSubalgebra (fun q => chartSupTranslations_norm_le_one q) hsm hf)

theorem exists_unitNorm_finset_isHenselianFunctionWithResidue (hSZ : HenselianFunctionOfMemHenselization k Ω) (Z : LaterGaussExtension Y) (Zs : Finset Ω)
    (hZs : ∀ z ∈ Zs, z ∈ localHenselization (normValuation Ω) (productChartRing Z.R₁ (Fin.append a Y.c))) :
    ∃ Dq : Finset Ω, (∀ q ∈ Dq, q ∈ chartSupTranslations Z ∧ ‖q‖ = 1) ∧
      ∀ σ₀ : chartSupTranslations Z →ₐ[k] Ω, (∀ f : chartSupTranslations Z, (f : Ω) ∈ Dq → ‖σ₀ f‖ = 1) →
        (∀ q : chartSupTranslations Z, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1) →
        ∀ z ∈ Zs, ∃ (F : (localizationAtUnitNorm (chartSupTranslations Z) σ₀ →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ localizationAtUnitNorm (chartSupTranslations Z) σ₀),
          Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne (localizationAtUnitNorm (chartSupTranslations Z) σ₀)) F ⟨z₀, hz₀⟩ ∧ F ((localizationAtUnitNorm (chartSupTranslations Z) σ₀).val : _ →+* Ω) = z ∧ ‖z - z₀‖ < 1 ∧
          (‖z₀‖ = 1 → z₀⁻¹ ∈ localizationAtUnitNorm (chartSupTranslations Z) σ₀) := by
  classical
  have hBle : ∀ f ∈ productChartRing Z.R₁ (Fin.append a Y.c), ‖f‖ ≤ 1 := fun f hf => norm_le_one_of_mem_productChartRing f hf
  have hS := fun (z : Ω) (hz : z ∈ Zs) => hSZ (productChartRing Z.R₁ (Fin.append a Y.c)) hBle z (hZs z hz)
  choose U z0 hz0 hUc hzz hUA using hS
  let U' : Finset Ω := Zs.attach.biUnion fun z => U z.1 z.2
  have hU'c : ∀ f ∈ U', f ∈ localizationSetAtCenter (normValuation Ω) (productChartRing Z.R₁ (Fin.append a Y.c)) := by
    intro f hf
    obtain ⟨z, -, hfz⟩ := Finset.mem_biUnion.1 hf
    exact hUc z.1 z.2 hfz
  have hfr := fun (f : Ω) (hf : f ∈ U') => exists_eq_div_of_mem_localizationAtCenter f (hU'c f hf)
  choose pp hpp qq hqq hq1 hpq using hfr
  let Dq : Finset Ω := U'.attach.biUnion fun f =>
    if ‖pp f.1 f.2‖ = 1 then {qq f.1 f.2, pp f.1 f.2} else {qq f.1 f.2}
  refine ⟨Dq, fun q hq => ?_, fun σ₀ hσ₀ hsm z hz => ?_⟩
  · obtain ⟨f, -, hqf⟩ := Finset.mem_biUnion.1 hq
    split_ifs at hqf with h
    · rcases Finset.mem_insert.1 hqf with rfl | h'
      · exact ⟨hqq f.1 f.2, hq1 f.1 f.2⟩
      · rw [Finset.mem_singleton] at h'; subst h'; exact ⟨hpp f.1 f.2, h⟩
    · rw [Finset.mem_singleton] at hqf; subst hqf; exact ⟨hqq f.1 f.2, hq1 f.1 f.2⟩
  · set A := localizationAtUnitNorm (chartSupTranslations Z) σ₀
    have hmem : ∀ f (hf : f ∈ U'), f ∈ A ∧ (‖f‖ = 1 → f⁻¹ ∈ A) := by
      intro f hf
      have hqD : qq f hf ∈ Dq := Finset.mem_biUnion.2 ⟨⟨f, hf⟩, Finset.mem_attach _ _, by
        split_ifs <;> simp⟩
      have hσq : ‖σ₀ ⟨qq f hf, hqq f hf⟩‖ = 1 := hσ₀ _ hqD
      refine ⟨⟨⟨pp f hf, hpp f hf⟩, ⟨qq f hf, hqq f hf⟩, hσq, hpq f hf⟩, fun h1 => ?_⟩
      have hp1 : ‖pp f hf‖ = 1 := by
        have e := congrArg norm (hpq f hf)
        rw [norm_div, hq1, div_one] at e
        rw [← e, h1]
      have hpD : pp f hf ∈ Dq := Finset.mem_biUnion.2 ⟨⟨f, hf⟩, Finset.mem_attach _ _, by simp [hp1]⟩
      have hσp : ‖σ₀ ⟨pp f hf, hpp f hf⟩‖ = 1 := hσ₀ _ hpD
      refine ⟨⟨qq f hf, hqq f hf⟩, ⟨pp f hf, hpp f hf⟩, hσp, ?_⟩
      show f⁻¹ = qq f hf / pp f hf
      conv_lhs => rw [hpq f hf]
      rw [inv_div]
    have hUA' : (↑(U z hz) : Set Ω) ⊆ A := fun f hf =>
      (hmem f (Finset.mem_biUnion.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, hf⟩)).1
    have hzA : z0 z hz ∈ A := hUA' (hz0 z hz)
    obtain ⟨F, hF, hFv⟩ := hUA z hz A hUA' hzA (norm_le_one_of_mem_localizationAtUnitNorm σ₀ hsm) (fun f hf =>
      (hmem f (Finset.mem_biUnion.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, hf⟩)).2)
    exact ⟨F, z0 z hz, hzA, hF, hFv, hzz z hz,
      (hmem _ (Finset.mem_biUnion.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, hz0 z hz⟩)).2⟩

end
end Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
