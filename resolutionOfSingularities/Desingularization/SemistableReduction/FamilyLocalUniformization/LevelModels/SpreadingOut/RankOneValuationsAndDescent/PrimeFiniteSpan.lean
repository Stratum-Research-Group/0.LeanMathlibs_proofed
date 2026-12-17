import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormOfResidueField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.KernelIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealFiniteGeneration
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EssFiniteTypeOfFGFractionField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_finite_span_eq_prime_of_isUnitIn_localizationAt (A : Subalgebra g.vE.integer K) (hFG : A.FG) (hfrac : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A) (p : Ideal A) (hp : p.IsPrime)
    (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap g.Eb K g.π)) :
    ∃ T : Set K, T.Finite ∧ T ⊆ {x | ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ p} ∧
      {x | ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ p} = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
  obtain ⟨L₀⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K A hFG hfrac)
  obtain ⟨ResField, _, _, ρ, hρ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_surjective_algHom_field_of_isUnitIn_uniformizer hp hU
  obtain ⟨L₁, -, hL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_form_of_residueField kk g K ResField L₀ A p hFG hp ρ hρ
  obtain ⟨L, h1L, hch, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₁ A hFG 0
  obtain ⟨LT, hE, -, hrange⟩ := hL L h1L
  have hle : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun x hx => Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra p hx
  let φ : A →ₐ[g.vE.integer] (⊤ : Subalgebra g.vE.integer ResField) :=
    (ρ.comp (Subalgebra.inclusion hle)).codRestrict ⊤ (fun _ => Algebra.mem_top)
  have hφ : ∀ a : A, (φ a : ResField) = ρ ⟨a, hle a.2⟩ := fun a => rfl
  have hker := Desingularization.SemistableReduction.LevelSubrings.kernelIdealDefinedOver kk g K ResField L LT hE.symm A ⊤ φ hch (fun x => by
    obtain ⟨y, hy⟩ := (hrange (ρ ⟨L.incl (x : L.formField), hle x.2⟩)).mpr ⟨⟨(x : L.formField), hle x.2⟩, rfl⟩
    exact ⟨y, hy⟩)
  have hset : {x | ∃ h : x ∈ A, φ ⟨x, h⟩ = 0} = {x | ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ p} := by
    ext x
    constructor
    · rintro ⟨h, h0⟩
      refine ⟨h, ?_⟩
      by_contra hn
      have hi : x⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal (b := ⟨x, h⟩) hn
      have hx0 : x ≠ 0 := fun h0' => hn (by
        have : (⟨x, h⟩ : A) = 0 := Subtype.ext h0'
        rw [this]; exact p.zero_mem)
      have h1 : ρ ⟨x, hle h⟩ * ρ ⟨x⁻¹, hi⟩ = 1 := by
        rw [← map_mul, ← map_one ρ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ hx0)
      have h2 : ρ ⟨x, hle h⟩ = 0 := by
        have := congrArg Subtype.val h0
        rwa [hφ] at this
      rw [h2, zero_mul] at h1
      exact zero_ne_one h1
    · rintro ⟨h, hxp⟩
      refine ⟨h, Subtype.ext ?_⟩
      rw [hφ]
      by_contra hne
      have hi := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_localizationAt_of_apply_ne_zero hp ρ hρ ⟨x, hle h⟩ hne
      have hN : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
        Desingularization.SemistableReduction.LevelSubrings.mem_nonunitsIn_localizationAt_of_mul_eq hp (hle h) (a := ⟨x, h⟩) (b := 1) ((Ideal.ne_top_iff_one p).1 hp.ne_top) hxp (by simp)
      have hx0 : x ≠ 0 := fun h0' => hne (by
        have : (⟨x, hle h⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = 0 := Subtype.ext h0'
        show ρ ⟨x, hle h⟩ = 0
        rw [this, map_zero])
      exact hN.2 ⟨hle h, hx0, hi⟩
  rw [hset] at hker
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finite_span_eq_of_isIdealDefinedOver L A hFG hch _ (fun x hx => hx.1) hker

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
