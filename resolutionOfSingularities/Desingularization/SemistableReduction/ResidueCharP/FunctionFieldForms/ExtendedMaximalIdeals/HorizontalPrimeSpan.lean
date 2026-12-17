import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ResidueQuotientFieldForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.KernelForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealFormFiniteGeneration
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BareResidueField
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormExistence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EssentialFiniteType
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_finite_span_eq_prime_of_isUnitIn_uniformizer (A : Subalgebra g.vE.integer K) (hFG : A.FG) (hfrac : HasFractionField A) (p : Ideal A) (hp : p.IsPrime)
    (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap g.Eb K g.π)) :
    ∃ T : Set K, T.Finite ∧ T ⊆ {x | ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ p} ∧
      {x | ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ p} = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
  obtain ⟨L₀⟩ := fieldFormExists kk g K (essFiniteTypeOfFG kk g K A hFG hfrac)
  obtain ⟨TargetResidueField, _, _, ρ, hρ⟩ := exists_surjective_residueField_of_isUnitIn_uniformizer hp hU
  obtain ⟨L₁, -, hL⟩ := fieldFormOfResidueQuotient kk g K TargetResidueField L₀ A p hFG hp ρ hρ
  obtain ⟨L, h1L, hch, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₁ A hFG 0
  obtain ⟨LT, hE, -, hrange⟩ := hL L h1L
  have hle : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun x hx => mem_localizationAt_of_mem_rankOneBase p hx
  let φ : A →ₐ[g.vE.integer] (⊤ : Subalgebra g.vE.integer TargetResidueField) :=
    (ρ.comp (Subalgebra.inclusion hle)).codRestrict ⊤ (fun _ => Algebra.mem_top)
  have hφ : ∀ a : A, (φ a : TargetResidueField) = ρ ⟨a, hle a.2⟩ := fun a => rfl
  have hker := kernelHasForm kk g K TargetResidueField L LT hE.symm A ⊤ φ hch (fun x => by
    obtain ⟨y, hy⟩ :=
      (hrange (ρ ⟨L.incl (x : L.FormField), hle x.2⟩)).mpr ⟨⟨(x : L.FormField), hle x.2⟩, rfl⟩
    exact ⟨y, hy⟩)
  have hset : {x | ∃ h : x ∈ A, φ ⟨x, h⟩ = 0} = {x | ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ p} := by
    ext x
    constructor
    · rintro ⟨h, h0⟩
      refine ⟨h, ?_⟩
      by_contra hn
      have hi : x⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := inv_mem_localizationAt_rankOneBase (b := ⟨x, h⟩) hn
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
      have hi := inv_mem_localizationAt_of_map_ne_zero hp ρ hρ ⟨x, hle h⟩ hne
      have hN : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
        mem_nonunitsIn_localizationAt_of_mul_mem_rankOneBase hp (hle h) (a := ⟨x, h⟩) (b := 1) ((Ideal.ne_top_iff_one p).1 hp.ne_top) hxp (by simp)
      have hx0 : x ≠ 0 := fun h0' => hne (by
        have : (⟨x, hle h⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = 0 := Subtype.ext h0'
        show ρ ⟨x, hle h⟩ = 0
        rw [this, map_zero])
      exact hN.2 ⟨hle h, hx0, hi⟩
  rw [hset] at hker
  exact exists_finite_span_eq_of_isIdealDefinedOverForm L A hFG hch _ (fun x hx => hx.1) hker

end
end Desingularization.SemistableReduction.LevelIdeals
