import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.NormalizationChart
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ChartSections
open Desingularization.SemistableReduction.LevelIdeals

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions

theorem mem_spec_normalization_of_mem_spec_normalization_point {A R T : Subalgebra vk.integer K} (hR : R ∈ spec A) (hT : T ∈ spec (normalization R)) : T ∈ spec (normalization A) := by
  have hAR := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR
  obtain ⟨hL, hle, hloc⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hT
  have hLeTarget : R ≤ T := (le_normalization R).trans hle
  refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.2 ⟨hL, (normalization_mono hAR).trans hle, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
  obtain ⟨s, hs, su, hsa⟩ := exists_isUnitIn_mul_isIntegral_of_mem_spec hR (mem_normalization_iff.1 ha)
  obtain ⟨t, ht, tu, htb⟩ := exists_isUnitIn_mul_isIntegral_of_mem_spec hR (mem_normalization_iff.1 hb)
  refine ⟨s * a * t, mul_mem (mem_normalization_iff.2 hsa) (le_normalization _ ht),
    t * b * s, mul_mem (mem_normalization_iff.2 htb) (le_normalization _ hs), ?_, ?_⟩
  · exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hLeTarget tu) hu) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hLeTarget su)
  · rw [show s * a * t = a * (s * t) by ring, show t * b * s = b * (s * t) by ring,
      mul_div_mul_right _ _ (mul_ne_zero su.2.1 tu.2.1)]

end

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_form_ge_containing_finset (hdir : FieldFormsDirectedOverSubfield.{u}) (L₀ : FunctionFieldFormOverFracField g K) (s : Finset K) :
    ∃ L : FunctionFieldFormOverFracField g K, L₀ ≤ L ∧ ∀ x ∈ s, ∃ y : L.FormField, L.incl y = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L₀, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, y, hy⟩ := (hdir kk g g.F₀ K (isDiscreteAlgebraicBase_baseSubfield g)).2.1 L₁ a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨y, hy⟩
    · obtain ⟨y₁, hy₁⟩ := h1 x hx
      have : x ∈ L₂.incl.fieldRange := h12.2 (RingHom.mem_fieldRange.mpr ⟨y₁, hy₁⟩)
      exact RingHom.mem_fieldRange.mp this

theorem eventuallyLarge_isChartDefinedOverForm_of_fg (hdir : FieldFormsDirectedOverSubfield.{u}) (h1B : AdjoinHasFormOverSubfield.{u}) (h0B : HasFormMonotoneOverSubfield.{u}) (L₀ : FunctionFieldFormOverFracField g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) :
    EventuallyLarge fun L : FunctionFieldFormOverFracField g K => IsChartDefinedOverForm L A := by
  classical
  obtain ⟨s, rfl⟩ := hA
  obtain ⟨L₁, -, h1⟩ := exists_form_ge_containing_finset hdir L₀ s
  let s' : Finset L₁.FormField := s.attach.image fun x => (h1 x.1 x.2).choose
  have hs' : L₁.incl '' (s' : Set L₁.FormField) = (s : Set K) := by
    ext x
    simp only [s', Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      rw [(h1 a ha).choose_spec]; exact ha
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, (h1 x hx).choose_spec⟩
  have h2 := (h1B kk g g.F₀ K L₁ s').1
  rw [hs'] at h2
  exact ⟨L₁, fun L hL => (h0B kk g g.F₀ K L₁ L hL).1 _ h2⟩

end Desingularization.SemistableReduction.NormalizedBlowups.ChartSections
