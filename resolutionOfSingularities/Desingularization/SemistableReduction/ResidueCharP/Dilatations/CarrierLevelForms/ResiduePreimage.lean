import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ImageGrading
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BaseChangeMaximalIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PresentationPreservation
import Desingularization.SemistableReduction.SncBlowups.NormalizationOfResidueImage
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']
  {ρ : ξ →+* K'}

def residuePreimage (hρ : IsResidueMap L ξ ρ) (R' : Subalgebra kk K') : Subalgebra L.valuation.integer L.FormField where
  carrier := {x | ∃ h : x ∈ ξ, ρ ⟨x, h⟩ ∈ R'}
  mul_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    exact ⟨ξ.mul_mem ha hb, by
      have : (⟨a * b, ξ.mul_mem ha hb⟩ : ξ) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [this, map_mul]; exact R'.mul_mem ea eb⟩
  add_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    exact ⟨ξ.add_mem ha hb, by
      have : (⟨a + b, ξ.add_mem ha hb⟩ : ξ) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [this, RingHom.map_add]; exact R'.add_mem ea eb⟩
  algebraMap_mem' := by
    intro c
    refine ⟨ξ.algebraMap_mem c, ?_⟩
    have : (⟨algebraMap L.valuation.integer L.FormField c, ξ.algebraMap_mem c⟩ : ξ) = algebraMap L.valuation.integer ξ c := rfl
    rw [this, hρ.compat]
    exact R'.algebraMap_mem _

theorem residuePreimage_le (hρ : IsResidueMap L ξ ρ) (R' : Subalgebra kk K') : residuePreimage hρ R' ≤ ξ := fun _ hx => hx.1

theorem apply_mem_imageSubalgebra (ρ : ξ →+* K') {R : Subalgebra L.valuation.integer L.FormField} (f : ξ) (hf : (f : L.FormField) ∈ R) : ρ f ∈ imageSubalgebra ρ R :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

theorem imageSubalgebra_mono (ρ : ξ →+* K') {R S : Subalgebra L.valuation.integer L.FormField} (h : R ≤ S) : imageSubalgebra ρ R ≤ imageSubalgebra ρ S :=
  Algebra.adjoin_mono (fun _ ⟨f, hf, e⟩ => ⟨f, h hf, e⟩)

theorem apply_ne_zero_iff_isUnitIn (hρ : IsResidueMap L ξ ρ) (f : ξ) : ρ f ≠ 0 ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (f : L.FormField) := by
  constructor
  · intro h0
    by_contra hu
    exact h0 ((hρ.ker f).2 ⟨f.2, hu⟩)
  · intro hu h0
    exact ((hρ.ker f).1 h0).2 hu

theorem map_inv_of_isUnitIn (f : ξ) (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (f : L.FormField)) : ρ ⟨(f : L.FormField)⁻¹, h.2.2⟩ = (ρ f)⁻¹ := by
  have hm : f * ⟨(f : L.FormField)⁻¹, h.2.2⟩ = 1 := Subtype.ext (by simp [h.2.1])
  have := congrArg ρ hm
  rw [map_mul, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

theorem isUnitIn_imageSubalgebra_apply_of_isUnitIn (hρ : IsResidueMap L ξ ρ) {R : Subalgebra L.valuation.integer L.FormField} (hRξ : R ≤ ξ) (f : ξ) (hf : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (f : L.FormField)) :
    Desingularization.LogRegularModels.IsUnitIn (imageSubalgebra ρ R) (ρ f) := by
  have hξ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (f : L.FormField) := ⟨hRξ hf.1, hf.2.1, hRξ hf.2.2⟩
  refine ⟨apply_mem_imageSubalgebra ρ f hf.1, (apply_ne_zero_iff_isUnitIn hρ f).2 hξ, ?_⟩
  rw [← map_inv_of_isUnitIn f hξ]
  exact apply_mem_imageSubalgebra ρ _ hf.2.2

theorem apply_mem_nonUnits_imageSubalgebra_of_mem_nonunitsIn (hρ : IsResidueMap L ξ ρ) {R : Subalgebra L.valuation.integer L.FormField} (hRξ : R ≤ ξ) (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) (f : ξ)
    (hf : (f : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : ρ f ∈ Desingularization.LogRegularModels.nonUnits (imageSubalgebra ρ R) := by
  refine ⟨apply_mem_imageSubalgebra ρ f hf.1, fun hu => hf.2 ?_⟩
  obtain ⟨g', hg, hge⟩ := exists_eq_residue_of_mem_residueImage hρ hRξ hu.2.2
  have h1 : ρ (f * g') = 1 := by rw [map_mul, hge]; exact mul_inv_cancel₀ hu.2.1
  have h0 : ρ (1 - f * g') = 0 := by rw [RingHom.map_sub, h1, map_one, sub_self]
  have hn : ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ ((1 - f * g' : ξ) : L.FormField) := fun hu' => (apply_ne_zero_iff_isUnitIn hρ _).2 hu' h0
  have hfg : (f : L.FormField) * g' ∈ R := R.mul_mem hf.1 hg
  rcases hR _ hfg with h | h
  · refine ⟨hf.1, fun h0' => h.2.1 (by rw [h0', zero_mul]), ?_⟩
    have : (f : L.FormField)⁻¹ = (g' : L.FormField) * ((f : L.FormField) * g')⁻¹ := by
      have hf0 : (f : L.FormField) ≠ 0 := fun h0' => h.2.1 (by rw [h0', zero_mul])
      have hg0 : (g' : L.FormField) ≠ 0 := fun h0' => h.2.1 (by rw [h0', mul_zero])
      field_simp
    rw [this]
    exact R.mul_mem hg h.2.2
  · exfalso
    apply hn
    have e : ((1 - f * g' : ξ) : L.FormField) = 1 - (f : L.FormField) * g' := rfl
    rw [e]
    exact ⟨hRξ h.1, h.2.1, hRξ h.2.2⟩

theorem isUnitIn_residuePreimage_of_isUnitIn_apply (hρ : IsResidueMap L ξ ρ) {R' : Subalgebra kk K'} (f : ξ) (hf : Desingularization.LogRegularModels.IsUnitIn R' (ρ f)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (residuePreimage hρ R') (f : L.FormField) := by
  have hξ := (apply_ne_zero_iff_isUnitIn hρ f).1 hf.2.1
  refine ⟨⟨f.2, hf.1⟩, hξ.2.1, ⟨hξ.2.2, ?_⟩⟩
  rw [map_inv_of_isUnitIn f hξ]; exact hf.2.2

theorem isUnitIn_apply_of_isUnitIn_residuePreimage (hρ : IsResidueMap L ξ ρ) {R' : Subalgebra kk K'} (f : ξ) (hf : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (residuePreimage hρ R') (f : L.FormField)) :
    Desingularization.LogRegularModels.IsUnitIn R' (ρ f) := by
  have hξ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (f : L.FormField) := ⟨f.2, hf.2.1, hf.2.2.1⟩
  obtain ⟨h1, h2⟩ := hf.1
  obtain ⟨h3, h4⟩ := hf.2.2
  refine ⟨h2, (apply_ne_zero_iff_isUnitIn hρ f).2 hξ, ?_⟩
  rw [← map_inv_of_isUnitIn f hξ]; exact h4

theorem isLocalSubalgebra_residuePreimage (hρ : IsResidueMap L ξ ρ) {R' : Subalgebra kk K'} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (residuePreimage hρ R') := by
  intro x hx
  obtain ⟨h, hx'⟩ := hx
  rcases hR' _ hx' with hu | hu
  · exact Or.inl (isUnitIn_residuePreimage_of_isUnitIn_apply hρ ⟨x, h⟩ hu)
  · right
    have e : ρ (1 - ⟨x, h⟩) = 1 - ρ ⟨x, h⟩ := by rw [RingHom.map_sub, map_one]
    rw [← e] at hu
    exact isUnitIn_residuePreimage_of_isUnitIn_apply hρ _ hu

theorem dominates_preimage_of_dominates_image (hρ : IsResidueMap L ξ ρ) {R : Subalgebra L.valuation.integer L.FormField} {R' : Subalgebra kk K'} (hRξ : R ≤ ξ) (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R)
    (hd : Desingularization.LogRegularModels.Dominates R' (imageSubalgebra ρ R)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (residuePreimage hρ R') R := by
  refine ⟨fun r hr => ⟨hRξ hr, hd.1 (apply_mem_imageSubalgebra ρ ⟨r, hRξ hr⟩ hr)⟩, fun r hr => ?_⟩
  have hrξ : r ∈ ξ := hRξ hr.1
  refine ⟨⟨hrξ, hd.1 (apply_mem_imageSubalgebra ρ ⟨r, hrξ⟩ hr.1)⟩, fun hu => ?_⟩
  have h1 := isUnitIn_apply_of_isUnitIn_residuePreimage hρ ⟨r, hrξ⟩ hu
  have h2 := hd.2 (apply_mem_nonUnits_imageSubalgebra_of_mem_nonunitsIn hρ hRξ hR ⟨r, hrξ⟩ hr)
  exact h2.2 h1
end

end Desingularization.SemistableReduction.LevelIdeals
