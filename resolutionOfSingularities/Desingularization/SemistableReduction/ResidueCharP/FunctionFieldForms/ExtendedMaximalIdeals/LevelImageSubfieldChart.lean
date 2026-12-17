import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LevelImageSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormExistence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinForm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K TargetResidueField : Type u} [Field K] [Algebra g.Eb K] [Field TargetResidueField] [Algebra g.Eb TargetResidueField]
variable {A : Subalgebra g.vE.integer K} {p : Ideal A}

theorem isChartDefinedOverForm_of_adjoin_eq (L : FunctionFieldForm g K) (σ : Finset K) (hσ : Algebra.adjoin g.vE.integer (σ : Set K) = A)
    (hL : ∀ x ∈ σ, ∃ y : L.FormField, L.incl y = x) :
    IsChartDefinedOverForm L A ∧ ∃ s : Finset L.FormField, (∀ y ∈ s, L.incl y ∈ σ) ∧ L.restrictSubalgebra A = Algebra.adjoin L.valuation.integer ((s : Set L.FormField)) := by
  classical
  have hsub : (σ : Set K) ⊆ L.incl '' Set.univ := by
    intro z hz
    obtain ⟨y, hy⟩ := hL z hz
    exact ⟨y, trivial, hy⟩
  obtain ⟨s, -, hs⟩ := Finset.subset_set_image_iff.mp hsub
  have h1 := adjoinHasForm kk g K L s
  rw [← Finset.coe_image, hs, hσ] at h1
  refine ⟨h1.1, s, ?_, h1.2⟩
  intro y hy
  exact hs ▸ Finset.mem_image_of_mem _ hy

theorem levelImageSubfield_le (L : FunctionFieldForm g K) (σ : Finset K) (hσ : Algebra.adjoin g.vE.integer (σ : Set K) = A)
    (hL : ∀ x ∈ σ, ∃ y : L.FormField, L.incl y = x) (hp : p.IsPrime)
    (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField) (hρ : Function.Surjective ρ) (T : Subfield TargetResidueField)
    (hE : ∀ x ∈ L.E, algebraMap g.Eb TargetResidueField x ∈ T) (hT : ∀ a ∈ σ, ∀ h : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, ρ ⟨a, h⟩ ∈ T) :
    levelImageSubfield L hp ρ hρ ≤ T := by
  obtain ⟨hch, s, hsσ, hdn⟩ := isChartDefinedOverForm_of_adjoin_eq L σ hσ hL
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hA : ∀ y ∈ L.restrictSubalgebra A, ∃ h : L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, ρ ⟨L.incl y, h⟩ ∈ T := by
    intro y hy
    rw [hdn] at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      have hm : L.incl y ∈ A := hσ ▸ Algebra.subset_adjoin (Finset.mem_coe.mpr (hsσ y hy))
      exact ⟨hAR hm, hT _ (hsσ y hy) _⟩
    | algebraMap c =>
      have hc : L.incl (algebraMap L.valuation.integer L.FormField c) = algebraMap g.Eb K ((c : L.E) : g.Eb) :=
        L.compat (c : L.E)
      have hm : algebraMap g.Eb K ((c : L.E) : g.Eb) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
        (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p).algebraMap_mem (⟨((c : L.E) : g.Eb), c.2⟩ : g.vE.integer)
      refine ⟨hc ▸ hm, ?_⟩
      have : (⟨L.incl (algebraMap L.valuation.integer L.FormField c), hc ▸ hm⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨_, hm⟩ :=
        Subtype.ext hc
      rw [this, map_algebraMap_of_valuation_le_one ρ ((c : L.E) : g.Eb) c.2]
      exact hE _ (c : L.E).2
    | add x y _ _ hx hy =>
      obtain ⟨h1, h1'⟩ := hx
      obtain ⟨h2, h2'⟩ := hy
      have hm : L.incl (x + y) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := by
        rw [map_add]
        exact add_mem h1 h2
      refine ⟨hm, ?_⟩
      have : (⟨L.incl (x + y), hm⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨_, h1⟩ + ⟨_, h2⟩ :=
        Subtype.ext (map_add _ _ _)
      rw [this]
      change ρ.toRingHom (_ + _) ∈ T
      rw [RingHom.map_add]
      exact add_mem h1' h2'
    | mul x y _ _ hx hy =>
      obtain ⟨h1, h1'⟩ := hx
      obtain ⟨h2, h2'⟩ := hy
      have hm : L.incl (x * y) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := by
        rw [map_mul]
        exact mul_mem h1 h2
      refine ⟨hm, ?_⟩
      have : (⟨L.incl (x * y), hm⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨_, h1⟩ * ⟨_, h2⟩ :=
        Subtype.ext (map_mul _ _ _)
      rw [this, map_mul]
      exact mul_mem h1' h2'
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, d, had, ha, hd, hyd⟩ := L.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt A hch hp y.2
  obtain ⟨ha1, ha2⟩ := hA a ha
  obtain ⟨hd1, hd2⟩ := hA d had
  have hdi : (L.incl d)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
    Algebra.subset_adjoin (Or.inr ⟨⟨_, had⟩, hd, rfl⟩)
  have hd0 : L.incl d ≠ 0 := by
    intro h
    apply hd
    rw [show (⟨L.incl d, had⟩ : A) = 0 from Subtype.ext h]
    exact p.zero_mem
  have h2 : ρ ⟨_, hd1⟩ * ρ ⟨_, hdi⟩ = 1 := by
    rw [← map_mul, ← map_one ρ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ hd0)
  have h3 : ρ ⟨_, hd1⟩ ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h1 : levelToQuotientField L ρ y * ρ ⟨_, hd1⟩ = ρ ⟨_, ha1⟩ := by
    show ρ (L.restrictSubalgebraHom _ y) * _ = _
    rw [← map_mul]
    congr 1
    exact Subtype.ext (by
      show L.incl (y : L.FormField) * L.incl d = L.incl a
      rw [← map_mul, hyd])
  have h4 : levelToQuotientField L ρ y = ρ ⟨_, ha1⟩ / ρ ⟨_, hd1⟩ := by
    rw [← h1, mul_div_cancel_right₀ _ h3]
  show levelToQuotientField L ρ y ∈ T
  rw [h4]
  exact div_mem ha2 hd2

end
end Desingularization.SemistableReduction.LevelIdeals
