import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelFormsOfIdeals
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizationForms
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupFunctionField
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem isUnitIn_restrictSubalgebra_iff {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (x : L.FormField) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) x ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).2 h2, ?_⟩
    rw [← map_inv₀]; exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).1 h2, ?_⟩
    show L.incl x⁻¹ ∈ R
    rw [map_inv₀]; exact h3

variable {K K' : Type u} [Field K] [Algebra g.Eb K] [Field K'] [Algebra g.Eb K'] {ξ : Subalgebra g.vE.integer K}

noncomputable def descentResidueHom (ρ : ξ →ₐ[g.vE.integer] K') (L : FunctionFieldForm g K) : L.restrictSubalgebra ξ →+* K' := (ρ : ξ →+* K').comp (L.restrictSubalgebraHom ξ)

variable {ρ : ξ →ₐ[g.vE.integer] K'} (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) (L : FunctionFieldForm g K) {TargetResidueField : Type u} [Field TargetResidueField] [Algebra L.E TargetResidueField]
  {ρs : L.restrictSubalgebra ξ →ₐ[L.valuation.integer] TargetResidueField} (hρs : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap (L.restrictSubalgebra ξ) ρs)
include hρ hρs

theorem ker_le_ker_descentResidueHom : RingHom.ker (ρs : L.restrictSubalgebra ξ →+* TargetResidueField) ≤ RingHom.ker (descentResidueHom ρ L) := by
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  have h1 := (hρs.2 x).1 hx
  exact (hρ.2 _).2 fun h => h1 ((isUnitIn_restrictSubalgebra_iff L ξ x).2 h)

noncomputable def residueFieldLift : TargetResidueField →+* K' :=
  RingHom.liftOfSurjective (ρs : L.restrictSubalgebra ξ →+* TargetResidueField) hρs.1 ⟨descentResidueHom ρ L, ker_le_ker_descentResidueHom hρ L hρs⟩

theorem residueFieldLift_residue_apply (x : L.restrictSubalgebra ξ) : residueFieldLift hρ L hρs (ρs x) = ρ (L.restrictSubalgebraHom ξ x) :=
  RingHom.liftOfRightInverse_comp_apply (ρs : L.restrictSubalgebra ξ →+* TargetResidueField) _ _ ⟨descentResidueHom ρ L, ker_le_ker_descentResidueHom hρ L hρs⟩ x

theorem residueFieldLift_algebraMap_of_valuation_le_one (e : L.E) (he : L.valuation e ≤ 1) : residueFieldLift hρ L hρs (algebraMap L.E TargetResidueField e) = algebraMap g.Eb K' (e : g.Eb) := by
  have h1 : algebraMap L.E TargetResidueField e = ρs (algebraMap L.valuation.integer (L.restrictSubalgebra ξ) ⟨e, he⟩) := (ρs.commutes ⟨e, he⟩).symm
  have h2 : L.restrictSubalgebraHom ξ (algebraMap L.valuation.integer (L.restrictSubalgebra ξ) ⟨e, he⟩) = algebraMap g.vE.integer ξ ⟨(e : g.Eb), he⟩ :=
    Subtype.ext (L.compat e)
  rw [h1, residueFieldLift_residue_apply, h2]
  exact ρ.commutes ⟨(e : g.Eb), he⟩

theorem residueFieldLift_algebraMap (e : L.E) : residueFieldLift hρ L hρs (algebraMap L.E TargetResidueField e) = algebraMap g.Eb K' (e : g.Eb) := by
  by_cases he : L.valuation e ≤ 1
  · exact residueFieldLift_algebraMap_of_valuation_le_one hρ L hρs e he
  · have h1 : L.valuation e⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 he))
    have h2 := residueFieldLift_algebraMap_of_valuation_le_one hρ L hρs e⁻¹ h1
    rw [map_inv₀, map_inv₀] at h2
    have h3 : ((e⁻¹ : L.E) : g.Eb) = (e : g.Eb)⁻¹ := rfl
    rw [h3, map_inv₀] at h2
    exact inv_injective h2

theorem mem_range_residueFieldLift_iff (z : K') : z ∈ Set.range (residueFieldLift hρ L hρs) ↔ ∃ y : L.restrictSubalgebra ξ, ρ (L.restrictSubalgebraHom ξ y) = z := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hρs.1 x
    exact ⟨y, (residueFieldLift_residue_apply hρ L hρs y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨ρs y, residueFieldLift_residue_apply hρ L hρs y⟩

theorem residueFieldLift_isForm_of_range_eq (LT : FunctionFieldForm g K') (hE : LT.E = L.E) (hr : ∀ z : K', z ∈ Set.range LT.incl ↔ ∃ y : L.restrictSubalgebra ξ, ρ (L.restrictSubalgebraHom ξ y) = z) :
    (∃ s : Finset TargetResidueField, IntermediateField.adjoin L.E (s : Set TargetResidueField) = ⊤) ∧
    (∀ (n : ℕ) (f : Fin n → TargetResidueField) (e : Fin n → g.Eb),
      ∑ i, algebraMap g.Eb K' (e i) * residueFieldLift hρ L hρs (f i) = 0 → (∃ i, e i ≠ 0) →
      ∃ e' : Fin n → g.Eb, (∀ i, e' i ∈ L.E) ∧ (∃ i, e' i ≠ 0) ∧ ∑ i, algebraMap g.Eb K' (e' i) * residueFieldLift hρ L hρs (f i) = 0) ∧
    ∀ x : K', ∃ (n : ℕ) (e : Fin n → g.Eb) (f : Fin n → TargetResidueField), x = ∑ i, algebraMap g.Eb K' (e i) * residueFieldLift hρ L hρs (f i) := by
  have hR : ∀ z : K', z ∈ Set.range LT.incl ↔ z ∈ Set.range (residueFieldLift hρ L hρs) := fun z => by rw [hr, mem_range_residueFieldLift_iff]
  have dn : ∀ x : TargetResidueField, ∃ y : LT.FormField, LT.incl y = residueFieldLift hρ L hρs x := fun x => (hR _).2 ⟨x, rfl⟩
  have up : ∀ y : LT.FormField, ∃ x : TargetResidueField, residueFieldLift hρ L hρs x = LT.incl y := fun y => (hR _).1 ⟨y, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := LT.fg
    choose U hU using up
    classical
    refine ⟨s.image U, ?_⟩
    have key : ∀ y : LT.FormField, y ∈ IntermediateField.adjoin LT.E (s : Set LT.FormField) →
        ∃ x ∈ IntermediateField.adjoin L.E ((s.image U : Finset TargetResidueField) : Set TargetResidueField), residueFieldLift hρ L hρs x = LT.incl y := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hy => exact ⟨U y, IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem U hy)), hU y⟩
      | algebraMap e =>
        refine ⟨algebraMap L.E TargetResidueField ⟨(e : g.Eb), hE ▸ e.2⟩, IntermediateField.algebraMap_mem _ _, ?_⟩
        rw [residueFieldLift_algebraMap, LT.compat]
      | add a b _ _ ha hb =>
        obtain ⟨x, hx, hxa⟩ := ha
        obtain ⟨x', hx', hxb⟩ := hb
        exact ⟨x + x', add_mem hx hx', by rw [map_add, map_add, hxa, hxb]⟩
      | inv a _ ha =>
        obtain ⟨x, hx, hxa⟩ := ha
        exact ⟨x⁻¹, inv_mem hx, by rw [map_inv₀, map_inv₀, hxa]⟩
      | mul a b _ _ ha hb =>
        obtain ⟨x, hx, hxa⟩ := ha
        obtain ⟨x', hx', hxb⟩ := hb
        exact ⟨x * x', mul_mem hx hx', by rw [map_mul, map_mul, hxa, hxb]⟩
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, hy⟩ := dn x
    obtain ⟨x', hx', hxy⟩ := key y (hs ▸ IntermediateField.mem_top)
    have : x = x' := (residueFieldLift hρ L hρs).injective (by rw [hxy, hy])
    rw [this]; exact hx'
  · intro n f e he hne
    choose f' hf' using fun i => dn (f i)
    obtain ⟨e', h1, h2, h3⟩ := LT.ld n f' e (by simpa only [hf'] using he) hne
    exact ⟨e', fun i => hE ▸ h1 i, h2, by simpa only [hf'] using h3⟩
  · intro x
    obtain ⟨n, e, f, hx⟩ := LT.gen x
    choose f' hf' using fun i => up (f i)
    exact ⟨n, e, f', by simpa only [hf'] using hx⟩
end

theorem eventually_exists_residueFieldForm {kk : Type u} [Field kk] (g : RankOneBase kk) (hQ : FieldFormOfResidueQuotient.{u}) {K K' : Type u} [Field K] [Algebra g.Eb K] [Field K'] [Algebra g.Eb K']
    (hn : Nonempty (FunctionFieldForm g K)) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) {ξ : Subalgebra g.vE.integer K} (hξ : ξ ∈ X)
    {ρ : ξ →ₐ[g.vE.integer] K'} (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) :
    EventuallyLarge fun L : FunctionFieldForm g K => ∃ LT : FunctionFieldForm g K', LT.E = L.E ∧ ∀ z : K', z ∈ Set.range LT.incl ↔ ∃ y : L.restrictSubalgebra ξ, ρ (L.restrictSubalgebraHom ξ y) = z := by
  obtain ⟨L₀⟩ := hn
  obtain ⟨⟨s, -, -, hs, hXe⟩, -⟩ := hX
  rw [hXe] at hξ
  obtain ⟨A₀, hA₀, p, hp, hξp⟩ := Set.mem_iUnion₂.1 hξ
  subst hξp
  obtain ⟨L₁, -, hL₁⟩ := hQ kk g K K' L₀ A₀ p (hs A₀ hA₀).1 hp ρ hρ.1
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨LT, hE, -, hr⟩ := hL₁ L hL
  exact ⟨LT, hE, hr⟩

end Desingularization.SemistableReduction.LevelIdeals
