import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.MonomialBoundLogScale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogScale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem adjoinParams_empty_le (K : IntermediateField k Ω) (u : Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![u]) (![] : Fin 0 → Ω) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![u] := by
  intro x hx
  have h : IntermediateField.adjoin k (Set.range (![] : Fin 0 → Ω)) = ⊥ := by
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![u]) (![] : Fin 0 → Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![u] := by
    show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![u] ⊔ IntermediateField.adjoin k (Set.range (![] : Fin 0 → Ω)) = _
    rw [h, sup_bot_eq]
  rw [this] at hx; exact hx

noncomputable def pointOnAdjoinEmpty (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω) →ₐ[k] Ω :=
  Y.Q.comp (IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.adjoinParams_empty_le K Y.u))

theorem pointOnAdjoinEmpty_apply (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y f' = Y.Q (IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.adjoinParams_empty_le K Y.u) f') := rfl

theorem pointOnAdjoinEmpty_eq_embedding (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)),
    (f : Ω) = f' → Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y f' = Y.Q f := by
  intro f f' e
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_apply]
  congr 1
  apply Subtype.ext
  rw [IntermediateField.coe_inclusion]; exact e.symm

theorem fieldRange_pointOnAdjoinEmpty (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange = Y.Q.fieldRange := by
  ext z; simp only [AlgHom.mem_fieldRange]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩; exact ⟨⟨y, (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ _) y.2⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y y _ rfl⟩

theorem isGaussTuple_empty {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) (r : Fin 0 → ℝ≥0) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) φ (![] : Fin 0 → Ω) r := by
  refine ⟨fun i => Fin.elim0 i, fun p d => ?_⟩
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty p]
  simp

theorem map_comap_val_of_forall_mem {L : IntermediateField k Ω} {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hB : ∀ x ∈ B, x ∈ L) :
    (B.comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) L.val) = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hB x hx⟩, hx, rfl⟩

theorem norm_gaussVariable_le_one (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : ‖Y.u‖ ≤ 1 := by
  have h := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
  rw [Fin.append_left, Fin.append_left] at h
  simp only [Matrix.cons_val_zero] at h
  have : ‖Y.u‖₊ = Y.ru := h
  have h2 : ‖Y.u‖₊ ≤ 1 := by rw [this]; exact Y.ru_lt.le
  exact_mod_cast h2

theorem isAffineModel_map_pointOnAdjoinEmpty (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y)
    (A₁ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hA₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K A₁) (hA₁R : (X.C₁.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₁) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange (((A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert Y.u (Set.range (![] : Fin 0 → Ω)))).comap
      ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))) := by
  have hins : insert Y.u (Set.range (![] : Fin 0 → Ω)) = (({Y.u} : Finset Ω) : Set Ω) := by simp
  rw [hins]
  have hu1 : ∀ z ∈ ({Y.u} : Finset Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω z ≤ 1 := fun z hz => by
    rw [Finset.mem_singleton] at hz; subst hz
    change ‖Y.u‖₊ ≤ 1; exact_mod_cast Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.norm_gaussVariable_le_one Y
  have hB₀ := hA₁.sup_adjoin {Y.u} hu1
  have hLeq : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω) = K ⊔ IntermediateField.adjoin k (({Y.u} : Finset Ω) : Set Ω) := by
    apply le_antisymm
    · refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
        fin_cases i
        exact (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ (by simp))
      · rw [IntermediateField.adjoin_le_iff]; rintro x ⟨i, -⟩; exact Fin.elim0 i
    · refine sup_le (le_sup_left.trans le_sup_left) ?_
      rw [IntermediateField.adjoin_le_iff]; intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx; subst hx
      exact (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ _) ((le_sup_right : IntermediateField.adjoin k _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))
  rw [← hLeq] at hB₀
  set L₀ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω) with hL₀
  set B₀ := A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (({Y.u} : Finset Ω) : Set Ω) with hB₀def
  have hBL : ∀ x ∈ B₀, x ∈ L₀ := fun x hx => (hB₀.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  let T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω :=
    { carrier := {x | ∃ h : x ∈ L₀, ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y ⟨x, h⟩‖ ≤ 1}
      mul_mem' := by
        rintro x y ⟨hx, nx⟩ ⟨hy, ny⟩
        refine ⟨L₀.mul_mem hx hy, ?_⟩
        show ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y (⟨x, hx⟩ * ⟨y, hy⟩)‖ ≤ 1
        rw [map_mul, norm_mul]; exact mul_le_one₀ nx (norm_nonneg _) ny
      add_mem' := by
        rintro x y ⟨hx, nx⟩ ⟨hy, ny⟩
        refine ⟨L₀.add_mem hx hy, ?_⟩
        show ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y (⟨x, hx⟩ + ⟨y, hy⟩)‖ ≤ 1
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le nx ny)
      algebraMap_mem' := fun c => by
        refine ⟨L₀.algebraMap_mem (c : k), ?_⟩
        show ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y (algebraMap k L₀ (c : k))‖ ≤ 1
        rw [AlgHom.commutes]
        have hc : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω (c : k)) ≤ 1 := c.2
        exact_mod_cast hc }
  have hBT : B₀ ≤ T := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxR : x ∈ X.C₁.R := by rw [← SetLike.mem_coe, hA₁R]; exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      have hxK : x ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hxR
      refine ⟨hBL x ((le_sup_left : A₁ ≤ B₀) hx), ?_⟩
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y (IntermediateField.inclusion le_sup_left ⟨x, hxK⟩) _ rfl]
      exact (hY.1 _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X hxR)).1
    · intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx; subst hx
      have hu : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := (le_sup_right : IntermediateField.adjoin k _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
      refine ⟨(le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ L₀) hu, ?_⟩
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y ⟨Y.u, hu⟩ _ rfl, Y.Q_u ⟨Y.u, hu⟩ rfl]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.norm_gaussVariable_le_one Y
  refine ⟨Subalgebra.FG.map _ (Subalgebra.fg_of_fg_map _ (L₀.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) Subtype.val_injective (by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.map_comap_val_of_forall_mem hBL]; exact hB₀.1)), ?_, fun f => ⟨?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyL, hny⟩ := hBT hy
    change ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y y‖₊ ≤ 1
    have : ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y y‖ ≤ 1 := hny
    exact_mod_cast this
  · rintro ⟨z, rfl⟩
    obtain ⟨g, hg, h, hh, hz⟩ := (hB₀.2.2 z).1 z.2
    refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y ⟨g, hBL g hg⟩, ⟨⟨g, hBL g hg⟩, hg, rfl⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y ⟨h, hBL h hh⟩, ⟨⟨h, hBL h hh⟩, hh, rfl⟩, ?_⟩
    have hze : z = ⟨g, hBL g hg⟩ / ⟨h, hBL h hh⟩ := Subtype.ext (by rw [hz]; rfl)
    rw [hze, map_div₀]; rfl
  · rintro ⟨_, ⟨g, -, rfl⟩, _, ⟨h, -, rfl⟩, rfl⟩
    exact div_mem ⟨g, rfl⟩ ⟨h, rfl⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
