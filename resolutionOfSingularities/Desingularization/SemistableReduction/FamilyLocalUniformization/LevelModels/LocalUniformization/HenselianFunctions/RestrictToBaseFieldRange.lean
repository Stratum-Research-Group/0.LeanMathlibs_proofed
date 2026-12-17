import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AffineModelPointOnAdjoinEmpty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ExpNegEpsProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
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

theorem pointOnAdjoinEmpty_eq_restrictToBase (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)) (hf : (f : Ω) ∈ K) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y f = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨f, hf⟩ :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y (IntermediateField.inclusion (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) ⟨(f : Ω), hf⟩) f
    (by rw [IntermediateField.coe_inclusion])

theorem mem_adjoinParams_empty_of_mem (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) {z : Ω} (hz : z ∈ K) : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω) :=
  (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω))
    ((le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hz)

theorem restrictToBase_mem_fieldRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) {z : Ω} (hz : z ∈ K) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨z, hz⟩ ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.mem_adjoinParams_empty_of_mem Y hz⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_restrictToBase Y ⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.mem_adjoinParams_empty_of_mem Y hz⟩ hz⟩

theorem gaussVariable_mem_adjoinParams (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] :=
  (le_sup_right : IntermediateField.adjoin k _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)

theorem gaussVariable_mem_fieldRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Y.u ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨Y.u, (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω))
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.gaussVariable_mem_adjoinParams Y)⟩,
    by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y ⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.gaussVariable_mem_adjoinParams Y⟩ _ rfl, Y.Q_u ⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.gaussVariable_mem_adjoinParams Y⟩ rfl]⟩

theorem gaussVariable_ne_zero (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Y.u ≠ 0 := by
  have h := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
  rw [Fin.append_left, Fin.append_left] at h
  simp only [Matrix.cons_val_zero] at h
  have : ‖Y.u‖₊ = Y.ru := h
  intro h0
  rw [h0, nnnorm_zero] at this
  exact Y.ru_pos.ne this

theorem nnnorm_restrictToBase_of_norm_eq_one (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) {e : Ω} (he : e ∈ X.C₃.R) (heK : e ∈ K) (he1 : ‖e‖ = 1) :
    ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨e, heK⟩‖₊ = 1 := by
  have := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_restrictToBase_le_and_sub_lt Y hY ⟨e, heK⟩ he).2.2
  have h2 : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨e, heK⟩‖ = 1 := by
    rw [← he1]; exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.norm_eq_of_norm_sub_lt (by rw [he1]; exact this)
  exact Subtype.ext h2

theorem restrictToBase_mem_ring_of_generators (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (R : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange)
    (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hB : (X.C₃.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B) (s : Finset Ω)
    (hs : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (s : Set Ω) = B)
    (hsR : ∀ z ∈ s, ∀ hz : z ∈ K, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨z, hz⟩ ∈ R.R) :
    ∀ f (hf : f ∈ X.C₃.R), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ hf⟩ ∈ R.R := by
  have hBR : ∀ z ∈ B, z ∈ X.C₃.R := fun z hz => by
    rw [← SetLike.mem_coe, hB]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
  let T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω :=
    (R.R.comap ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map
      (K.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))
  have hBT : B ≤ T := by
    rw [← hs]; refine Algebra.adjoin_le ?_
    intro z hz
    have hzK : z ∈ K :=
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ (hBR z (by rw [← hs]; exact Algebra.subset_adjoin hz))
    exact ⟨⟨z, hzK⟩, hsR z hz hzK, rfl⟩
  have hBq : ∀ z (hz : z ∈ B), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ (hBR z hz)⟩ ∈ R.R := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hBT hz
    have : y = ⟨z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ (hBR z hz)⟩ := Subtype.ext hyz
    rw [← this]; exact hy
  intro f hf
  have hf' : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := by rw [← hB]; exact hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf'
  have hgK := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ (hBR g hg)
  have hhK := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ (hBR h hh)
  have hfe : (⟨g / h, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ hf⟩ : K) = ⟨g, hgK⟩ / ⟨h, hhK⟩ := Subtype.ext (by simp)
  rw [hfe, map_div₀, div_eq_mul_inv]
  exact R.R.mul_mem (hBq g hg) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.inv_mem_chart_ring_of_norm_eq_one R (hBq h hh)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.nnnorm_restrictToBase_of_norm_eq_one Y hY (hBR h hh) hhK (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eq_one_of_normValuation_eq_one hh1)))

theorem exists_chart_fieldRange_pointOnAdjoinEmpty (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)))
    (hEps : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExpNegEpsBoundedMonotoneTendsToOne k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (hE₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange)
    (hF₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsFull (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange)
    (A₁ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hA₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K A₁)
    (hA₁R : (X.C₁.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₁)
    (θ₀ : ℝ≥0) (hθ₀ : θ₀ < 1) :
    ∃ R₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange,
      R₁.HasMonomialDenominatorsOver (((A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
          (insert Y.u (Set.range (![] : Fin 0 → Ω)))).comap
        ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map
          ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))) ∧
      (∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω), (f : Ω) ∈ X.C₃.R →
        Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y f ∈ R₁.R ∧ (X.C₃.IsMonomial f → R₁.IsMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y f))) ∧
      R₁.IsMonomial Y.u ∧ θ₀ < R₁.expNegEps := by
  classical
  obtain ⟨B, hBaff, hB⟩ := X.C₃.aff
  obtain ⟨s, hs⟩ := hBaff.1
  have hBR : ∀ z ∈ B, z ∈ X.C₃.R := fun z hz => by
    rw [← SetLike.mem_coe, hB]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
  have hsR3 : ∀ z ∈ s, z ∈ X.C₃.R := fun z hz =>
    hBR z (by rw [← hs]; exact Algebra.subset_adjoin hz)
  have hsK : ∀ z ∈ s, z ∈ K := fun z hz => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ (hsR3 z hz)
  let gq : Ω → Ω := fun z => if h : z ∈ K then Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨z, h⟩ else 0
  have hgq : ∀ z (h : z ∈ K), gq z = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨z, h⟩ := fun z h => dif_pos h
  have hxK : ∀ l, X.C₃.x l ∈ K := fun l => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ (X.C₃.x_mem l).1
  let Ψ : Finset Ω :=
    ((s.image gq ∪ Finset.univ.image (fun l => gq (X.C₃.x l))) ∪ {Y.u}).filter (· ≠ 0)
  have hΨ : ∀ ψ ∈ Ψ, ψ ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange ∧ ψ ≠ 0 := by
    intro ψ hψ
    simp only [Ψ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.mem_univ, true_and] at hψ
    refine ⟨?_, hψ.2⟩
    rcases hψ.1 with (⟨z, hz, rfl⟩ | ⟨l, rfl⟩) | rfl
    · rw [hgq z (hsK z hz)]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.restrictToBase_mem_fieldRange Y _
    · rw [hgq _ (hxK l)]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.restrictToBase_mem_fieldRange Y _
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.gaussVariable_mem_fieldRange Y
  obtain ⟨R, hRA, hRS⟩ := hE₁ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isAffineModel_map_pointOnAdjoinEmpty hw Y hY A₁ hA₁ hA₁R) Ψ hΨ
  have hsR : ∀ z ∈ s, ∀ hz : z ∈ K, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨z, hz⟩ ∈ R.R := by
    intro z hz hzK
    by_cases h0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨z, hzK⟩ = 0
    · rw [h0]; exact zero_mem _
    · have hin : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨z, hzK⟩ ∈ Ψ := by
        simp only [Ψ, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
          Finset.mem_singleton]
        exact ⟨Or.inl (Or.inl ⟨z, hz, hgq z hzK⟩), h0⟩
      refine (hRS _ hin).2.1 ?_
      have := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_restrictToBase_le_and_sub_lt Y hY ⟨z, hzK⟩ (hsR3 z hz)).1
      change ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨z, hzK⟩‖₊ ≤ 1
      exact_mod_cast this
  have hxM : ∀ l, R.IsMonomial (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨X.C₃.x l, hxK l⟩) := by
    intro l
    have hne : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨X.C₃.x l, hxK l⟩ ≠ 0 := by
      intro h0
      have := hY.2.1 l
        (IntermediateField.inclusion (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) ⟨X.C₃.x l, hxK l⟩) rfl
      change ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨X.C₃.x l, hxK l⟩‖ = _ at this
      rw [h0, norm_zero] at this
      exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.boundaryCoord_ne_zero X.C₃ l (norm_eq_zero.1 this.symm)
    have hin : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨X.C₃.x l, hxK l⟩ ∈ Ψ := by
      simp only [Ψ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
        Finset.mem_univ, true_and]
      exact ⟨Or.inl (Or.inr ⟨l, hgq _ (hxK l)⟩), hne⟩
    exact (hRS _ hin).1
  have huM : R.IsMonomial Y.u := (hRS Y.u (by simp [Ψ, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.gaussVariable_ne_zero Y])).1
  have hRq := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.restrictToBase_mem_ring_of_generators Y hY R B hB s hs hsR
  obtain ⟨R₁, hLE, hθ⟩ := (hEps _ hE₁ R).2.2.2 hF₁ θ₀ hθ₀
  refine ⟨R₁, hRA.trans_isRefinedBy hLE, fun f hf => ?_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_of_isRefinedBy hLE huM, hθ⟩
  have hfK := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ hf
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_restrictToBase Y f hfK]
  refine ⟨hLE.1.1 (hRq _ hf), fun hM => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_of_isRefinedBy hLE ?_⟩
  obtain ⟨γ, hγ0, e, he, he1, m, hm⟩ := hM
  have heK := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₃ he
  have hfe : (⟨(f : Ω), hfK⟩ : K) =
      algebraMap k K γ * ⟨e, heK⟩ * ∏ l, (⟨X.C₃.x l, hxK l⟩ : K) ^ m l :=
    Subtype.ext (by show (f : Ω) = _; rw [hm]; push_cast; rfl)
  rw [hfe, map_mul, map_mul, map_prod, AlgHom.commutes]
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_mul R (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_mul R (R.isMonomial_algebraMap hγ0)
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_of_norm_eq_one R (hRq e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.nnnorm_restrictToBase_of_norm_eq_one Y hY he heK (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eq_one_of_normValuation_eq_one he1))))
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_prod R _ _ fun l _ => ?_)
  rw [map_zpow₀]
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_zpow R (hxM l) _

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
