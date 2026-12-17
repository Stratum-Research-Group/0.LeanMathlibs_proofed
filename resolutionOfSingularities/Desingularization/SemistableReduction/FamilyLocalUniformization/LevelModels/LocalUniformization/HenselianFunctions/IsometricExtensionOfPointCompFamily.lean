import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GeneratorMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem exists_isometric_algEquiv_extending_pointCompFamily (hBig : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (hLH : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization k Ω) (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y)
    (hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1)
    (hKfin : Algebra.trdeg k K < Cardinal.aleph0) (hIso : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyPreservesGaussNorm Y) (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π) (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f) (hQa_a : ∀ i, Qa ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q)
    (hG2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Qa.fieldRange.val (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru])) :
    ∃ (σ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω) (g₁ : Ω ≃ₐ[k] Ω), (∀ z : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, σ₁ ⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z z.2⟩ = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily X t S hS π z) ∧
      (∀ z, ‖g₁ z‖ = ‖z‖) ∧ (∀ x, g₁ (Qa x) = σ₁ x) ∧ (∀ i, g₁ (Y.c i) = Y.c i) ∧ g₁ Y.u = Y.u := by
  obtain ⟨σ₁, hσR, hσn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_algHom_extending_pointCompFamily Y hIso t S hS π hπ Qa hQa
  let g0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Qa.fieldRange :=
    { toFun := fun x => ⟨Qa x, x, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp
      commutes' := fun c => by ext; simp }
  have hg0 : Function.Bijective g0 := by
    refine ⟨fun x y h => (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →+* Ω).injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  let e : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ≃ₐ[k] Qa.fieldRange := AlgEquiv.ofBijective g0 hg0
  have he : ∀ x, ((e x : Qa.fieldRange) : Ω) = Qa x := fun _ => rfl
  let φ₁ : Qa.fieldRange →ₐ[k] Ω := σ₁.comp e.symm.toAlgHom
  have hφv : ∀ x, φ₁ (e x) = σ₁ x := fun x => by
    show σ₁ (e.symm (e x)) = σ₁ x; rw [e.symm_apply_apply]
  have hφ : ∀ y, ‖φ₁ y‖ = ‖(y : Ω)‖ := fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hφv, hσn, he]
  obtain ⟨C', hC'R, -⟩ := hP1 K X.C₂ N a hga
  have hRS : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hz
  have hS' : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨Qa', hQK', hQa_a', hQa'⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_extend_restrictToBase_adjoinParams Y hg1 hga
  let E := Qa.fieldRange.toSubfield.topologicalClosure
  have hEc : IsClosed (E : Set Ω) := Subfield.isClosed_topologicalClosure _
  have hπE : ∀ z, π z ∈ E := by
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isCentredPoint_apply_mem_of_isClosed hLH C' S hle hS' π ⟨hπ.1.1, fun i => Fin.elim0 i⟩ E hEc fun f => ?_
    have hf : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := by rw [← hC'R]; exact f.2
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.apply_eq_extension_of_isPointOfHenselization Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ f hf
    have e1 : Subalgebra.inclusion hle f = ⟨f, hRS f hf⟩ := rfl
    rw [e1, h1]
    exact Subfield.le_topologicalClosure _ ⟨_, rfl⟩
  have hσE : ∀ x, σ₁ x ∈ E := by
    intro x
    obtain ⟨y, hy, z, hz, -, hx⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_eq_div_of_mem_adjoinParams X x x.2
    have ex : x = (⟨y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X y hy⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) / ⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z hz⟩ := Subtype.ext (by rw [hx]; rfl)
    rw [ex, map_div₀, hσR ⟨y, hy⟩, hσR ⟨z, hz⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily_apply]
    exact E.div_mem (hπE _) (hπE _)
  have hG2' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) φ₁ (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru]) := by
    have hd := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_dense (E := φ₁.fieldRange) hG2 fun z hz ε hε => by
      obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [hφv]
      obtain ⟨c, hc, hdc⟩ := Metric.mem_closure_iff.1 (hσE x) ε hε
      exact ⟨c, hc, by rwa [dist_eq_norm] at hdc⟩
    exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_forall_mem (fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩) hd
  let b₂ : Fin (X.e + 1) → Ω := Fin.append Y.c ![Y.u]
  have hb₂ : ∀ i, b₂ i ∈ Qa.fieldRange ⊔ adjoin k (range b₂) := fun i =>
    (le_sup_right : adjoin k (range b₂) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  have hr : ∀ i, (0 : ℝ≥0) < Fin.append (1 : Fin X.e → ℝ≥0) ![Y.ru] i := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · simp [Y.ru_pos]
  obtain ⟨ψ, hψL, hψb, hψn⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.exists_isometric_extension_of_isGaussTuple le_sup_left hb₂ le_rfl hr hG2 hφ hG2'
  have hfin : Algebra.trdeg k (Qa.fieldRange ⊔ adjoin k (range b₂) : IntermediateField k Ω) < Cardinal.aleph0 := by
    refine Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.trdeg_sup_adjoin_range_finite _ ?_ b₂
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.JacobianBound.trdeg_fieldRange]; exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.trdeg_sup_adjoin_range_finite K hKfin a
  obtain ⟨g₁, hg₁n, hg₁ψ⟩ := hBig.ext _ hfin ψ hψn
  refine ⟨σ₁, g₁, hσR, hg₁n, fun x => ?_, fun i => ?_, ?_⟩
  · have := hg₁ψ (IntermediateField.inclusion le_sup_left (e x))
    rw [hψL, hφv] at this
    exact this
  · have := hg₁ψ ⟨b₂ (Fin.castAdd 1 i), hb₂ _⟩
    rw [hψb] at this
    simpa [b₂] using this
  · have := hg₁ψ ⟨b₂ (Fin.natAdd X.e 0), hb₂ _⟩
    rw [hψb] at this
    simpa [b₂] using this

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
