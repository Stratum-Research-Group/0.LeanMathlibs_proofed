import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.HenselizationImage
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

theorem mem_of_mem_firstChart_ring (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a))
    {f : Ω} (hf : f ∈ X.C₁.R) : f ∈ S := by
  rw [← SetLike.mem_coe, hS]
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization ⟨f, (le_sup_left : X.C₂.R ≤ _) ((X.h₂ true).le.1.1 hf), 1, Subalgebra.one_mem _,
    by simp, by simp⟩

theorem exists_isCompatibleFamilyMap_of_isLargeExtension (hBig : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (hLH : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization k Ω) (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (hHenselizationIsImmediate : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationIsImmediateField k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (hKfin : Algebra.trdeg k K < Cardinal.aleph0) (hIso : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyPreservesGaussNorm Y) (hPt : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ExistsUniquePoint Y)
    (hSex : ∃ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω, (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) ∧ ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f = 1 → f⁻¹ ∈ S)
    (hCU : ∀ Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω, (∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f) →
      (∀ i, Qa ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i⟩ = a i) →
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Qa.fieldRange.val (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru]))
    (hSymm : ∀ (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω), (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) →
      (∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f = 1 → f⁻¹ ∈ S) → ∀ (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π → ∀ (g₁ : Ω ≃ₐ[k] Ω), (∀ z, ‖g₁ z‖ = ‖z‖) →
      (∀ i, g₁ (a i) = a i) → (∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g f₀ → g₁ (π f₀) = π f') →
      ∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g.symm f₀ → g₁ (π f') = π f₀)
    (hInd' : ∀ (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)),
      (∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f = 1 → f⁻¹ ∈ S) → ∀ (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π → ∀ (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω),
      (∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f) → (∀ i, Qa ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i⟩ = a i) →
      (∀ q : MvPolynomial (Fin N) K, Qa (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q) →
      ∀ (σ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω), (∀ z : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, σ₁ ⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z z.2⟩ = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily X t S hS π z) →
      ∀ (g₁ : Ω ≃ₐ[k] Ω), (∀ x, g₁ (Qa x) = σ₁ x) →
      ∀ (Qa' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) a →ₐ[k] Ω),
        (∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) a), (f : Ω) = f' → Qa' f' = Y.Q f) →
        (∀ i (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) a), (f' : Ω) = a i → Qa' f' = a i) →
        ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) a), (f : Ω) ∈ K → (FF t).g f = h → g₁ (Y.Q f) = Qa' h) :
    ∀ t, ∃ Φ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsCompatibleFamilyMap Y t Φ₁ := by
  intro t
  obtain ⟨S, hS, hSinv⟩ := hSex
  obtain ⟨⟨π, hπ⟩, huniq⟩ := hPt S hS
  obtain ⟨Qa, hQK, hQa_a, hQa⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_extend_restrictToBase_adjoinParams Y hg1 hga
  obtain ⟨σ₁, g₁, hσR, hg₁n, hg₁Q, hg₁c, hg₁u⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_isometric_algEquiv_extending_pointCompFamily hBig hLH hP1 Y hY hg1 hga hKfin hIso t S hS π hπ Qa hQK hQa_a hQa (hCU Qa hQK hQa_a)
  have hRS : ∀ w ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a, w ∈ S := fun w hw => by
    rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hw
  have hR1Ra : ∀ f ∈ X.C₁.R, f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := fun f hf =>
    ⟨f, (le_sup_left : X.C₂.R ≤ _) ((X.h₂ true).le.1.1 hf), 1, Subalgebra.one_mem _, by simp, by simp⟩
  have hπR1 : ∀ (f₀ : S) (hf : (f₀ : Ω) ∈ X.C₁.R), π f₀ = Qa ⟨f₀, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X _ ((le_sup_left : X.C₁.R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X) hf)⟩ :=
    fun f₀ hf => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.apply_eq_extension_of_isPointOfHenselization Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ f₀ (hR1Ra _ hf)
  have hg₁R : ∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g f₀ → g₁ (π f₀) = π f' := by
    intro f₀ f' hf hf'
    rw [hπR1 f₀ hf, hg₁Q, hσR ⟨f₀, (le_sup_left : X.C₁.R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X) hf⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily_apply]
    congr 1; exact Subtype.ext hf'.symm
  have hg₁a : ∀ i, g₁ (a i) = a i := by
    intro i
    have ha : a i ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X := (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X) (Algebra.subset_adjoin ⟨i, rfl⟩)
    have e1 : Qa ⟨a i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X _ ha⟩ = a i := hQa_a i
    have := hg₁Q ⟨a i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X _ ha⟩
    rw [e1, hσR ⟨a i, ha⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily_apply] at this
    rw [this]
    have hai : (FF t).g (a i) = a i := (FF t).map_param i
    exact hπ.2.2 i _ (by simp [hai])
  have hsym := hSymm t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R
  let L' := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)
  have huQ : Y.u ∈ Y.Q.fieldRange :=
    ⟨⟨Y.u, (le_sup_right : adjoin k _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩
  have haL : ∀ i, a i ∈ L' := fun i => (le_sup_right : adjoin k _ ≤ L') (subset_adjoin k _ ⟨Fin.castAdd _ i, by simp⟩)
  have huL : Y.u ∈ L' := (le_sup_left : Y.Q.fieldRange ≤ L') huQ
  have hKQ : ∀ (x : Ω) (hx : x ∈ K), Y.Q ⟨x, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hx⟩ =
      Qa (IntermediateField.inclusion le_sup_left ⟨x, hx⟩) := fun x hx => by rw [hQK]; rfl
  have hF0L : Qa.fieldRange ≤ L' := by
    rintro _ ⟨x, rfl⟩
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.map_mem_of_mem_base_of_mem_generators (L₀ := K) (s := range a) Qa L' (fun x hx => ?_) (fun x hx => ?_) x
    · rw [show (⟨x, _⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) = IntermediateField.inclusion le_sup_left ⟨x, hx⟩ from rfl, hQK]
      exact (le_sup_left : Y.Q.fieldRange ≤ L') ⟨_, rfl⟩
    · obtain ⟨i, rfl⟩ := hx
      rw [show (⟨a i, _⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) = ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i⟩ from rfl, hQa_a]; exact haL i
  obtain ⟨Eh, hEh⟩ := (hHenselizationIsImmediate L').1
  have hL'h : ∀ y ∈ L', y ∈ Eh := fun y hy => by rw [← SetLike.mem_coe, hEh]; exact (hHenselizationIsImmediate L').2.1 hy
  have hπE : ∀ z : S, π z ∈ Eh := fun z => by
    rw [← SetLike.mem_coe, hEh]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.henselization_mono hF0L (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_henselization_fieldRange_of_isPointOfHenselization hLH hP1 Y hY hg1 hga S hS hSinv π hπ Qa hQK hQa_a hQa z)
  have hσh : ∀ x, σ₁ x ∈ Eh := by
    intro x
    obtain ⟨y, hy, z, hz, -, hx⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_eq_div_of_mem_adjoinParams X x x.2
    have ex : x = (⟨y, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X y hy⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) / ⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z hz⟩ := Subtype.ext (by rw [hx]; rfl)
    rw [ex, map_div₀, hσR ⟨y, hy⟩, hσR ⟨z, hz⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily_apply]
    exact Eh.div_mem (hπE _) (hπE _)
  have hu0 : ∀ (x : Ω) (hx : x ∈ range ![Y.u]), x = Y.u := by
    rintro x ⟨i, rfl⟩; rw [Subsingleton.elim i 0]; rfl
  have hmemQ : ∀ y ∈ Y.Q.fieldRange, g₁ y ∈ Eh := by
    rintro _ ⟨x, rfl⟩
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.map_mem_of_mem_base_of_mem_generators (L₀ := K) (s := range ![Y.u]) ((g₁ : Ω →ₐ[k] Ω).comp Y.Q) Eh
      (fun x hx => ?_) (fun x hx => ?_) x
    · show g₁ (Y.Q _) ∈ Eh
      rw [hKQ x hx, hg₁Q]; exact hσh _
    · show g₁ (Y.Q _) ∈ Eh
      have hx' := hu0 x hx
      subst hx'
      rw [Y.Q_u _ rfl, hg₁u]; exact hL'h _ huL
  have hsymQ : ∀ (x : Ω) (hx : x ∈ X.C₁.R),
      g₁.symm (Y.Q ⟨x, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hx)⟩) ∈ Eh := by
    intro x hx
    let f₀ : S := ⟨x, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_firstChart_ring X S hS hx⟩
    let f' : S := ⟨(FF t).g.symm x, by rw [← SetLike.mem_coe, hS]; exact (X.g_mem t x hx).2⟩
    have hQf : Y.Q ⟨x, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hx)⟩ = π f₀ :=
      (hπ.2.1 _ f₀ ((X.h₂ true).le.1.1 hx) rfl).symm
    rw [hQf, ← hsym f₀ f' hx rfl, AlgEquiv.symm_apply_apply]
    exact hπE f'
  have hmemQ' : ∀ y ∈ Y.Q.fieldRange, g₁.symm y ∈ Eh := by
    rintro _ ⟨x, rfl⟩
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.map_mem_of_mem_base_of_mem_generators (L₀ := K) (s := range ![Y.u]) ((g₁.symm : Ω →ₐ[k] Ω).comp Y.Q) Eh
      (fun x hx => ?_) (fun x hx => ?_) x
    · show g₁.symm (Y.Q _) ∈ Eh
      obtain ⟨B, hB, hR⟩ := X.C₁.aff
      obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
      have hBR : ∀ y ∈ B, y ∈ X.C₁.R := fun y hy => by
        rw [← SetLike.mem_coe, hR]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩
      have e : (⟨g / h, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hx⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) =
          ⟨g, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ (hBR g hg))⟩ /
          ⟨h, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ (hBR h hh))⟩ := Subtype.ext (by simp)
      rw [e, map_div₀, map_div₀]
      exact Eh.div_mem (hsymQ g (hBR g hg)) (hsymQ h (hBR h hh))
    · show g₁.symm (Y.Q _) ∈ Eh
      have hx' := hu0 x hx
      subst hx'
      rw [Y.Q_u _ rfl, ← hg₁u, AlgEquiv.symm_apply_apply]; exact hL'h _ huL
  have hfix : ∀ i, g₁ (Fin.append a Y.c i) = Fin.append a Y.c i := fun i =>
    Fin.addCases (fun j => by simp [hg₁a]) (fun j => by simp [hg₁c]) i
  have hfixs : ∀ i, g₁.symm (Fin.append a Y.c i) = Fin.append a Y.c i := fun i => by
    conv_lhs => rw [← hfix i]
    exact AlgEquiv.symm_apply_apply _ _
  have hmemL : ∀ i, Fin.append a Y.c i ∈ L' := fun i =>
    (le_sup_right : adjoin k _ ≤ L') (subset_adjoin k _ ⟨i, rfl⟩)
  have h1 : ∀ y ∈ L', g₁ y ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L' :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.adjoinParams_map_mem_henselization hHenselizationIsImmediate g₁ Y.Q.fieldRange L' (Fin.append a Y.c)
      (fun f hf => by rw [← hEh]; exact hmemQ f hf) (fun i => by rw [hfix]; exact (hHenselizationIsImmediate L').2.1 (hmemL i))
  have h2 : ∀ y ∈ L', g₁.symm y ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L' :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.adjoinParams_map_mem_henselization hHenselizationIsImmediate g₁.symm Y.Q.fieldRange L' (Fin.append a Y.c)
      (fun f hf => by rw [← hEh]; exact hmemQ' f hf) (fun i => by rw [hfixs]; exact (hHenselizationIsImmediate L').2.1 (hmemL i))
  let Φ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c) :=
    { g := g₁, iso := hg₁n, map_param := hfix, hens_eq := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.image_henselization_eq_of_isometry hHenselizationIsImmediate L' g₁ hg₁n h1 h2 }
  refine ⟨Φ₁, hg₁u, ?_, hInd' t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁Q⟩
  intro S' hS' π' hpt' hQ' ha' f hf f'
  have hSS : S' = S := SetLike.coe_injective (hS'.trans hS.symm)
  subst hSS
  have hππ : π' = π := huniq π' π ⟨hpt', hQ', ha'⟩ hπ
  subst hππ
  let f₀ : S' := ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_firstChart_ring X S' hS hf⟩
  have hQf : Y.Q f = π' f₀ := (hπ.2.1 f f₀ ((X.h₂ true).le.1.1 hf) rfl).symm
  refine ⟨fun hf' => ?_, fun hf' => ?_⟩
  · show g₁ (Y.Q f) = π' f'
    rw [hQf]; exact hg₁R f₀ f' hf hf'
  · show g₁.symm (Y.Q f) = π' f'
    rw [hQf, ← hsym f₀ f' hf hf', AlgEquiv.symm_apply_apply]

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
