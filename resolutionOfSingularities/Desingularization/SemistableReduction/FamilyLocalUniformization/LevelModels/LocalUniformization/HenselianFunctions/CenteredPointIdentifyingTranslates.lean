import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.RestrictIsometry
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

theorem exists_isCentredPoint_identifying_translates (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (hLH : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization k Ω) (hLF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartHenselizationIsLocalIdempotent k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1)
    (hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    {t : Fin n} {Φ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)} (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsCompatibleFamilyMap Y t Φ₁)
    (c : Fin N → K) (a'₀ a''₀ : Fin N → Ω) (P₁ P₂ P₃ : K →ₐ[k] Ω) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K)
    (j' j'' jm : Ω ≃ₐ[k] Ω)
    (hcR : ∀ i, (c i : Ω) ∈ X.C₁.R) (hgs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val (Fin.append a'₀ a''₀) 1) (hCC2 : C.IsRefinedBy X.C₂)
    (hiso : ∀ z, ‖j' z‖ = ‖z‖ ∧ ‖j'' z‖ = ‖z‖ ∧ ‖jm z‖ = ‖z‖) (hfix : ∀ f ∈ K, j' f = f ∧ jm f = f)
    (hj'' : ∀ f : K, j'' f = P₁ f)
    (hja : ∀ i, j' (a i) = a'₀ i ∧ j'' (a i) = a''₀ i ∧ jm (a i) = a'₀ i + a''₀ i + c i * a'₀ i * a''₀ i)
    (hQ0 : ∀ f : K, P₁ f = j' ((FF t).g f) ∧ P₂ f = j'' ((FF t).g f) ∧ P₃ f = jm ((FF t).g f))
    (hgC1 : ∀ f ∈ X.C₁.R, (FF t).g f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a))
    (hgC : ∀ f ∈ C.R, (FF t).g f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a))
    (a' a'' : Fin (N + X.e) → Ω) (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a' a'') 1)
    (Q₁ Q₂ Q₃ : Y.Q.fieldRange →ₐ[k] Ω) (h1 : Φ₁.IsTranslate true a' Y.Q.fieldRange.val Q₁) (h2 : Φ₁.IsTranslate true a'' Q₁ Q₂)
    (h3 : Φ₁.IsTranslate true (fun i => a' i + a'' i +
      ((Fin.append (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y (c i)) 0 : Fin (N + X.e) → Y.Q.fieldRange) i : Ω) * a' i * a'' i)
      Y.Q.fieldRange.val Q₃) :
    ∃ (S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (Pt : S' →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω), (S' : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ (Fin.append a'₀ a''₀)) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S' ![] Pt ∧ (∀ (f : K) (f' : S'), (f : Ω) ∈ X.C₂.R → (f' : Ω) = f → Pt f' = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f) ∧
      ∀ x : K, (x : Ω) ∈ X.C₁.R → ∃ y₂ y₃ : S', (y₂ : Ω) = P₂ x ∧ (y₃ : Ω) = P₃ x ∧
        Q₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x) = Pt y₂ ∧ Q₃ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x) = Pt y₃ := by
  classical
  obtain ⟨H'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.nonempty_henselizationSubalgebra_sup_adjoin hP1 hLF X.C₂ hgs
  obtain ⟨H⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.nonempty_henselizationSubalgebra_sup_adjoin hP1 hLF X.C₂ hga
  obtain ⟨HC⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.nonempty_henselizationSubalgebra_sup_adjoin hP1 hLF C hga
  have hgb' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isGaussTuple_restrictToBase_append_castAdd Y a' a'' hG
  obtain ⟨Pt, hPt, hPtK, hPtb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.exists_isCentredPoint_localHenselization_extending hP1 hLH Y hY hgs hgb' H'.S (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_henselizationSubalgebra_eq_localHenselization H')
  obtain ⟨π, hπ⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.existsUniquePoint_of_isGaussTuple hP1 hLH Y hY hg1 hga H.S (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_henselizationSubalgebra_eq_localHenselization H)).1
  obtain ⟨j₁, hj₁i, hj₁K, hj₁a, hQ₁⟩ := h1
  obtain ⟨j₂, hj₂i, hj₂K, hj₂a, hQ₂⟩ := h2
  obtain ⟨j₃, hj₃i, hj₃K, hj₃a, hQ₃⟩ := h3
  have hQ₁' : ∀ f, Q₁ f = j₁ (Φ₁.g f) := fun f => by rw [hQ₁ f]; simp
  have hQ₂' : ∀ f, Q₂ f = j₂ (Φ₁.g f) := fun f => by rw [hQ₂ f]; simp
  have hQ₃' : ∀ f, Q₃ f = j₃ (Φ₁.g f) := fun f => by rw [hQ₃ f]; simp
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have hCC : C.R ≤ X.C₂.R := hCC2.1.1
  have hR' : ∀ f ∈ X.C₂.R, f ∈ H'.S := fun f hf => H'.le ((le_sup_left : X.C₂.R ≤ _) hf)
  have hb' : ∀ i, Fin.append a'₀ a''₀ i ∈ H'.S := fun i =>
    H'.le ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range (Fin.append a'₀ a''₀)) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  have ha'₀ : ∀ i, a'₀ i ∈ H'.S := fun i => by have h := hb' (Fin.castAdd N i); rw [Fin.append_left] at h; exact h
  have ha''₀ : ∀ i, a''₀ i ∈ H'.S := fun i => by have h := hb' (Fin.natAdd N i); rw [Fin.append_right] at h; exact h
  have hSmem : ∀ y, y ∈ H.S ↔ y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) := fun y => by rw [← SetLike.mem_coe, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_henselizationSubalgebra_eq_localHenselization H]
  have hCmem : ∀ y, y ∈ HC.S ↔ y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a) := fun y => by rw [← SetLike.mem_coe, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_henselizationSubalgebra_eq_localHenselization HC]
  have hjmS : ∀ y ∈ H.S, jm y ∈ H'.S := fun y hy =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isometry_mem_henselizationSubalgebra_of_productChartRing H' jm (fun z => (hiso z).2.2)
      (fun f hf => by rw [(hfix f (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ hf)).2]; exact hR' f hf)
      (fun i => by
        rw [(hja i).2.2]
        exact add_mem (add_mem (ha'₀ i) (ha''₀ i)) (mul_mem (mul_mem (hR' _ (hC12 (hcR i))) (ha'₀ i)) (ha''₀ i)))
      y ((hSmem y).1 hy)
  have hj'S : ∀ y ∈ H.S, j' y ∈ H'.S := fun y hy =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isometry_mem_henselizationSubalgebra_of_productChartRing H' j' (fun z => (hiso z).1)
      (fun f hf => by rw [(hfix f (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ hf)).1]; exact hR' f hf)
      (fun i => by rw [(hja i).1]; exact ha'₀ i) y ((hSmem y).1 hy)
  have hCS : ∀ y ∈ HC.S, y ∈ H.S := fun y hy =>
    (hSmem y).2 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.localHenselization_mono (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.centerSubalgebra_mono (sup_le_sup_right hCC _)) ((hCmem y).1 hy))
  have hj''S : ∀ y ∈ HC.S, j'' y ∈ H'.S := fun y hy =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isometry_mem_henselizationSubalgebra_of_productChartRing H' j'' (fun z => (hiso z).2.1)
      (fun f hf => by
        have fK := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring C hf
        rw [show j'' f = j' ((FF t).g f) from (hj'' ⟨f, fK⟩).trans (hQ0 ⟨f, fK⟩).1]
        exact hj'S _ ((hSmem _).2 (hgC f hf)))
      (fun i => by rw [(hja i).2.1]; exact ha''₀ i) y ((hCmem y).1 hy)
  let jmS := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.restrictIsometry H.S H'.S jm hjmS
  let j'S := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.restrictIsometry H.S H'.S j' hj'S
  let j''S := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.restrictIsometry HC.S H'.S j'' hj''S
  let incl : HC.S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] H.S := Subalgebra.inclusion (fun y hy => hCS y hy)
  have hπpt := hπ.1
  have e3 : ((j₃ : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp π = Pt.comp jmS := by
    apply Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_ext_localHenselization hP1 hLH X.C₂ hga H.S (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_henselizationSubalgebra_eq_localHenselization H) _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_isometry_comp hπpt j₃ hj₃i)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_comp_of_norm_preserving hPt jmS (fun f => (hiso f).2.2))
    · intro y hy
      have yK := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ hy
      show j₃ (π y) = Pt (jmS y)
      have e1' : π y = Y.Q (IntermediateField.inclusion le_sup_left ⟨(y : Ω), yK⟩) := hπ.2.1 _ y hy rfl
      have e2' : jmS y = ⟨y, hR' y hy⟩ := Subtype.ext ((hfix y yK).2)
      rw [e1', e2', hPtK ⟨y, yK⟩ _ hy rfl]
      exact hj₃K (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y ⟨y, yK⟩)
    · intro i y hy
      show j₃ (π y) = Pt (jmS y)
      rw [hπ.2.2 i y hy]
      have h3a := hj₃a (Fin.castAdd X.e i)
      rw [Fin.append_left] at h3a
      rw [h3a]
      have e2' : jmS y = ⟨a'₀ i, ha'₀ i⟩ + ⟨a''₀ i, ha''₀ i⟩ +
          ⟨(c i : Ω), hR' _ (hC12 (hcR i))⟩ * ⟨a'₀ i, ha'₀ i⟩ * ⟨a''₀ i, ha''₀ i⟩ :=
        Subtype.ext (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_restrictIsometry_apply, hy, (hja i).2.2]; rfl)
      rw [e2', map_add, map_add, map_mul, map_mul, hPtK (c i) ⟨(c i : Ω), hR' _ (hC12 (hcR i))⟩ (hC12 (hcR i)) rfl,
        hPtb (Fin.castAdd N i) ⟨a'₀ i, ha'₀ i⟩ (by rw [Fin.append_left]),
        hPtb (Fin.natAdd N i) ⟨a''₀ i, ha''₀ i⟩ (by rw [Fin.append_right])]
      simp only [Fin.append_left, Fin.append_right, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue]
  have e1 : ((j₁ : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp π = Pt.comp j'S := by
    apply Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_ext_localHenselization hP1 hLH X.C₂ hga H.S (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_henselizationSubalgebra_eq_localHenselization H) _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_isometry_comp hπpt j₁ hj₁i)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_comp_of_norm_preserving hPt j'S (fun f => (hiso f).1))
    · intro y hy
      have yK := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ hy
      show j₁ (π y) = Pt (j'S y)
      have e1' : π y = Y.Q (IntermediateField.inclusion le_sup_left ⟨(y : Ω), yK⟩) := hπ.2.1 _ y hy rfl
      have e2' : j'S y = ⟨y, hR' y hy⟩ := Subtype.ext ((hfix y yK).1)
      rw [e1', e2', hPtK ⟨y, yK⟩ _ hy rfl]
      exact hj₁K (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y ⟨y, yK⟩)
    · intro i y hy
      show j₁ (π y) = Pt (j'S y)
      rw [hπ.2.2 i y hy]
      have h1a := hj₁a (Fin.castAdd X.e i)
      rw [Fin.append_left] at h1a
      rw [h1a]
      have e2' : j'S y = ⟨a'₀ i, ha'₀ i⟩ := Subtype.ext (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_restrictIsometry_apply, hy, (hja i).1])
      rw [e2', hPtb (Fin.castAdd N i) ⟨a'₀ i, ha'₀ i⟩ (by rw [Fin.append_left]), Fin.append_left]
  have e2 : (((j₂ : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp π).comp incl = Pt.comp j''S := by
    apply Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_ext_localHenselization hP1 hLH C hga HC.S (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_henselizationSubalgebra_eq_localHenselization HC) _ _
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_comp_of_norm_preserving (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_isometry_comp hπpt j₂ hj₂i) incl (fun f => rfl)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isCentredPoint_comp_of_norm_preserving hPt j''S (fun f => (hiso f).2.1))
    · intro y hy
      have yK := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring C hy
      show j₂ (π (incl y)) = Pt (j''S y)
      have e1' : π (incl y) = Y.Q (IntermediateField.inclusion le_sup_left ⟨(y : Ω), yK⟩) :=
        hπ.2.1 _ (incl y) (hCC hy) rfl
      have hgyS : (FF t).g y ∈ H.S := (hSmem _).2 (hgC y hy)
      have cf := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.aut_restrictToBase_eq_of_isCompatibleFamilyMap Y hC H.S (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_henselizationSubalgebra_eq_localHenselization H) π hπ ⟨y, yK⟩ ⟨_, hgyS⟩ rfl
      have k2 := hj₂K (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y ⟨y, yK⟩)
      have ee := congrArg (fun φ => φ ⟨(FF t).g y, hgyS⟩) e1
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at ee
      rw [e1']
      refine (k2.trans ((hQ₁' _).trans ?_))
      change j₁ (Φ₁.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨y, yK⟩)) = _
      rw [cf]
      refine ee.trans ?_
      congr 1; apply Subtype.ext
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_restrictIsometry_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_restrictIsometry_apply]; exact ((hj'' ⟨y, yK⟩).trans (hQ0 ⟨y, yK⟩).1).symm
    · intro i y hy
      show j₂ (π (incl y)) = Pt (j''S y)
      rw [hπ.2.2 i (incl y) hy]
      have h2a := hj₂a (Fin.castAdd X.e i)
      rw [Fin.append_left] at h2a
      rw [h2a]
      have e2' : j''S y = ⟨a''₀ i, ha''₀ i⟩ := Subtype.ext (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_restrictIsometry_apply, hy, (hja i).2.1])
      rw [e2', hPtb (Fin.natAdd N i) ⟨a''₀ i, ha''₀ i⟩ (by rw [Fin.append_right]), Fin.append_right]
  refine ⟨H'.S, Pt, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_henselizationSubalgebra_eq_localHenselization H', hPt, hPtK, fun x hx => ?_⟩
  have hgx : (FF t).g x ∈ H.S := (hSmem _).2 (X.g_mem t x hx).1
  have hgxC : (FF t).g x ∈ HC.S := (hCmem _).2 (hgC1 x hx)
  have cf := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.aut_restrictToBase_eq_of_isCompatibleFamilyMap Y hC H.S (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_henselizationSubalgebra_eq_localHenselization H) π hπ x ⟨_, hgx⟩ rfl
  refine ⟨j''S ⟨_, hgxC⟩, jmS ⟨_, hgx⟩, by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_restrictIsometry_apply, (hQ0 x).2.1], by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.coe_restrictIsometry_apply, (hQ0 x).2.2], ?_, ?_⟩
  · rw [hQ₂']
    change j₂ (Φ₁.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y x)) = _
    rw [cf]
    exact congrArg (fun φ => φ ⟨(FF t).g x, hgxC⟩) e2
  · rw [hQ₃']
    change j₃ (Φ₁.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y x)) = _
    rw [cf]
    exact congrArg (fun φ => φ ⟨(FF t).g x, hgx⟩) e3

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
