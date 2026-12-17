import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaPushHenselization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AdmissibleTorusExistence
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem restrictedPoint_mem_fieldRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (f : K) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y f ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem gaussVariable_mem_fieldRange (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Y.u ∈ Y.Q.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨Y.u, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K ![Y.u] 0⟩, Y.Q_u _ rfl⟩

noncomputable def readOnBase (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (χ : Y.Q.fieldRange →ₐ[k] Ω) : K →ₐ[k] Ω :=
  χ.comp ((IntermediateField.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage_le_fieldRange Y)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.toFieldRange (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y)))

theorem readOnBase_apply (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (χ : Y.Q.fieldRange →ₐ[k] Ω) (f : K) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y χ f = χ ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.restrictedPoint_mem_fieldRange Y f⟩ := rfl

theorem isGaussTuple_append_natAdd {L : IntermediateField k Ω} (a' a'' : Fin (N + X.e) → Ω)
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val (Fin.append a' a'') 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val (Fin.append (fun i => a' (Fin.natAdd N i)) (fun i => a'' (Fin.natAdd N i))) 1 := by
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val a' 1 := by
    have := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective hG (Fin.castAdd_injective (N + X.e) (N + X.e))
    convert this using 1 <;> funext i <;> simp
  have hG' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val (Fin.append a' a'') (Fin.append 1 1) := by rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.append_one_one]; exact hG
  have h2 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_sup_adjoin_of_append hG'
  have hc' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val (fun i => a' (Fin.natAdd N i)) 1 := by
    have := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective h1 (Fin.natAdd_injective X.e N)
    convert this using 1 <;> funext i <;> rfl
  have hc'' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (L ⊔ adjoin k (range a')).val (fun i => a'' (Fin.natAdd N i)) 1 := by
    have := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective h2 (Fin.natAdd_injective X.e N)
    convert this using 1 <;> funext i <;> rfl
  have hle : L ⊔ adjoin k (range fun i => a' (Fin.natAdd N i)) ≤ L ⊔ adjoin k (range a') :=
    sup_le_sup_left (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) _
  have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isGaussTuple_append hc' (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le hle hc'')
  rwa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.append_one_one] at this

theorem hasGroupLaw_of_thetaAdditivity (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (hN2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaAdditivity Y)
    (ϑ : K →ₐ[k] Ω) (hϑR : ∀ b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁, ϑ b = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.thetaPushOnChart X true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) Y.u Y.c b) (hϑn : ∀ f, ‖ϑ f‖ = ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y f‖)
    (Θp : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) (hg : ∀ f : K, Θp.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y f) = ϑ f) (hgu : Θp.g Y.u = Y.u) :
    Θp.HasGroupLaw := by
  classical
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.norm_shiftVar Y i).le
  refine ⟨0, fun i => by simp, fun a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
  obtain ⟨j₁, hj₁i, hj₁f, hj₁a, hQ₁⟩ := h1
  obtain ⟨j₂, hj₂i, hj₂f, hj₂a, hQ₂⟩ := h2
  obtain ⟨j₃, hj₃i, hj₃f, hj₃a, hQ₃⟩ := h3
  have hQ₁' : ∀ f, Q₁ f = j₁ (Θp.g f) := fun f => hQ₁ f
  have hQ₂' : ∀ f, Q₂ f = j₂ (Θp.g f) := fun f => hQ₂ f
  have hQ₃' : ∀ f, Q₃ f = j₃ (Θp.g f) := fun f => hQ₃ f
  set c' : Fin X.e → Ω := fun i => a' (Fin.natAdd N i) with hc'
  set c'' : Fin X.e → Ω := fun i => a'' (Fin.natAdd N i) with hc''
  have hj₁c : ∀ i, j₁ (Y.c i) = c' i := fun i => by
    have := hj₁a (Fin.natAdd N i); rwa [Fin.append_right] at this
  have hj₂c : ∀ i, j₂ (Y.c i) = c'' i := fun i => by
    have := hj₂a (Fin.natAdd N i); rwa [Fin.append_right] at this
  have hj₃c : ∀ i, j₃ (Y.c i) = (c' + c'') i := fun i => by
    have := hj₃a (Fin.natAdd N i); rw [Fin.append_right] at this; rw [this]; simp [hc', hc'']
  have hj₁u : j₁ Y.u = Y.u := hj₁f ⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.gaussVariable_mem_fieldRange Y⟩
  have hj₃u : j₃ Y.u = Y.u := hj₃f ⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.gaussVariable_mem_fieldRange Y⟩
  have hj₂u : j₂ Y.u = Y.u := by
    rw [hj₂f ⟨Y.u, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.gaussVariable_mem_fieldRange Y⟩, hQ₁']; show j₁ (Θp.g Y.u) = Y.u; rw [hgu, hj₁u]
  set ϑ' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₁ with hϑ'
  have hϑ'a : ∀ f, ϑ' f = j₁ (ϑ f) := fun f => by
    rw [hϑ', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase_apply, hQ₁']; show j₁ (Θp.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y f)) = _; rw [hg]
  have hϑ'R : ∀ b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁, ϑ' b = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.thetaPushOnChart X true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) Y.u c' b := fun b => by
    rw [hϑ'a, hϑR]
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.map_thetaPushOnChart_of_isometry Y hF true j₁ hj₁i (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) (fun _ => rfl) Y.c c' hcn
      (fun r => hj₁f ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y r, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.restrictedPoint_mem_fieldRange Y r⟩) hj₁c hj₁u b
  have hQ₂b : ∀ b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₂ b = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.thetaPushOnChart X true ϑ' Y.u c'' b := fun b => by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase_apply, hQ₂']; show j₂ (Θp.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y b)) = _; rw [hg, hϑR]
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.map_thetaPushOnChart_of_isometry Y hF true j₂ hj₂i (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) ϑ' (fun _ => rfl) Y.c c'' hcn
      (fun r => (hj₂f ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y r, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.restrictedPoint_mem_fieldRange Y r⟩).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase_apply Y Q₁ r).symm) hj₂c hj₂u b
  have hQ₃b : ∀ b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₃ b = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.thetaPushOnChart X true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) Y.u (c' + c'') b := fun b => by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase_apply, hQ₃']; show j₃ (Θp.g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y b)) = _; rw [hg, hϑR]
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.map_thetaPushOnChart_of_isometry Y hF true j₃ hj₃i (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) (fun _ => rfl) Y.c (c' + c'') hcn
      (fun r => hj₃f ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y r, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.restrictedPoint_mem_fieldRange Y r⟩) hj₃c hj₃u b
  obtain ⟨θ, hθ, hN⟩ := hN2 c' c'' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.isGaussTuple_append_natAdd a' a'' hG) ϑ' hϑ'R
  have hnearR : ∀ b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁, ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₂) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁) b - Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₃ b‖ ≤ θ * ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₃ b‖ := fun b => by
    show ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₂ b - Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₃ b‖ ≤ _
    rw [hQ₂b, hQ₃b]; exact hN b
  obtain ⟨ϑ₂, hϑ₂R, hϑ₂n⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.exists_extension_near_of_chartSubring X.C₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₂) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₃)
    (fun b c0 hb => by show Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₂ (b : K) = _; rw [hb, AlgHom.commutes]) hθ hnearR
  have hϑ₂ : ϑ₂ = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase Y Q₂ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.algHom_ext_of_eq_on_chartSubring X.C₁ _ _ hϑ₂R
  rw [hϑ₂] at hϑ₂n
  have hθ' : max θ 0 < 1 := max_lt hθ one_pos
  have hiso : ∀ (j : Ω ≃ₐ[k] Ω), (∀ z, ‖j z‖ = ‖z‖) → ∀ (χ : Y.Q.fieldRange →ₐ[k] Ω), (∀ f, χ f = j (Θp.g f)) →
      ∀ x : Y.Q.fieldRange, ‖χ x‖ = ‖(x : Ω)‖ := fun j hj χ hχ x => by rw [hχ, hj, Θp.iso]
  have hM2 : ∀ i, (![Y.u] : Fin 1 → Ω) i ∈ Y.Q.fieldRange := fun i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.gaussVariable_mem_fieldRange Y
  have hM3 : Y.Q.fieldRange ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y ⊔ adjoin k (range ![Y.u]) := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.adjoinParams_gaussVariable_eq_fieldRange Y).symm.le
  have hGu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage Y).val ![Y.u] ![Y.ru] := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le le_sup_left (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.isGaussTuple_gaussVariable Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianIsRestrictedPowerSeries Y)
  have hfin := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.norm_algHom_sub_le_of_isGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage_le_fieldRange Y) hM2 hM3 hGu (χ₁ := Q₃) (χ₂ := Q₂) (hiso j₃ hj₃i Q₃ hQ₃') hθ'
    (fun x => by
      have e : (IntermediateField.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.baseFieldImage_le_fieldRange Y) x : Y.Q.fieldRange) = ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.inverseOnRange (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) x), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.restrictedPoint_mem_fieldRange Y _⟩ :=
        Subtype.ext (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.apply_inverseOnRange (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictedPoint Y) x).symm
      rw [e, ← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase_apply, ← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.readOnBase_apply]
      exact hϑ₂n _)
    (fun i => by
      have : i = 0 := Subsingleton.elim _ _
      subst this
      rw [hQ₃', hQ₂']
      show j₃ (Θp.g Y.u) = j₂ (Θp.g Y.u)
      rw [hgu, hj₃u, hj₂u])
  refine ⟨max θ 0, hθ', fun x => ?_⟩
  rw [norm_sub_rev, hiso j₂ hj₂i Q₂ hQ₂' x, ← hiso j₃ hj₃i Q₃ hQ₃' x]
  exact hfin x

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
