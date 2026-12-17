import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealPrincipalityConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BlowupPointOnResidueChart
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.NoetherianSpans
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk]

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K]

theorem mem_span_of_mem_span_of_le {A R : Subalgebra vk.integer K} (h : A ≤ R) (T : Set K) {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ (⟨(r : K), h r.2⟩ : R) hx

theorem span_eq_of_span_eq_of_le {A R : Subalgebra vk.integer K} (h : A ≤ R) {S T : Set K} (hTS : T ⊆ S)
    (hsp : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A S) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
  apply le_antisymm (α := Set K)
  · show (Submodule.span R S : Set K) ⊆ Submodule.span R T
    apply Submodule.span_le.2
    intro x hx
    have hxA : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by rw [hsp]; exact Submodule.subset_span hx
    exact mem_span_of_mem_span_of_le h T hxA
  · exact Submodule.span_mono hTS
end

theorem preimageIdealIsCoherent_of_residueChartSpec [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hRC : ResidueChartSpec g) (hPG : Dilatation.PreimageIdealGeneratedBySections g) : PreimageIdealIsCoherent g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ F' c' J' hS hρ hRV hJ
  have hD : IsDiscreteBase L.valuation := isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase hD
  have hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation := idealSheafProperties_of_isDiscreteBase hD
  rw [hRV.X_eq] at hJ
  apply hI.loc
  intro R hR
  obtain ⟨O, hO, hRO, hOY⟩ := hS.op.2 R hR
  by_cases hOξ : O ≤ ξ
  · let X : Dilatation.DilatationContext g := { A := A, L := L, 𝔰 := 𝔰, G := G, Y := Y, ξ := ξ, φ := φ, K' := K', ρ := ρ, F' := F', c' := c', a := J' }
    have hG := hPG X hS hρ O hO hOY hOξ J' hJ
    obtain ⟨T, hTS, hsp⟩ := exists_finset_subset_span_eq (hD.isNoetherianRing_of_fg O hO.1) _ hG.1
    obtain ⟨-, h2⟩ := hRC A L 𝔰 G Y ξ φ K' ρ hS hρ
    obtain ⟨-, hNc, hiff⟩ := h2 O hO hOY hOξ
    have hNX : Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O)) ⊆ normalizedResidueSpace Y ρ := fun R' h => ((hiff R').1 h).1
    obtain ⟨T', -, -, -, hT'e⟩ := hJ _ hNc hNX
    have hpiS : L.uniformizerForm ∈ {x | x ∈ O ∧ ∀ h : x ∈ X.ξ, X.ρ ⟨x, h⟩ ∈ Desingularization.SemistableReduction.BirationalAlgebra.sections (X.normalizationChart O) J'} := by
      refine ⟨O.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer), fun h => ?_⟩
      have h0 : ρ ⟨L.uniformizerForm, h⟩ = 0 := (hρ.ker ⟨L.uniformizerForm, h⟩).2 hS.str.1
      show ρ ⟨L.uniformizerForm, h⟩ ∈ Desingularization.SemistableReduction.BirationalAlgebra.sections (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O)) J'
      rw [h0]
      refine ⟨Subalgebra.zero_mem _, fun R' hR' => ?_⟩
      rw [hT'e R' hR']
      exact Submodule.zero_mem _
    refine ⟨O, (T : Set L.FormField), hO, hRO, T.finite_toSet, ⟨fun x hx => hG.1 (hTS hx), fun R₁ hR₁ => ?_⟩, ?_⟩
    · rw [hG.2 R₁ hR₁]
      exact span_eq_of_span_eq_of_le ((hB.spec_iff.1 hR₁).2.1) hTS hsp
    · by_contra hall
      push Not at hall
      have hmem : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O (T : Set L.FormField) := by rw [hsp]; exact Submodule.subset_span hpiS
      have hle0 : Submodule.span O (T : Set L.FormField) ≤ ⊥ := Submodule.span_le.mpr (fun t ht => by
        rw [hall t ht]; exact Submodule.zero_mem _)
      have hp0 : L.uniformizerForm ≠ 0 := by
        unfold FunctionFieldFormOver.uniformizerForm
        rw [Ne, map_eq_zero]
        exact fun h => L.ne (congrArg Subtype.val h)
      exact hp0 ((Submodule.mem_bot O).mp (hle0 hmem))
  · refine ⟨O, {1}, hO, hRO, Set.finite_singleton 1, ⟨Set.singleton_subset_iff.2 O.one_mem, fun R₁ hR₁ => ?_⟩, 1, rfl, one_ne_zero⟩
    have hOR : O ≤ R₁ := (hB.spec_iff.1 hR₁).2.1
    have hR₁ξ : ¬ R₁ ≤ ξ := fun h => hOξ (hOR.trans h)
    ext x
    constructor
    · intro hx
      have hxR : x ∈ R₁ := hx.1
      have hx1 : x * 1 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R₁ {1} := Submodule.smul_mem _ (⟨x, hxR⟩ : R₁) (Submodule.subset_span rfl)
      simpa using hx1
    · intro hx
      refine ⟨?_, fun h R' _ hb => absurd hb.2.1 hR₁ξ⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      simp [Algebra.smul_def]

end Desingularization.SemistableReduction.LevelIdeals
