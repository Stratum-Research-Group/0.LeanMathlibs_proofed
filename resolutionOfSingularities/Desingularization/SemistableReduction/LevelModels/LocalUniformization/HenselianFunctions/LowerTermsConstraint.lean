import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LowerTermsCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem ProductAtlas.productChartRing_mono (S : ProductAtlas K a) {C C' : ValuationChart (normValuation Ω) K} (h : C.IsRefinedBy C') : productChartRing C a ≤ productChartRing C' a := by
  intro x hx
  have h1 := ((S.same_chart C).mem ⟨x, mem_adjoinParams_of_mem_productChartRing _ x hx⟩).2 hx
  have hle : S.𝒜.le (S.eA.symm C) (S.eA.symm C') := S.le_of_isRefinedBy (by simpa using h)
  exact ((S.same_chart C').mem _).1 (S.𝒜.le_R _ _ hle h1)

namespace TowerData
variable {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi} (D : TowerData S TH Lt)

def ExtendsWithPsiConstraint (t : Fin n) (Q : productChartRing D.baseChart a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (s s' : Fin e → Ω) : Prop :=
  ∃ π5 ∈ S.𝒜.centredPoints Ω (D.j 5), ∃ h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 5), π5.comp (Subring.inclusion h) = toRingHom D.sameElementsBase Q ∧
    ∀ l, s' l ^ (p ^ TH.D) + eval₂ (evalPoint π5 (Fin.append s 0)) s' (D.Lo' (nearIndexCommute n nA t) l) = 0

theorem toRingHom_eq_comp_of_isRefinedBy {C : ValuationChart (normValuation Ω) K} (hC : D.Ctop.IsRefinedBy C) (S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hCS : productChartRing C a ≤ S')
    (h : productChartRing D.baseChart a ≤ S') (π : S' →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) {l : ℕ} (hl : l ≤ 31) (h0l : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j l)) :
    toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h)) =
      ((toRingHom (S.same_chart C) (π.comp (Subalgebra.inclusion hCS))).comp
        (Subring.inclusion (S.𝒜.le_R _ _ (D.chartIndex_le_of_isRefinedBy hC hl)))).comp (Subring.inclusion h0l) := by
  rw [algHom_comp_inclusion_trans π (D.mem_productChartRing_of_isRefinedBy hC) hCS h,
    toRingHom_comp_inclusion D.sameElementsBase (S.same_chart C) (D.mem_productChartRing_of_isRefinedBy hC) (S.𝒜.le_R _ _ (D.chartIndex_le_of_isRefinedBy hC (Nat.zero_le 31))), ringHom_comp_inclusion_comp_inclusion]

theorem toRingHom_comp_inclusion_apply {C : ValuationChart (normValuation Ω) K} (hC : D.Ctop.IsRefinedBy C) (S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hCS : productChartRing C a ≤ S')
    (π : S' →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) {l : ℕ} (hl : l ≤ 31) (f : S.𝒜.R (D.j l)) (hf : ((f : adjoinParams K a) : Ω) ∈ S') :
    ((toRingHom (S.same_chart C) (π.comp (Subalgebra.inclusion hCS))).comp
        (Subring.inclusion (S.𝒜.le_R _ _ (D.chartIndex_le_of_isRefinedBy hC hl)))) f = π ⟨_, hf⟩ := by
  simp only [RingHom.comp_apply, toRingHom_apply, AlgHom.comp_apply]
  exact congrArg π (Subtype.ext rfl)

theorem extendsWithPsiConstraint_of_additiveSystemValue_eq_zero : ∀ C : ValuationChart (normValuation Ω) K, D.Ctop.IsRefinedBy C → ∀ (S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : productChartRing D.baseChart a ≤ S'),
    (S' : Set Ω) = localHenselization (normValuation Ω) (productChartRing C a) → ∀ π, IsCentredPoint S' C.x π →
    ∀ t s s' (c : Ω → Ω), (∀ f : S', c f = π f) →
      ((∀ l, additiveSystemValue p (TH.ψ t l) c s s' = 0) → D.ExtendsWithPsiConstraint t (π.comp (Subalgebra.inclusion h)) s s') ∧
      ((∀ l, additiveSystemValue p (TH.ψ t l) (fun z => c ((FF t).g.symm z)) s s' = 0) →
        D.ExtendsWithPsiConstraint t (D.familyAction false t (π.comp (Subalgebra.inclusion h))) s s') := by
  intro C hC S' h hS' π hπ t s s' c hc
  have hCS := productChartRing_le_of_eq_localHenselization S' hS'
  have hp := S.toRingHom_comp_inclusion_mem_centredPoints S' hCS π hπ
  have h05 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 5) := S.𝒜.le_R _ _ (D.chartIndex_mono (by norm_num))
  have h06 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (5 + 1)) := S.𝒜.le_R _ _ (D.chartIndex_mono (by norm_num))
  have hz : ∀ j, (Fin.append s (0 : Fin e → Ω)) (Fin.castAdd e j) = s j := fun j => Fin.append_left _ _ _
  have hmemC : ∀ {l : ℕ}, l ≤ 31 → ∀ f : S.𝒜.R (D.j l), ((f : adjoinParams K a) : Ω) ∈ S' := fun hl f =>
    hCS (((S.same_chart C).mem _).1 (S.𝒜.le_R _ _ (D.chartIndex_le_of_isRefinedBy hC hl) f.2))
  constructor
  · intro hpsi
    refine ⟨_, comp_inclusion_mem_centredPoints S.𝒜 (D.chartIndex_le_of_isRefinedBy hC (l := 5) (by norm_num)) hp, h05,
      (D.toRingHom_eq_comp_of_isRefinedBy hC S' hCS h π (by norm_num) h05).symm, fun l => ?_⟩
    rw [D.lowerOrderPolys_nearIndexCommute, D.pow_add_eval_psiLowerTermsOverChart t l _ c ?_ _ s s' hz]
    · exact hpsi l
    · intro jj i _
      rw [D.toRingHom_comp_inclusion_apply hC S' hCS π (by norm_num) _ (hmemC (by norm_num) _), ← hc]
      rw [D.coe_psiCoeff]
  · intro hpsi
    have hle6 := D.chartIndex_le_of_isRefinedBy hC (l := 5 + 1) (by norm_num)
    set π6 := (toRingHom (S.same_chart C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion (S.𝒜.le_R _ _ hle6))
    have hπ6 : π6 ∈ S.𝒜.centredPoints Ω (D.j (5 + 1)) := comp_inclusion_mem_centredPoints S.𝒜 hle6 hp
    obtain ⟨ν, T, hT, -, -, hm⟩ := D.ind (familyIndex n nA false t) 5 (by norm_num)
    rw [letters_familyIndex] at hT
    have hm' := hm h06 h05 π6 hπ6 (fun _ => 0) (fun _ => by simp)
    have e0 : (fun l : Fin e => π6 ν * (fun _ : Fin e => (0 : Ω)) l) = 0 := by funext l; simp
    rw [e0] at hm'
    have eQ : toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h)) = π6.comp (Subring.inclusion h06) :=
      D.toRingHom_eq_comp_of_isRefinedBy hC S' hCS h π (by norm_num) h06
    have hQ : toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (5 + 1)) :=
      ⟨h06, π6, hπ6, eQ.symm⟩
    obtain ⟨e1, -⟩ := D.toRingHom_familyAction (b := false) (t := t) (by norm_num) hQ
    refine ⟨T (evalPoint π6 0), hT.2.1 π6 hπ6 0 (fun _ => by simp), h05, ?_, fun l => ?_⟩
    · rw [e1, eQ, hm']
    · rw [D.lowerOrderPolys_nearIndexCommute, D.pow_add_eval_psiLowerTermsOverChart t l _ (fun z => c ((FF t).g.symm z)) ?_ _ s s' hz]
      · exact hpsi l
      · intro jj i _
        have hg : (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ S' := by
          change _ ∈ (S' : Set Ω); rw [hS']
          exact HenselizationSubalgebra.localHenselization_mono (S.productChartRing_mono (S.isRefinedBy_trans (S.isRefinedBy_refl _) hC)) (D.ψ_mem t l jj i).2
        have key := familyLetter_extension_evalPoint_zero_apply D.hB D.hG S Lt false t hT (S.𝒜.le_R _ _ hle6) S' hCS hS' π hπ (D.psiCoeff t l jj i)
          ⟨_, hg⟩ (by simp [D.coe_psiCoeff])
        rw [key]; exact hc ⟨_, hg⟩

end TowerData
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
