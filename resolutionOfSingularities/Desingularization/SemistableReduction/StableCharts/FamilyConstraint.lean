import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.CoefficientLift
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem ProductChartAtlas.productChartRing_mono (S : ProductChartAtlas K a) {C C' : MonomialChart (normValuation Ω) K} (h : C.IsDominatedBy C') : productChartRing C a ≤ productChartRing C' a := by
  intro x hx
  have h1 := ((S.sameElements_chartRing_productChartRing C).mem ⟨x, mem_adjoinTuple_of_mem_productChartRing _ x hx⟩).2 hx
  have hle : S.𝒜.le (S.eA.symm C) (S.eA.symm C') := S.atlas_isDominatedBy_of_isDominatedBy (by simpa using h)
  exact ((S.sameElements_chartRing_productChartRing C').mem _).1 (S.𝒜.le_R _ _ hle h1)

namespace ChartTowerData
variable {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTowerData S TH Lt)

def SatisfiesFamilyConstraint (t : Fin n) (Q : productChartRing D.baseChart a →ₐ[k] Ω) (s s' : Fin e → Ω) : Prop :=
  ∃ π5 ∈ S.𝒜.centredPoints Ω (D.j 5), ∃ h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 5), π5.comp (Subring.inclusion h) = pointRingHom D.baseIdentification Q ∧
    ∀ l, s' l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π5 (Fin.append s 0)) s' (D.Lo' (nearIndexFamilySwap n nA t) l) = 0

theorem pointRingHom_eq_comp_of_isDominatedBy {C : MonomialChart (normValuation Ω) K} (hC : D.Ctop.IsDominatedBy C) (S' : Subalgebra k Ω) (hCS : productChartRing C a ≤ S')
    (h : productChartRing D.baseChart a ≤ S') (π : S' →ₐ[k] Ω) {l : ℕ} (hl : l ≤ 31) (h0l : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j l)) :
    pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h)) =
      ((pointRingHom (S.sameElements_chartRing_productChartRing C) (π.comp (Subalgebra.inclusion hCS))).comp
        (Subring.inclusion (S.𝒜.le_R _ _ (D.chartIndex_isDominatedBy_of_isDominatedBy hC hl)))).comp (Subring.inclusion h0l) := by
  rw [algHom_comp_inclusion_eq_comp π (D.mem_productChartRing_of_isDominatedBy hC) hCS h,
    pointRingHom_comp_inclusion D.baseIdentification (S.sameElements_chartRing_productChartRing C) (D.mem_productChartRing_of_isDominatedBy hC) (S.𝒜.le_R _ _ (D.chartIndex_isDominatedBy_of_isDominatedBy hC (Nat.zero_le 31))), ringHom_comp_inclusion_comp_inclusion]

theorem pointRingHom_comp_inclusion_apply {C : MonomialChart (normValuation Ω) K} (hC : D.Ctop.IsDominatedBy C) (S' : Subalgebra k Ω) (hCS : productChartRing C a ≤ S')
    (π : S' →ₐ[k] Ω) {l : ℕ} (hl : l ≤ 31) (f : S.𝒜.R (D.j l)) (hf : ((f : adjoinTuple K a) : Ω) ∈ S') :
    ((pointRingHom (S.sameElements_chartRing_productChartRing C) (π.comp (Subalgebra.inclusion hCS))).comp
        (Subring.inclusion (S.𝒜.le_R _ _ (D.chartIndex_isDominatedBy_of_isDominatedBy hC hl)))) f = π ⟨_, hf⟩ := by
  simp only [RingHom.comp_apply, pointRingHom_apply, AlgHom.comp_apply]
  exact congrArg π (Subtype.ext rfl)

theorem satisfiesFamilyConstraint_of_evalAdditiveSystem_eq_zero : ∀ C : MonomialChart (normValuation Ω) K, D.Ctop.IsDominatedBy C → ∀ (S' : Subalgebra k Ω) (h : productChartRing D.baseChart a ≤ S'),
    (S' : Set Ω) = localHenselization (normValuation Ω) (productChartRing C a) → ∀ π, IsCentredPoint S' C.x π →
    ∀ t s s' (c : Ω → Ω), (∀ f : S', c f = π f) →
      ((∀ l, evalAdditiveSystem p (TH.ψ t l) c s s' = 0) → D.SatisfiesFamilyConstraint t (π.comp (Subalgebra.inclusion h)) s s') ∧
      ((∀ l, evalAdditiveSystem p (TH.ψ t l) (fun z => c ((FF t).g.symm z)) s s' = 0) →
        D.SatisfiesFamilyConstraint t (D.familyAction false t (π.comp (Subalgebra.inclusion h))) s s') := by
  intro C hC S' h hS' π hπ t s s' c hc
  have hCS := productChartRing_le_of_coe_eq_henselization S' hS'
  have hp := S.pointRingHom_comp_inclusion_mem_centredPoints S' hCS π hπ
  have h05 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 5) := S.𝒜.le_R _ _ (D.isDominatedBy_chartIndex_of_le (by norm_num))
  have h06 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (5 + 1)) := S.𝒜.le_R _ _ (D.isDominatedBy_chartIndex_of_le (by norm_num))
  have hz : ∀ j, (Fin.append s (0 : Fin e → Ω)) (Fin.castAdd e j) = s j := fun j => Fin.append_left _ _ _
  have hmemC : ∀ {l : ℕ}, l ≤ 31 → ∀ f : S.𝒜.R (D.j l), ((f : adjoinTuple K a) : Ω) ∈ S' := fun hl f =>
    hCS (((S.sameElements_chartRing_productChartRing C).mem _).1 (S.𝒜.le_R _ _ (D.chartIndex_isDominatedBy_of_isDominatedBy hC hl) f.2))
  constructor
  · intro hpsi
    refine ⟨_, comp_inclusion_mem_centredPoints S.𝒜 (D.chartIndex_isDominatedBy_of_isDominatedBy hC (l := 5) (by norm_num)) hp, h05,
      (D.pointRingHom_eq_comp_of_isDominatedBy hC S' hCS h π (by norm_num) h05).symm, fun l => ?_⟩
    rw [D.lowerTerm_phiRelationIndex_eq, D.pow_add_eval₂_liftedFamilyLowerTerms_eq t l _ c ?_ _ s s' hz]
    · exact hpsi l
    · intro jj i _
      rw [D.pointRingHom_comp_inclusion_apply hC S' hCS π (by norm_num) _ (hmemC (by norm_num) _), ← hc]
      rw [D.coe_coeffInChartRing]
  · intro hpsi
    have hle6 := D.chartIndex_isDominatedBy_of_isDominatedBy hC (l := 5 + 1) (by norm_num)
    set π6 := (pointRingHom (S.sameElements_chartRing_productChartRing C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion (S.𝒜.le_R _ _ hle6))
    have hπ6 : π6 ∈ S.𝒜.centredPoints Ω (D.j (5 + 1)) := comp_inclusion_mem_centredPoints S.𝒜 hle6 hp
    obtain ⟨ν, T, hT, -, -, hm⟩ := D.ind (familyLetterIndex n nA false t) 5 (by norm_num)
    rw [letterAt_phiIndex] at hT
    have hm' := hm h06 h05 π6 hπ6 (fun _ => 0) (fun _ => by simp)
    have e0 : (fun l : Fin e => π6 ν * (fun _ : Fin e => (0 : Ω)) l) = 0 := by funext l; simp
    rw [e0] at hm'
    have eQ : pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h)) = π6.comp (Subring.inclusion h06) :=
      D.pointRingHom_eq_comp_of_isDominatedBy hC S' hCS h π (by norm_num) h06
    have hQ : pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (5 + 1)) :=
      ⟨h06, π6, hπ6, eQ.symm⟩
    obtain ⟨e1, -⟩ := D.pointRingHom_phiLetterMap_eq_and_mem_level (b := false) (t := t) (by norm_num) hQ
    refine ⟨T (Desingularization.HenselianFunctions.evalPoint π6 0), hT.2.1 π6 hπ6 0 (fun _ => by simp), h05, ?_, fun l => ?_⟩
    · rw [e1, eQ, hm']
    · rw [D.lowerTerm_phiRelationIndex_eq, D.pow_add_eval₂_liftedFamilyLowerTerms_eq t l _ (fun z => c ((FF t).g.symm z)) ?_ _ s s' hz]
      · exact hpsi l
      · intro jj i _
        have hg : (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ S' := by
          change _ ∈ (S' : Set Ω); rw [hS']
          exact LocalHenselizationToricRefinement.localHenselization_mono (S.productChartRing_mono (S.isDominatedBy_trans (S.isDominatedBy_refl _) hC)) (D.ψ_mem t l jj i).2
        have key := extension_phiLetter_evalPoint_zero_eq_centredPoint D.hB D.hG S Lt false t hT (S.𝒜.le_R _ _ hle6) S' hCS hS' π hπ (D.coeffLift t l jj i)
          ⟨_, hg⟩ (by simp [D.coe_coeffInChartRing])
        rw [key]; exact hc ⟨_, hg⟩

end ChartTowerData
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
