import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.LowerTermsAdditiveSystem
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem ProductChartAtlas.centerSubalgebraAdjoin_mono (_S : ProductChartAtlas κg K a) {C C' : ValuationChart (normValuation Ω) K} (h : C.IsDominatedBy C') : centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a :=
  centerSubalgebra_mono (sup_le_sup_right h.centerRing_le _)

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

def ExtendsSatisfyingConstraint (t : Fin n) (Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) (s s' : Fin e → Ω) : Prop :=
  ∃ π5 ∈ S.𝒜.centredPoints Ω (D.j 5), ∃ h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 5), π5.comp (Subring.inclusion h) = ringHomOfAlgHom D.hasSameElements_base Q ∧
    ∀ l, s' l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π5 (Fin.append s 0)) s' (D.Lo' (familyPairIndex n nA t) l) = 0

theorem ringHomOfAlgHom_eq_comp_inclusion {C : ValuationChart (normValuation Ω) K} [Fact (C.IsCenterOfFiniteType κg)] (hC : D.Ctop.IsDominatedBy C) (S' : Subalgebra k Ω) (hCS : centerSubalgebraSupAdjoin C a ≤ S')
    (h : centerSubalgebraSupAdjoin D.baseChart a ≤ S') (π : S' →ₐ[k] Ω) {l : ℕ} (hl : l ≤ 31) (h0l : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j l)) :
    ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h)) =
      ((ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp
        (Subring.inclusion (S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC hl)))).comp (Subring.inclusion h0l) := by
  rw [algHom_comp_inclusion_eq_comp_comp π (D.mem_centerSubalgebraAdjoin_of_isDominatedBy hC) hCS h,
    ringHomOfAlgHom_comp_inclusion D.hasSameElements_base (S.chartRing_index_eq_centerSubalgebraAdjoin C) (D.mem_centerSubalgebraAdjoin_of_isDominatedBy hC) (S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC (Nat.zero_le 31))), ringHom_comp_inclusion_comp_inclusion]

theorem ringHomOfAlgHom_comp_inclusion_apply {C : ValuationChart (normValuation Ω) K} [Fact (C.IsCenterOfFiniteType κg)] (hC : D.Ctop.IsDominatedBy C) (S' : Subalgebra k Ω) (hCS : centerSubalgebraSupAdjoin C a ≤ S')
    (π : S' →ₐ[k] Ω) {l : ℕ} (hl : l ≤ 31) (f : S.𝒜.R (D.j l)) (hf : ((f : adjoinTuple K a) : Ω) ∈ S') :
    ((ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp
        (Subring.inclusion (S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC hl)))) f = π ⟨_, hf⟩ := by
  simp only [RingHom.comp_apply, ringHomOfAlgHom_apply, AlgHom.comp_apply]
  exact congrArg π (Subtype.ext rfl)

theorem extendsSatisfyingConstraint_of_additiveSystemValue_eq_zero : ∀ C : ValuationChart (normValuation Ω) K, D.Ctop.IsDominatedBy C → ∀ (S' : Subalgebra k Ω) (h : centerSubalgebraSupAdjoin D.baseChart a ≤ S'),
    (S' : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a) → ∀ π, IsCentredPoint S' C.x π →
    ∀ t s s' (c : Ω → Ω), (∀ f : S', c f = π f) →
      ((∀ l, additiveSystemValue p (TH.ψ t l) c s s' = 0) → D.ExtendsSatisfyingConstraint t (π.comp (Subalgebra.inclusion h)) s s') ∧
      ((∀ l, additiveSystemValue p (TH.ψ t l) (fun z => c ((FF t).g.symm z)) s s' = 0) →
        D.ExtendsSatisfyingConstraint t (D.familyAction false t (π.comp (Subalgebra.inclusion h))) s s') := by
  intro C hC S' h hS' π hπ t s s' c hc
  haveI : Fact (C.IsCenterOfFiniteType κg) := ⟨D.isCenterOfFiniteType_of_isDominatedBy hC⟩
  have hCS := centerSubalgebraAdjoin_le_of_eq_localHenselization S' hS'
  have hp := S.ringHomOfAlgHom_mem_centredPoints S' hCS π hπ
  have h05 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 5) := S.𝒜.le_R _ _ (D.le_index_of_le (by norm_num))
  have h06 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (5 + 1)) := S.𝒜.le_R _ _ (D.le_index_of_le (by norm_num))
  have hz : ∀ j, (Fin.append s (0 : Fin e → Ω)) (Fin.castAdd e j) = s j := fun j => Fin.append_left _ _ _
  have hmemC : ∀ {l : ℕ}, l ≤ 31 → ∀ f : S.𝒜.R (D.j l), ((f : adjoinTuple K a) : Ω) ∈ S' := fun hl f =>
    hCS (((S.chartRing_index_eq_centerSubalgebraAdjoin C).mem _).1 (S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC hl) f.2))
  constructor
  · intro hpsi
    refine ⟨_, comp_inclusion_mem_centredPoints S.𝒜 (D.chartIndex_le_index_of_isDominatedBy hC (l := 5) (by norm_num)) hp, h05,
      (D.ringHomOfAlgHom_eq_comp_inclusion hC S' hCS h π (by norm_num) h05).symm, fun l => ?_⟩
    rw [D.lowerTermsPoly_familyPairIndex, D.pow_add_eval₂_lowerTerms_eq_additiveSystemValue t l _ c ?_ _ s s' hz]
    · exact hpsi l
    · intro jj i _
      rw [D.ringHomOfAlgHom_comp_inclusion_apply hC S' hCS π (by norm_num) _ (hmemC (by norm_num) _), ← hc]
      rw [D.coe_coeffInRing]
  · intro hpsi
    have hle6 := D.chartIndex_le_index_of_isDominatedBy hC (l := 5 + 1) (by norm_num)
    set π6 := (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion (S.𝒜.le_R _ _ hle6))
    have hπ6 : π6 ∈ S.𝒜.centredPoints Ω (D.j (5 + 1)) := comp_inclusion_mem_centredPoints S.𝒜 hle6 hp
    obtain ⟨ν, T, hT, -, -, hm⟩ := D.ind (phiLetterIndex n nA false t) 5 (by norm_num)
    rw [letterOfIndex_automorphismIndex] at hT
    have hm' := hm h06 h05 π6 hπ6 (fun _ => 0) (fun _ => by simp)
    have e0 : (fun l : Fin e => π6 ν * (fun _ : Fin e => (0 : Ω)) l) = 0 := by funext l; simp
    rw [e0] at hm'
    have eQ : ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h)) = π6.comp (Subring.inclusion h06) :=
      D.ringHomOfAlgHom_eq_comp_inclusion hC S' hCS h π (by norm_num) h06
    have hQ : ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (5 + 1)) :=
      ⟨h06, π6, hπ6, eQ.symm⟩
    obtain ⟨e1, -⟩ := D.ringHomOfAlgHom_automorphismMap (b := false) (t := t) (by norm_num) hQ
    refine ⟨T (Desingularization.HenselianFunctions.evalPoint π6 0), hT.2.1 π6 hπ6 0 (fun _ => by simp), h05, ?_, fun l => ?_⟩
    · rw [e1, eQ, hm']
    · rw [D.lowerTermsPoly_familyPairIndex, D.pow_add_eval₂_lowerTerms_eq_additiveSystemValue t l _ (fun z => c ((FF t).g.symm z)) ?_ _ s s' hz]
      · exact hpsi l
      · intro jj i _
        have hg : (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ S' := by
          change _ ∈ (S' : Set Ω); rw [hS']
          exact LocalHenselization.localHenselization_mono (S.centerSubalgebraAdjoin_mono (S.isDominatedBy_trans (S.isDominatedBy_refl _) hC)) (D.ψ_mem t l jj i).2
        have key := letterExtension_evalPoint_zero_eq_of_isCentredPoint D.hB D.hG S Lt false t hT (S.𝒜.le_R _ _ hle6) S' hCS hS' π hπ (D.coeffInRing t l jj i)
          ⟨_, hg⟩ (by simp [D.coe_coeffInRing])
        rw [key]; exact hc ⟨_, hg⟩

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower
