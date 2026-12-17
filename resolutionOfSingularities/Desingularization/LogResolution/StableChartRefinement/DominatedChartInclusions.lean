import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.AtlasRingEvaluation
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem algHom_comp_inclusion_eq_comp_comp {A : Type u} [CommRing A] [Algebra k A] {B₀ B S' : Subalgebra k Ω} (π : S' →ₐ[k] A)
    (h₁ : B₀ ≤ B) (h₂ : B ≤ S') (h : B₀ ≤ S') :
    π.comp (Subalgebra.inclusion h) = (π.comp (Subalgebra.inclusion h₂)).comp (Subalgebra.inclusion h₁) := by
  ext x
  rfl

theorem ringHom_comp_inclusion_comp_inclusion {L A : Type u} [Field L] [CommRing A] {R₀ R₁ R₂ : Subring L} (f : R₂ →+* A)
    (h₁ : R₀ ≤ R₁) (h₂ : R₁ ≤ R₂) :
    (f.comp (Subring.inclusion h₂)).comp (Subring.inclusion h₁) = f.comp (Subring.inclusion (h₁.trans h₂)) := by
  ext x
  rfl

theorem centerSubalgebraAdjoin_le_of_eq_localHenselization {C : ValuationChart (normValuation Ω) K} [hCG : Fact (C.IsCenterOfFiniteType κg)] (S' : Subalgebra k Ω) (hS' : (S' : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a)) :
    centerSubalgebraSupAdjoin C a ≤ S' := fun x hx => by
  change x ∈ (S' : Set Ω)
  rw [hS']
  exact LocalHenselization.mem_localHenselization (fun c hc => centerRing_le_centerSubalgebraAdjoin C (mem_centerRing_of_isCenterOfFiniteType hCG.out c hc)) hx

theorem ProductChartAtlas.ringHomOfAlgHom_mem_centredPoints (S : ProductChartAtlas κg K a) {C : ValuationChart (normValuation Ω) K} [Fact (C.IsCenterOfFiniteType κg)] (S' : Subalgebra k Ω) (hCS : centerSubalgebraSupAdjoin C a ≤ S') (π : S' →ₐ[k] Ω)
    (hπ : IsCentredPoint S' C.x π) : ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS)) ∈ S.𝒜.centredPoints Ω (S.index C) :=
  (S.mem_points_iff_isPoint_of_range_eq _ (S.chartRing_index_eq_centerSubalgebraAdjoin C) C.x (S.mem_coordSet_index_iff C) _).2 ⟨fun _ => hπ.1 _, fun l _ hg => hπ.2 l _ hg⟩

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

theorem chartIndex_le_index_of_isDominatedBy {C : ValuationChart (normValuation Ω) K} [Fact (C.IsCenterOfFiniteType κg)] (hC : D.Ctop.IsDominatedBy C) {l : ℕ} (hl : l ≤ 31) : S.𝒜.le (D.j l) (S.index C) := by
  refine S.𝒜.le_trans _ _ _ (D.le_index_of_le hl) (S.le_of_isDominatedBy ?_)
  rw [S.chart_index]
  exact S.isDominatedBy_trans D.top hC

theorem mem_centerSubalgebraAdjoin_of_isDominatedBy {C : ValuationChart (normValuation Ω) K} (hC : D.Ctop.IsDominatedBy C) : ∀ x ∈ centerSubalgebraSupAdjoin D.baseChart a, x ∈ centerSubalgebraSupAdjoin C a := by
  intro x hx
  haveI : Fact (C.IsCenterOfFiniteType κg) := ⟨D.isCenterOfFiniteType_of_isDominatedBy hC⟩
  have h1 := ((D.hasSameElements_base).mem ⟨x, mem_adjoinTuple_of_mem_centerSubalgebraAdjoin _ x hx⟩).2 hx
  have h2 := S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC (Nat.zero_le 31)) h1
  exact ((S.chartRing_index_eq_centerSubalgebraAdjoin C).mem _).1 h2

theorem familyAction_apply_eq_of_isCentredPoint : ∀ C : ValuationChart (normValuation Ω) K, D.Ctop.IsDominatedBy C → ∀ (S' : Subalgebra k Ω) (h : centerSubalgebraSupAdjoin D.baseChart a ≤ S'),
    (S' : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a) → ∀ π, IsCentredPoint S' C.x π →
    ∀ b t (f : centerSubalgebraSupAdjoin D.baseChart a) (f' : S'), (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) f →
      D.familyAction b t (π.comp (Subalgebra.inclusion h)) f = π f' := by
  intro C hC S' h hS' π hπ b t f f' hf
  haveI : Fact (C.IsCenterOfFiniteType κg) := ⟨D.isCenterOfFiniteType_of_isDominatedBy hC⟩
  have hCS := centerSubalgebraAdjoin_le_of_eq_localHenselization S' hS'
  have hle1 := D.chartIndex_le_index_of_isDominatedBy hC (l := 1) (by norm_num)
  have hp := S.ringHomOfAlgHom_mem_centredPoints S' hCS π hπ
  set π₁ := (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion (S.𝒜.le_R _ _ hle1))
  have hπ₁ : π₁ ∈ S.𝒜.centredPoints Ω (D.j 1) := comp_inclusion_mem_centredPoints S.𝒜 hle1 hp
  have h01 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (0 + 1)) := S.𝒜.le_R _ _ (D.hj 0)
  have hC1 : centerSubalgebraSupAdjoin D.baseChart a ≤ centerSubalgebraSupAdjoin C a := D.mem_centerSubalgebraAdjoin_of_isDominatedBy hC
  have eQ : ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h)) = π₁.comp (Subring.inclusion h01) := by
    rw [algHom_comp_inclusion_eq_comp_comp π hC1 hCS h, ringHomOfAlgHom_comp_inclusion D.hasSameElements_base (S.chartRing_index_eq_centerSubalgebraAdjoin C) hC1 (S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC (Nat.zero_le 31)))]
    simp only [π₁]
    rw [ringHom_comp_inclusion_comp_inclusion]
  obtain ⟨ν, T, hT, -, -, hm⟩ := D.ind (phiLetterIndex n nA b t) 0 (by norm_num)
  rw [letterOfIndex_automorphismIndex] at hT
  have hm' := hm h01 le_rfl π₁ hπ₁ (fun _ => 0) (fun _ => by simp)
  have e0 : (fun l : Fin e => π₁ ν * (fun _ : Fin e => (0 : Ω)) l) = 0 := by
    funext l
    simp
  rw [e0] at hm'
  have hlev : D.m (phiLetterIndex n nA b t) (fun _ => 0) (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))) ∈
      S.𝒜.extendablePoints Ω (D.j 0) (D.j 0) := by
    rw [eQ, hm']
    exact ⟨le_rfl, _, hT.2.1 π₁ hπ₁ 0 (fun _ => by simp), rfl⟩
  have h1 := ringHomOfAlgHom_algHomOfRingHomWithDefault D.hasSameElements_base (D.compatible_of_mem_level hlev) (π.comp (Subalgebra.inclusion h))
  have h2 := congrArg (fun g => g (D.hasSameElements_base.ringEquiv.symm f)) h1
  simp only [ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at h2
  change (D.familyAction b t (π.comp (Subalgebra.inclusion h))) f = π f'
  unfold ChartTower.familyAction
  rw [h2, eQ, hm']
  exact letterExtension_evalPoint_zero_eq_of_isCentredPoint D.hB D.hG S Lt b t hT (S.𝒜.le_R _ _ hle1) S' hCS hS' π hπ (D.hasSameElements_base.ringEquiv.symm f) f'
    (by rw [hf]; rfl)

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower
