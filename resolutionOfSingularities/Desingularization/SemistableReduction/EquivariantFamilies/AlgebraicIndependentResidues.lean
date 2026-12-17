import Desingularization.SemistableReduction.EquivariantFamilies.ResiduesNearSpecialization
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.RationalRankCharts Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear

theorem existsAlgebraicIndependentResiduesEqResidueTrdeg {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
    {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X} :
    ExistsAlgebraicIndependentResiduesEqResidueTrdeg (X := X) (Y := Y) := by
  classical
  intro Z j hj hHyp A₂ C₂' A₂' _ H₀ hGen
  obtain ⟨hB, hC, hAC, hk, -⟩ := hHyp
  have := hC; have := hAC; have := hk
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := fun c hc => normValuation_eq_one_of_norm_eq_one (hB.triv c hc)
  have htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hB.triv c hc).le
  have hLh := henselianValuesMemHenselization_of_isAlgClosed (k := k) (Ω := Ω) hw
  have hAbh := ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw
  have hLe : Algebra.EssFiniteType k (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := by
    rw [← adjoinTuple_variables Z]; exact MonomialRefinement.essFiniteType_sup_adjoin_of_finite X.C₁.essFiniteType _ (Set.finite_range _)
  obtain ⟨m, F, hNearResIndep, hm, hQ, hϑ⟩ := exists_algebraicIndependentResidues_near_specialization hB Z hj
  have hadj : Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))) = (Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))).map Z.Qb :=
    (AlgHom.map_adjoin Z.Qb _).symm
  have hden : ∀ l, ∃ g h : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, g ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) ∧ h ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) ∧
      ‖Z.Qb h‖ = 1 ∧ F l = g / h := by
    intro l
    have h1 : Z.Qb (F l) ∈ (Z.R₁.R : Set Ω) := hQ l
    rw [hGen] at h1
    obtain ⟨g, hg, h, hh, hh1, he⟩ := h1
    rw [hadj] at hg hh
    obtain ⟨g', hg', rfl⟩ := hg
    obtain ⟨h', hh', rfl⟩ := hh
    refine ⟨g', h', hg', hh', norm_eq_one_of_normValuation_eq_one hh1, Z.Qb.toRingHom.injective ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_div₀]
    exact he
  choose g h hg hh hh1 hFe using hden
  refine ⟨Finset.univ.image h, fun c ϑ hth hK => ⟨m, fun l => ϑ (F l), fun l => ?_, ?_, ?_⟩⟩
  · show ϑ (F l) ∈ localizationSetAtCenter (normValuation Ω) _
    have hϑh : ‖ϑ (h l)‖ = 1 := by
      rw [hK (h l) (Finset.mem_image_of_mem h (Finset.mem_univ l))]; exact hh1 l
    refine ⟨ϑ (g l), ?_, ϑ (h l), ?_, normValuation_eq_one_of_norm_eq_one hϑh, by rw [hFe l, map_div₀]⟩
    · rw [← AlgHom.map_adjoin]; exact ⟨g l, hg l, rfl⟩
    · rw [← AlgHom.map_adjoin]; exact ⟨h l, hh l, rfl⟩
  · exact algebraicIndependentResidues_of_near htriv hNearResIndep (hϑ c ϑ hth)
  · have hnear : ∀ x ∈ ϑ.fieldRange, ‖x‖ ≤ 1 → ∃ y ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b, ‖x - y‖ < 1 := by
      rintro _ ⟨f, rfl⟩ -
      have hcl := apply_mem_closure_of_isSpecializationMap hLh hB.triv hj hth f
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hcl 1 one_pos
      exact ⟨y, hy, by rwa [dist_eq_norm] at hd⟩
    apply le_antisymm
    · exact le_residueTrdeg_of_algebraicIndependentResidues htriv hw hAbh ϑ.fieldRange (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) hLe hnear (fun l => ⟨F l, rfl⟩)
        (algebraicIndependentResidues_of_near htriv hNearResIndep (hϑ c ϑ hth))
    · rw [hm]; exact residueTrdeg_le_of_near htriv hw hAbh ϑ.fieldRange (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) hLe hnear

end Desingularization.SemistableReduction.EquivariantActions
