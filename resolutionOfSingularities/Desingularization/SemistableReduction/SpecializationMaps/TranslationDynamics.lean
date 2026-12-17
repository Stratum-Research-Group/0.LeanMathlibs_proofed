import Desingularization.SemistableReduction.SpecializationMaps.LaurentMonomialNorms
import Desingularization.SemistableReduction.StableCharts.ThetaMapsIntoHenselization
import Desingularization.SemistableReduction.EquivariantFamilies.CenteredPointOverTranslate
import Desingularization.SemistableReduction.StableCharts.ExtendedEmbedding
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.GaussBallOntoCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall Desingularization.SemistableReduction.EquivariantActions.UnitNormMap

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem exists_finset_mem_center_of_isSpecializationMap [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _))))
    (hvR : ∀ i, parameterAndGaussVariables Z i ∈ Z.R₁.R) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω),
      IsSpecializationMap Z j c ϑ → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
      (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R →
        ϑ f ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _)))) ∧
      ∀ i, parameterAndGaussVariables Z i ∈ localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))) := by
  classical
  obtain ⟨H1, hH1⟩ := CenterDivision.exists_finset_map_mem_center Z H₀ hH₀
  have keyv : ∀ i : Fin (Z.m + 1), ∃ g' h' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, g' ∈ Algebra.adjoin k (H₀ : Set _) ∧
      h' ∈ Algebra.adjoin k (H₀ : Set _) ∧ ‖Z.Qb h'‖ = 1 ∧
      (⟨parameterAndGaussVariables Z i, UnitBallLifting.variables_mem_adjoinTuple Z i⟩ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) * h' = g' := by
    intro i
    have hc : Z.Qb ⟨parameterAndGaussVariables Z i, UnitBallLifting.variables_mem_adjoinTuple Z i⟩ ∈ localizationSetAtCenter (normValuation Ω)
        (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _))) := by
      rw [UnitBallLifting.extendedEmbedding_variables Z i _ rfl, ← hH₀]; exact hvR i
    obtain ⟨g, hg, h, hh, hw, he⟩ := hc
    have e : Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _)) =
        (Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))).map Z.Qb := (AlgHom.map_adjoin _ _).symm
    rw [e] at hg hh
    obtain ⟨g', hg', rfl⟩ := hg
    obtain ⟨h', hh', rfl⟩ := hh
    have hn : ‖Z.Qb h'‖ = 1 := by
      have h2 : ‖Z.Qb h'‖₊ = 1 := hw
      have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) h2
      simpa using h3
    refine ⟨g', h', hg', hh', hn, ?_⟩
    have h0 : Z.Qb h' ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn
    apply Z.Qb.toRingHom.injective
    show Z.Qb (_ * h') = Z.Qb g'
    rw [map_mul, he]
    exact div_mul_cancel₀ (Z.Qb g') h0
  choose gv hv hgv hhv hnv hrelv using keyv
  refine ⟨H1 ∪ Finset.univ.image hv, fun c ϑ hT hn => ?_⟩
  have hn1 : ∀ h ∈ H1, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hn h (Finset.mem_union_left _ hh)
  have hgen := hH1 ϑ hn1
  set B := Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))) with hBdef
  have eB : B = (Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))).map ϑ := (AlgHom.map_adjoin _ _).symm
  have memB : ∀ y ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)), ϑ y ∈ B := fun y hy => by
    rw [eB]; exact ⟨y, hy, rfl⟩
  refine ⟨fun f hf => ?_, fun i => ?_⟩
  · have h1 : (f : Ω) ∈ localizationSetAtCenter (normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
    obtain ⟨g, hg, h, hh, hw, he⟩ := h1
    have hC1 : ∀ y ∈ Z.A₁, y ∈ X.C₁.R := fun y hy => by
      have : y ∈ localizationSetAtCenter (normValuation Ω) Z.A₁ := le_localizationAtCenterSubalgebra Z.A₁ hy
      rw [← Z.hA₁.2] at this; exact this
    let g' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨g, GenericShiftDynamics.mem_adjoinTuple_of_mem_thirdChart Z (GenericShiftDynamics.secondChart_le_thirdChart X (GenericShiftDynamics.firstChart_le_secondChart X (hC1 g hg)))⟩
    let h' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨h, GenericShiftDynamics.mem_adjoinTuple_of_mem_thirdChart Z (GenericShiftDynamics.secondChart_le_thirdChart X (GenericShiftDynamics.firstChart_le_secondChart X (hC1 h hh)))⟩
    have nh : ‖h‖ = 1 := by
      have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (show ‖h‖₊ = 1 from hw); simpa using h3
    have h0 : h ≠ 0 := fun h0 => by rw [h0, norm_zero] at nh; exact zero_ne_one nh
    have nth : ‖ϑ h'‖ = 1 := CenterDivision.norm_apply_eq_one_of_norm_eq_one Z hj hB hT h' (hC1 h hh) nh
    have hrel : f * h' = g' := Subtype.ext (by
      show (f : Ω) * h = g
      rw [he, div_mul_cancel₀ _ h0])
    have ef : ϑ f = ϑ g' / ϑ h' := by
      have h0'' : ϑ h' ≠ 0 := fun e => by rw [e, norm_zero] at nth; exact zero_ne_one nth
      rw [eq_div_iff h0'', ← map_mul, hrel]
    rw [ef]; exact CenterDivision.div_mem_center_of_norm_eq_one (hgen g' hg) (hgen h' hh) nth
  · have hvϑ : ϑ ⟨parameterAndGaussVariables Z i, UnitBallLifting.variables_mem_adjoinTuple Z i⟩ = parameterAndGaussVariables Z i := hT.2 i _ rfl
    have hn2 : ‖ϑ (hv i)‖ = 1 :=
      (hn _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans (hnv i)
    have h0 : ϑ (hv i) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn2; exact zero_ne_one hn2
    refine ⟨ϑ (gv i), memB _ (hgv i), ϑ (hv i), memB _ (hhv i), ?_, ?_⟩
    · have : ‖ϑ (hv i)‖₊ = 1 := NNReal.eq (by simpa using hn2)
      exact this
    · rw [← hvϑ, eq_div_iff h0, ← map_mul, hrelv i]

theorem inUnitBall_val {L : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) :
    InUnitBall (normValuation Ω) S C'.x S.val := by
  refine ⟨fun f => ?_, fun i f _ => ?_⟩
  · simp
  · simp only [Subalgebra.coe_val, sub_self, map_zero]
    exact (Valuation.pos_iff _).2 (C'.monomialCoordinates_ne_zero i)

theorem mem_pointLevel_two_of_translationDynamics (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hC : StandingHypotheses Z D H₀) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, parameterAndGaussVariables Z i ∈ S)
    (hid : IsPointOverComp Z ϑ S S.val (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)))
    (P₀ : Point Z) (hP₀ : IsPointOverComp Z ϑ S S.val P₀) (hR2 : BallPointLevels.IsRestrictionOfPoint X P₀.1)
    (hP₀a : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i)
    (Q'' : Point Z) (hb : D.b1 (D.Θ (shiftedParam Z j c) P₀) Q'') :
    Q''.1 ∈ X.Lev 2 ∧ P₀.1 ∈ X.Lev 2 ∧ (∀ i, ‖shiftedParam Z j c i‖₊ ≤ X.ρ) ∧ P₀.2 = parameterAndGaussVariables Z := by
  obtain ⟨hLev, hΘ, -, -, hE0, hE1, hGen, hb1, hsmall, -, hB, -⟩ := hC
  have hE : D.E0 (identityPoint Z) := hE0 ▸ UnitBallLifting.isConjugateOfIdentity_identityPoint Z
  have hG : D.Gen (identityPoint Z) (baseParam Y) := hGen ▸ StableToricRefinement.baseParamGenericAtId Z
  have h6 : identityPoint Z ∈ D.Lev 6 := D.E0_lev _ hE
  have h3 : identityPoint Z ∈ D.Lev 3 := D.lev_anti _ (D.lev_anti _ (D.lev_anti _ h6))
  have h1 : (identityPoint Z).1 ∈ X.Lev 1 := by
    have h1' : identityPoint Z ∈ D.Lev 1 := D.lev_anti _ (D.lev_anti _ h3)
    rw [hLev] at h1'; exact h1'.1
  have hlc : specializedParam Z j c (identityPoint Z) ∈ D.small := (hsmall _).2 (SpecializedParameterRadius.nnnorm_specializedParam_identityPoint_le_radius hB Z hj c)
  have hs0 : baseParam Y ∈ D.small := D.gen_small _ _ hG
  have hcpr : shiftedParam Z j c ∈ D.small := D.small.sub_mem hs0 hlc
  have heq : D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z) = P₀ := by
    apply Prod.ext
    · apply StableToricRefinement.ConjugationFamilies.productChartRing_algHom_ext X.C₁ a
      · intro f hf
        have hfK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_localRing X.C₁ hf
        let F : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨f, GenericShiftDynamics.le_adjoinTuple_gaussVariables Z hfK⟩
        let z : S := ⟨ϑ F, hϑS F hf⟩
        rw [hid.1 F f z hf rfl rfl, hP₀.1 F f z hf rfl rfl]
      · intro i f hf
        rw [hP₀a i f hf, hΘ]
        show X.mΘ true (specializedParam Z j c (identityPoint Z)) (identityPoint Z).1 f = a i
        rw [(X.moves_apply_coordinate_eq _ h1 i f hf).1 true _ ((hsmall _).1 hlc)]
        exact hf
    · funext i
      rw [hΘ]
      exact (hP₀.2.2 i ⟨parameterAndGaussVariables Z i, hvS i⟩ rfl).symm
  have hcl : D.Close (D.Θ (shiftedParam Z j c) P₀) (D.Θ (baseParam Y) (identityPoint Z)) := by
    have := D.close_add _ hlc _ hcpr _ h3
    rwa [heq, show specializedParam Z j c (identityPoint Z) + shiftedParam Z j c = baseParam Y by simp [shiftedParam]] at this
  have hQ : D.E1 (D.Θ (baseParam Y) (identityPoint Z)) := D.gen_E1 _ _ hE hG
  have hbb := D.b1_ball _ _ _ hQ (D.b1_equiv.refl _) (D.close_symm _ _ hcl)
  have hb' : D.b1 (D.Θ (baseParam Y) (identityPoint Z)) Q'' := D.b1_equiv.trans hbb hb
  have hQ6 : Q'' ∈ D.Lev 6 := D.b1_lev _ _ hQ hb'
  rw [hLev] at hQ6
  refine ⟨X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ hQ6.1))),
    X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (BallPointLevels.mem_pointLevel_six_of_isRestrictionOfPoint hR2)))),
    (hsmall _).1 hcpr, ?_⟩
  funext i
  exact hP₀.2.2 i ⟨parameterAndGaussVariables Z i, hvS i⟩ rfl

end
end Desingularization.SemistableReduction.EquivariantActions.GaussBallOntoCharts
