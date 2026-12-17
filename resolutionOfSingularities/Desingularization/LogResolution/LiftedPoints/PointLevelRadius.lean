import Desingularization.LogResolution.LiftedPoints.NormZpowEstimates
import Desingularization.LogResolution.StableChartRefinement.HenselianFunctionsIntoSubalgebra
import Desingularization.LogResolution.HahnFieldEmbeddings.CenteredPointTranslate
import Desingularization.LogResolution.StableChartRefinement.ExtendedPoint
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ShiftedDynamicsSurjectivity
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne Desingularization.LogResolution.AdditiveWords.NormOneApply

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_finset_mem_centerSubalgebra_adjoin [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))))
    (hvR : ∀ i, allGaussVars Z i ∈ Z.R₁.R) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω),
      IsSpecialisationAt Z j c ϑ → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
      (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R →
        ϑ f ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)))) ∧
      ∀ i, allGaussVars Z i ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) := by
  classical
  obtain ⟨H1, hH1⟩ := CenterMembership.exists_finset_map_mem_center Z H₀ hH₀
  have keyv : ∀ i : Fin (Z.m + 1), ∃ g' h' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, g' ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀) ∧
      h' ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀) ∧ ‖Z.Qb h'‖ = 1 ∧
      (⟨allGaussVars Z i, UnitBallMoves.variables_mem_adjoinTuple Z i⟩ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) * h' = g' := by
    intro i
    have hc : Z.Qb ⟨allGaussVars Z i, UnitBallMoves.variables_mem_adjoinTuple Z i⟩ ∈ centerLocalization (normValuation Ω)
        (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) := by
      rw [UnitBallMoves.extendedPoint_variables Z i _ rfl, ← hH₀]; exact hvR i
    obtain ⟨g, hg, h, hh, hw, he⟩ := hc
    have e : Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) =
        (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)).map Z.Qb := (AlgHom.map_adjoin _ _).symm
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
  set B := Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) with hBdef
  have eB : B = (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)).map ϑ := (AlgHom.map_adjoin _ _).symm
  have memB : ∀ y ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀), ϑ y ∈ B := fun y hy => by
    rw [eB]; exact ⟨y, hy, rfl⟩
  refine ⟨fun f hf => ?_, fun i => ?_⟩
  · have h1 : (f : Ω) ∈ centerLocalization (normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
    obtain ⟨g, hg, h, hh, hw, he⟩ := h1
    have hC1 : ∀ y ∈ Z.A₁, y ∈ X.C₁.R := fun y hy => by
      have : y ∈ centerLocalization (normValuation Ω) Z.A₁ := le_centerSubalgebra Z.A₁ hy
      rw [← Z.hA₁.2] at this; exact this
    let g' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨g, GaussStableDynamics.mem_adjoinTuple_of_mem_thirdChart Z (GaussStableDynamics.centerRing_secondChart_le_thirdChart X (GaussStableDynamics.centerRing_firstChart_le_secondChart X (hC1 g hg)))⟩
    let h' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨h, GaussStableDynamics.mem_adjoinTuple_of_mem_thirdChart Z (GaussStableDynamics.centerRing_secondChart_le_thirdChart X (GaussStableDynamics.centerRing_firstChart_le_secondChart X (hC1 h hh)))⟩
    have nh : ‖h‖ = 1 := by
      have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (show ‖h‖₊ = 1 from hw); simpa using h3
    have h0 : h ≠ 0 := fun h0 => by rw [h0, norm_zero] at nh; exact zero_ne_one nh
    have nth : ‖ϑ h'‖ = 1 := CenterMembership.norm_map_eq_one_of_norm_eq_one Z hj hB hT h' (hC1 h hh) nh
    have hrel : f * h' = g' := Subtype.ext (by
      show (f : Ω) * h = g
      rw [he, div_mul_cancel₀ _ h0])
    have ef : ϑ f = ϑ g' / ϑ h' := by
      have h0'' : ϑ h' ≠ 0 := fun e => by rw [e, norm_zero] at nth; exact zero_ne_one nth
      rw [eq_div_iff h0'', ← map_mul, hrel]
    rw [ef]; exact CenterMembership.div_mem_center_of_norm_eq_one (hgen g' hg) (hgen h' hh) nth
  · have hvϑ : ϑ ⟨allGaussVars Z i, UnitBallMoves.variables_mem_adjoinTuple Z i⟩ = allGaussVars Z i := hT.2 i _ rfl
    have hn2 : ‖ϑ (hv i)‖ = 1 :=
      (hn _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans (hnv i)
    have h0 : ϑ (hv i) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn2; exact zero_ne_one hn2
    refine ⟨ϑ (gv i), memB _ (hgv i), ϑ (hv i), memB _ (hhv i), ?_, ?_⟩
    · have : ‖ϑ (hv i)‖₊ = 1 := NNReal.eq (by simpa using hn2)
      exact this
    · rw [← hvϑ, eq_div_iff h0, ← map_mul, hrelv i]

theorem isInUnitBall_val {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω) :
    IsInUnitBall (normValuation Ω) S C'.x S.val := by
  refine ⟨⟨0, one_pos, fun f => ?_⟩, fun i f _ => ?_⟩
  · simp
  · simp only [Subalgebra.coe_val, sub_self, map_zero]
    exact (Valuation.pos_iff _).2 (C'.monomialCoords_ne_zero i)

theorem mem_pointLevel_two_and_shiftedParameter_le_radius (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hC : DynamicsHypotheses Z D H₀) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, allGaussVars Z i ∈ S)
    (hid : IsLiftedPoint Z ϑ S S.val (D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z)))
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (hR2 : SecondChartExtension.IsRestrictionSecondChart X P₀.1)
    (hP₀a : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₀.1 f = a i)
    (Q'' : Point Z) (hb : D.b1 (D.Θ (shiftedParameter Z j c) P₀) Q'') :
    Q''.1 ∈ X.Lev 2 ∧ P₀.1 ∈ X.Lev 2 ∧ (∀ i, ‖shiftedParameter Z j c i‖₊ ≤ X.ρ) ∧ P₀.2 = allGaussVars Z := by
  obtain ⟨hLev, hΘ, -, -, hE0, hE1, hGen, hb1, hsmall, -, hB, -⟩ := hC
  have hE : D.E0 (identityPoint Z) := hE0 ▸ UnitBallMoves.isConjugateOfIdentity_identityPoint Z
  have hG : D.Gen (identityPoint Z) (baseParameter Y) := hGen ▸ StableToricRefinement.isGenericAtIdentity Z
  have h6 : identityPoint Z ∈ D.Lev 6 := D.E0_lev _ hE
  have h3 : identityPoint Z ∈ D.Lev 3 := D.lev_anti _ (D.lev_anti _ (D.lev_anti _ h6))
  have h1 : (identityPoint Z).1 ∈ X.Lev 1 := by
    have h1' : identityPoint Z ∈ D.Lev 1 := D.lev_anti _ (D.lev_anti _ h3)
    rw [hLev] at h1'; exact h1'.1
  have hlc : specializedParameter Z j c (identityPoint Z) ∈ D.small := (hsmall _).2 (SpecializedParameterRadius.nnnorm_specializedParameter_le_radius hB Z hj c)
  have hs0 : baseParameter Y ∈ D.small := D.gen_small _ _ hG
  have hcpr : shiftedParameter Z j c ∈ D.small := D.small.sub_mem hs0 hlc
  have heq : D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z) = P₀ := by
    apply Prod.ext
    · apply StableToricRefinement.FamilyEquivariance.centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a
      · intro f hf
        have hfK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hf
        let F : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨f, GaussStableDynamics.le_adjoinTuple_gaussVariable_gaussVars Z hfK⟩
        let z : S := ⟨ϑ F, hϑS F hf⟩
        rw [hid.1 F f z hf rfl rfl, hP₀.1 F f z hf rfl rfl]
      · intro i f hf
        rw [hP₀a i f hf, hΘ]
        show X.mΘ true (specializedParameter Z j c (identityPoint Z)) (identityPoint Z).1 f = a i
        rw [(X.moves_apply_eq_of_mem_pointLevel_one _ h1 i f hf).1 true _ ((hsmall _).1 hlc)]
        exact hf
    · funext i
      rw [hΘ]
      exact (hP₀.2.2 i ⟨allGaussVars Z i, hvS i⟩ rfl).symm
  have hcl : D.Close (D.Θ (shiftedParameter Z j c) P₀) (D.Θ (baseParameter Y) (identityPoint Z)) := by
    have := D.close_add _ hlc _ hcpr _ h3
    rwa [heq, show specializedParameter Z j c (identityPoint Z) + shiftedParameter Z j c = baseParameter Y by simp [shiftedParameter]] at this
  have hQ : D.E1 (D.Θ (baseParameter Y) (identityPoint Z)) := D.gen_E1 _ _ hE hG
  have hbb := D.b1_ball _ _ _ hQ (D.b1_equiv.refl _) (D.close_symm _ _ hcl)
  have hb' : D.b1 (D.Θ (baseParameter Y) (identityPoint Z)) Q'' := D.b1_equiv.trans hbb hb
  have hQ6 : Q'' ∈ D.Lev 6 := D.b1_lev _ _ hQ hb'
  rw [hLev] at hQ6
  refine ⟨X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ hQ6.1))),
    X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (SecondChartExtension.mem_pointLevel_six_of_isRestrictionSecondChart hR2)))),
    (hsmall _).1 hcpr, ?_⟩
  funext i
  exact hP₀.2.2 i ⟨allGaussVars Z i, hvS i⟩ rfl

end
end Desingularization.LogResolution.AdditiveWords.ShiftedDynamicsSurjectivity
