import Desingularization.LogResolution.LiftedPoints.LiftedPointThetaMap
import Desingularization.LogResolution.LiftedPoints.ExtendedPointLetterMove
import Desingularization.LogResolution.LiftedPoints.PointLevelRadius
import Desingularization.LogResolution.HahnFieldEmbeddings.NearAdmissibleLocalization
import Desingularization.LogResolution.HahnFieldEmbeddings.MonomialUnitFactorization
import Desingularization.LogResolution.LiftedPoints.SecondChartRestriction
import Desingularization.LogResolution.StableChartRefinement.GaussBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.ArrowParameterNormBounds
import Desingularization.LogResolution.HahnFieldEmbeddings.ThirdChart
import Desingularization.LogResolution.HahnFieldEmbeddings.ShiftedParameterGaussVariable
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ShiftedDynamicsSurjectivity
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne Desingularization.LogResolution.AdditiveWords.NormOneApply

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
open Desingularization.LogResolution.AdditiveWords.NearAdmissibleLocalization Desingularization.LogResolution.AdditiveWords.MonomialUnitDecomposition Desingularization.LogResolution.AdditiveWords.ThirdChartMembership Desingularization.LogResolution.AdditiveWords.ShiftedParameterNorm

theorem shiftedDynamicsSurjects_of_henselianCommutesWithPoint (hSp : MemHenselizationIsPresented k Ω) (hGH : ExistsRingHomOfPresentedFunctions k Ω) (hId : ArrowTargetMemInverseDomain (X := X) (Y := Y))
    (hGzA : HenselianCommutesWithPoint (X := X) (Y := Y)) (hG : IsGaussTuple (normValuation Ω) K.val a 1) : ShiftedDynamicsSurjects (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hC
  have hC' := hC
  obtain ⟨hLev, hΘ, -, -, -, -, -, hb1, -, -, hB, hCS, hAC, hAk, hIF, ⟨g, hg⟩, -, hGQd, hH₀⟩ := hC'
  haveI := hCS; haveI := hAC; haveI := hAk
  obtain ⟨hGaussAdjoin, hGQ, -⟩ := gaussTuplesOfAdjunctions Z hG
  obtain ⟨E⟩ := nonempty_invariantHenselization hB Z g hg
  have hvR : ∀ i, allGaussVars Z i ∈ Z.R₁.R := variables_mem_centerRing Z hIF
  obtain ⟨A₂, hA₂, hA₂R⟩ := X.secondChart_isCenterOfFiniteType
  obtain ⟨G₂, hG₂⟩ := hA₂.exists_finset_eq_adjoin_union
  replace hG₂ := hG₂.symm
  have hA₂K : ∀ γ ∈ A₂, γ ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := mem_adjoinTuple_of_isAffineModel Z hA₂
  have hA₂C : ∀ γ ∈ A₂, γ ∈ X.C₃.R := mem_thirdChart_of_mem_of_centerRing_eq hA₂R
  choose fx ex mx εx hx2 using fun i => exists_extendedPoint_eq_mul_monomial_symm_eq_mul_unit Z hg E i
  choose wv hwS hw1 hwx using movesBoundaryByUnits_symm_of_isCompatibleAutomorphism hg E
  let Hfin : Finset Ω := G₂.image (extendedPointFun Z) ∪ H₀.image (fun h => Z.Qb h) ∪ Finset.univ.image (allGaussVars Z) ∪
    Finset.univ.image Z.R₁.x ∪ Finset.univ.image (fun i => Z.Qb (fx i))
  let Hs : Set Ω := (Hfin : Set Ω) ∪ {h | ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R ∧ Z.Qb f = h}
  let Zs : Finset Ω := Hfin.image g.symm ∪ Finset.univ.image wv ∪ Finset.univ.image εx
  have hHfR : ∀ h ∈ Hfin, h ∈ Z.R₁.R := by
    intro h hh
    simp only [Hfin, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with (((⟨γ, hγ, rfl⟩ | ⟨h₀, hh₀, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨i, rfl⟩
    · have hγA : γ ∈ A₂ := hG₂ ▸ Algebra.subset_adjoin (Or.inr hγ)
      rw [show extendedPointFun Z γ = Z.Qb ⟨γ, hA₂K γ hγA⟩ from extendedPointFun_eq_extendedPoint Z ⟨γ, hA₂K γ hγA⟩]
      exact (Z.above ⟨γ, hA₂K γ hγA⟩ (hA₂C γ hγA)).1
    · have : Z.Qb h₀ ∈ (Z.R₁.R : Set Ω) := by
        rw [hH₀]; exact le_centerSubalgebra _ (Algebra.subset_adjoin ⟨h₀, Or.inr hh₀, rfl⟩)
      exact this
    · exact hvR i
    · exact (Z.R₁.x_mem j).1
    · obtain ⟨hfx, -⟩ := hx2 i
      exact (Z.above (fx i) (by rw [hfx]; exact GaussStableDynamics.centerRing_secondChart_le_thirdChart X (X.C₂.x_mem i).1)).1
  have hZs : ∀ z ∈ Zs, z ∈ localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)) := by
    intro z hz
    simp only [Zs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with (⟨h, hh, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩
    · rw [← E.hS]
      exact E.gS' _ (E.adjoin_le (centerRing_chart_le_centerSubalgebraAdjoin Z (hHfR h hh)))
    · rw [← E.hS]; exact hwS j
    · exact (hx2 i).2.2.2.2.1
  obtain ⟨Dq, hDq, hsp⟩ := exists_finset_isPresentedFunctionWithResidue hSp Z Zs hZs
  obtain ⟨H1, hH1⟩ := hId Z j hj D H₀ hC Dq (fun q hq => ⟨(hDq q hq).1, (hDq q hq).2⟩)
  obtain ⟨H2, hH2⟩ := hGzA Z j hj D H₀ hC
  obtain ⟨H3, hH3⟩ := exists_finset_mem_centerSubalgebra_adjoin hB Z hj H₀ hH₀ hvR
  refine ⟨H1 ∪ H2 ∪ H3, fun c ϑ C' S hGd hn => ?_⟩
  intro hϑS P₀ hP₀ hR2₀ hP₀a Q'' hb
  have hn1 : ∀ h ∈ H1, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hn h (by simp [hh])
  have hn2 : ∀ h ∈ H2, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hn h (by simp [hh])
  have hn3 : ∀ h ∈ H3, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hn h (by simp [hh])
  obtain ⟨hTh, hCR, hpsi, -, hvlh, -, -, hS⟩ := id hGd
  have hvS : ∀ i, allGaussVars Z i ∈ S := fun i => by rw [← SetLike.mem_coe, hS]; exact hvlh i
  obtain ⟨hϑc, hvc⟩ := hH3 c ϑ hTh hn3
  have hϑR : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ C'.R := fun f hf => by
    have : ϑ f ∈ (C'.R : Set Ω) := by rw [hCR.1]; exact hϑc f hf
    exact this
  have hvC : ∀ i, allGaussVars Z i ∈ C'.R := fun i => by
    have : allGaussVars Z i ∈ (C'.R : Set Ω) := by rw [hCR.1]; exact hvc i
    exact this
  have hid := hH2 c ϑ C' S hGd hn2 hϑS (identityPoint Z) S.val (isInUnitBall_val C' S) (fun f z h => h)
    (fun i f hf => by simp [identityPoint, hf]) (fun i z hz => hz.symm) (Desingularization.LogResolution.AdditiveWords.SecondChartRestriction.isRestrictionSecondChart_val_firstChart hG)
  obtain ⟨hQL, hL2₀, hc', hP₀2⟩ := mem_pointLevel_two_and_shiftedParameter_le_radius Z hj D H₀ hC c ϑ S hϑS hvS hid P₀ hP₀ hR2₀ hP₀a Q'' hb
  rw [hb1] at hb
  rcases hb with he | ⟨π₁, π₁', hπ₁, ho₁D, ho₁', hUnitBall⟩
  · exact ⟨S.val, isInUnitBall_val C' S, P₀, hP₀, hR2₀, he⟩
  have hπ₁' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁' := GaussStableDynamics.isCentredPoint_of_isInUnitBallOf hπ₁ hUnitBall
  have ho₁ : LiesOver Z π₁ (thetaMap Z true (shiftedParameter Z j c) P₀) := hΘ ▸ ho₁D
  have hL1₀ : P₀.1 ∈ X.Lev 1 := X.lev_anti _ hL2₀
  have hπ₁a : ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = a i → π₁ f = a i := fun i f hf => by
    rw [← ho₁.1.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ f rfl hf]
    show X.mΘ true (shiftedParameter Z j c) P₀.1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ = a i
    rw [(X.moves_apply_eq_of_mem_pointLevel_one _ hL1₀ i _ rfl).1 true _ hc']
    exact hP₀a i _ rfl
  have hu : Y.u ∈ centerSubalgebraSupAdjoin Z.R₁ a := centerRing_chart_le_centerSubalgebraAdjoin Z (hvR 0)
  have hπ₁u : π₁ ⟨Y.u, hu⟩ = Y.u := by
    rw [ho₁.2 0 ⟨Y.u, hu⟩ rfl]
    show P₀.2 0 = Y.u
    rw [hP₀2]; rfl
  have hQu : π₁' ⟨Y.u, hu⟩ = Q''.2 0 := ho₁'.2 0 ⟨Y.u, hu⟩ rfl
  obtain ⟨hv1, hvd⟩ := norm_le_one_and_norm_sub_arrowParameterValues_lt_one Z j c π₁ π₁' hπ₁ hπ₁' hUnitBall hπ₁a hu hπ₁u (Q''.2 0) hQu
    (Desingularization.LogResolution.AdditiveWords.ArrowParameterNorms.norm_arrowParameterValues_constantsAtRatio_le_one hB hG Z hj c) _ rfl
  have hIdσ := fun σ hσR hσd => hH1 c ϑ C' S hGd hn1 hϑS P₀ hP₀ hR2₀ hP₀a π₁ hπ₁ ho₁D (chartSupAdjoinParams Z) σ rfl hσR hσd
  obtain ⟨A, ψ₀, ψ, hA1, hIC, hAR, hRA, hdA, hAdm₀, hAdm, hcl, hψ₀R, hψR, hψ₀d, hψd, hrepZ⟩ :=
    exists_localization_with_near_admissible_points hB Z (constantsAtRatio Z j c) π₁ π₁' hπ₁ hπ₁' hUnitBall (Desingularization.LogResolution.AdditiveWords.ArrowParameterNorms.norm_arrowParameterValues_constantsAtRatio_le_one hB hG Z hj c) _ hv1 hvd hvR Dq Zs hIdσ hsp
  have hvA : ∀ i, allGaussVars Z i ∈ A := fun i => hRA (hvR i)
  have hψ₀c : ∀ i (f : A), (f : Ω) = Y.c i → ψ₀ f = Y.s' i - constantsAtRatio Z j c i := fun i f hf => by
    rw [hψ₀d (Fin.natAdd N i) f (by rw [Fin.append_right]; exact hf)]
    simp [arrowParameterValues, Fin.append_right]
  have hψc : ∀ i (f : A), (f : Ω) = Y.c i → ψ f = shiftedParameter Z j c i * ψ ⟨allGaussVars Z 0, hvA 0⟩ := fun i f hf => by
    rw [hψd (Fin.natAdd N i) f (by rw [Fin.append_right]; exact hf),
      hψR ⟨allGaussVars Z 0, hvA 0⟩ ⟨Y.u, hu⟩ rfl (hvR 0), hQu]
    simp [Fin.append_right]
  have hHsR : Hs ⊆ Z.R₁.R := by
    rintro h (hh | ⟨f, hf, rfl⟩)
    · exact hHfR h hh
    · exact (Z.above f (GaussStableDynamics.centerRing_secondChart_le_thirdChart X (GaussStableDynamics.centerRing_firstChart_le_secondChart X hf))).1
  have hHs1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → Z.Qb f ∈ Hs :=
    fun f hf => Or.inr ⟨f, hf, rfl⟩
  have hHsv : ∀ i, allGaussVars Z i ∈ Hs := fun i => Or.inl (by simp [Hfin])
  have hHsx : ∀ j, Z.R₁.x j ∈ Hs := fun j => Or.inl (by simp [Hfin])
  have hZrep : ∀ z ∈ Zs, ∃ (F : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
      IsPresentedFunctionWithResidue (groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ⟨z₀, hz₀⟩ ∧ F (A.val : A →+* Ω) = z ∧ ‖z - z₀‖ < 1 ∧
        (‖z₀‖ = 1 → z₀⁻¹ ∈ A) := hrepZ
  have hrep : ∀ h ∈ Hs, ∃ F, PushedBall.IsPresentedFunction (groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g.symm h := by
    rintro h (hh | ⟨f, hf, rfl⟩)
    · obtain ⟨F, z₀, hz₀, hF, hFv, -⟩ := hZrep (g.symm h)
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh)))
      exact ⟨F, ⟨_, hF⟩, hFv⟩
    · exact Desingularization.LogResolution.AdditiveWords.ArrowParameterNorms.exists_isPresentedFunction_symm_extendedPoint Z hg hAR f hf
  have hw : ∀ j, ∃ (W : (A →+* Ω) → Ω) (w z₀ : Ω) (hz₀ : z₀ ∈ A),
      IsPresentedFunctionWithResidue (groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) W ⟨z₀, hz₀⟩ ∧
      W (A.val : A →+* Ω) = w ∧ g.symm (Z.R₁.x j) = Z.R₁.x j * w ∧ ‖w - z₀‖ < 1 ∧ ‖w‖ = 1 ∧
        z₀⁻¹ ∈ A := by
    intro j
    obtain ⟨W, z₀, hz₀, hW, hWv, hlt, hinv⟩ := hZrep (wv j) (by simp [Zs])
    have h1 : ‖z₀‖ = 1 := by
      have := MapAdjoinPoint.norm_eq_one_of_norm_sub_lt_one (hw1 j) (show ‖z₀ - wv j‖ < 1 by rw [norm_sub_rev]; exact hlt)
      exact this
    exact ⟨W, wv j, z₀, hz₀, hW, hWv, hwx j, hlt, hw1 j, hinv h1⟩
  have hε : ∀ i, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (e : Ω) (m : Fin Z.R₁.r → ℤ) (W : (A →+* Ω) → Ω)
      (ε z₀ : Ω) (hz₀ : z₀ ∈ A), (f : Ω) = X.C₂.x i ∧ e ∈ Z.R₁.R ∧ ‖e‖ = 1 ∧
      Z.Qb f = e * ∏ j, Z.R₁.x j ^ m j ∧
      Z.Qb f ∈ Hs ∧ IsPresentedFunctionWithResidue (groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) W ⟨z₀, hz₀⟩ ∧ W (A.val : A →+* Ω) = ε ∧
      g.symm (Z.Qb f) = Z.Qb f * ε ∧
      ‖ε - z₀‖ < 1 ∧ ‖ε‖ = 1 ∧ z₀⁻¹ ∈ A := by
    intro i
    obtain ⟨hfx, hex, hex1, hQbf, -, hε1, hgε⟩ := hx2 i
    obtain ⟨W, z₀, hz₀, hW, hWv, hlt, hinv⟩ := hZrep (εx i) (by simp [Zs])
    have h1 : ‖z₀‖ = 1 := MapAdjoinPoint.norm_eq_one_of_norm_sub_lt_one hε1 (by rw [norm_sub_rev]; exact hlt)
    exact ⟨fx i, ex i, mx i, W, εx i, z₀, hz₀, hfx, hex, hex1, hQbf, Or.inl (by simp [Hfin]), hW, hWv,
      hgε, hlt, hε1, hinv h1⟩
  obtain ⟨Γ, hΓ1, hΓϑ, ⟨hκs, hΓU⟩, hΓ1R, hΓx, hΓx2, hΓv⟩ := exists_algHom_adjoin_eq_letterMove hB hGH Z hGaussAdjoin hGQ hg j c ϑ hTh C'
    hpsi S hϑS hvS P₀ hP₀
    hL2₀ Q'' π₁ π₁' hπ₁ hπ₁' ho₁ ho₁' hUnitBall hc' hA1 hIC hAR hvR hvA hRA ψ₀ ψ hAdm₀ hAdm hcl hψ₀R hψR
    hψ₀c hψc Hs hHsR hHs1 hHsv hHsx hrep hw hε
  have hQa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖Q''.1 f - a i‖ < 1 := fun i f hf => by
    calc ‖Q''.1 f - a i‖ = ‖π₁' ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ - π₁ ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩‖ := by
          rw [ho₁'.1.2 i f ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ hf rfl, hπ₁a i ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ rfl]
      _ < 1 := LocalHenselizationNorms.norm_sub_lt_one_of_isInUnitBallOf hUnitBall _
  have hH₀s : ∀ h ∈ H₀, Z.Qb h ∈ Hs := fun h hh =>
    Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh)))))
  have hA₁C : ∀ y ∈ Z.A₁, y ∈ X.C₁.R := fun y hy => by
    have : y ∈ centerLocalization (normValuation Ω) Z.A₁ := le_centerSubalgebra Z.A₁ hy
    rw [← Z.hA₁.2] at this; exact this
  have hA₁s : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Algebra.adjoin k Hs :=
    fun f hf => Algebra.subset_adjoin (hHs1 f (hA₁C _ hf))
  have hA₂s : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ A₂ → Z.Qb f ∈ Algebra.adjoin k Hs := fun f hf => by
    refine extendedPoint_mem_of_mem_adjoin Z ((κg : Set Ω) ∪ (G₂ : Set Ω))
      (fun γ hγ => hA₂K γ (hG₂ ▸ Algebra.subset_adjoin hγ)) f (hG₂ ▸ hf) _ ?_
    rintro γ (hγ | hγ)
    · have hF := hA₂K γ (hA₂.ground_subset γ hγ)
      rw [show extendedPointFun Z γ = Z.Qb ⟨γ, hF⟩ from extendedPointFun_eq_extendedPoint Z ⟨γ, hF⟩]
      exact Algebra.subset_adjoin (hHs1 ⟨γ, hF⟩ (mem_centerRing_of_isCenterOfFiniteType X.G₁ _ hγ))
    exact Algebra.subset_adjoin (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hγ))))))
  obtain ⟨π, hπ, P, hP, hPR, hPe⟩ := exists_isLiftedPoint_thetaMap_eq hB hG Z j c ϑ hTh C' S hS H₀ hCR hϑR hvC P₀ hP₀ hR2₀
    hP₀a Q'' hQL hc'
    hQa A₂ hA₂ hA₂R Hs hH₀s hHsv hA₁s hA₂s Γ hΓ1 hΓϑ hκs hΓU hΓ1R hΓx hΓx2 hΓv
  exact ⟨π, hπ, P, hP, hPR, by rw [hΘ]; exact hPe⟩

end
end Desingularization.LogResolution.AdditiveWords.ShiftedDynamicsSurjectivity
