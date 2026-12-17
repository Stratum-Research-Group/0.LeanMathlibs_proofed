import Desingularization.LogResolution.HahnFieldEmbeddings.LiftedPointSameBall
import Desingularization.LogResolution.HahnFieldEmbeddings.CenteredPointTranslate
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinNorms
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.CenterLocalization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem norm_shiftedParameter_mul_sub_lt_one (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (hB : IsLargeHahnField k Ω) (c : Fin X.e → Polynomial k) {πu : Ω} (hu : ‖πu - Y.u‖ < ‖Y.u‖) (i : Fin X.e) :
    ‖shiftedParameter Z j c i * πu - (Y.s' i - constantsAtRatio Z j c i)‖ < 1 := by
  rw [shiftedParameter_eq]
  have hu0 := gaussVariable_ne_zero Y
  have e : (Y.s' i - constantsAtRatio Z j c i) / Y.u * πu - (Y.s' i - constantsAtRatio Z j c i) =
      (Y.s' i - constantsAtRatio Z j c i) * ((πu - Y.u) / Y.u) := by
    field_simp
  have hc : ‖constantsAtRatio Z j c i‖ ≤ 1 := norm_constantsAtRatio_le_one (fun c hc => hB.triv c hc) Z hj c i
  have h1 : ‖Y.s' i - constantsAtRatio Z j c i‖ ≤ 1 := by
    have h3 := IsUltrametricDist.norm_add_le_max (Y.s' i) (-(constantsAtRatio Z j c i))
    rw [← sub_eq_add_neg, norm_neg] at h3
    exact h3.trans (max_le (norm_scaledParams_eq_one Y i).le hc)
  have h2 : ‖(πu - Y.u) / Y.u‖ < 1 := by
    rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hu0)).2 hu
  rw [e, norm_mul]
  calc ‖Y.s' i - constantsAtRatio Z j c i‖ * ‖(πu - Y.u) / Y.u‖ ≤ 1 * ‖(πu - Y.u) / Y.u‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact h2

theorem isCentredPoint_secondChart_val (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (centerSubalgebraSupAdjoin X.C₂ a).val := by
  refine ⟨fun f => ⟨?_, fun h => ?_⟩, fun i f hf => ?_⟩
  · exact SecondChartExtension.norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hGK f
  · rw [Subalgebra.coe_val]; exact h
  · rw [Subalgebra.coe_val, hf]

theorem val_comp_inclusion_centerSubalgebraAdjoin : (centerSubalgebraSupAdjoin X.C₂ a).val.comp (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X)) = (centerSubalgebraSupAdjoin X.C₁ a).val := by
  ext f
  rw [AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val, Subalgebra.coe_inclusion]

theorem isRestrictionSecondChart_firstChart_val (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : SecondChartExtension.IsRestrictionSecondChart X (centerSubalgebraSupAdjoin X.C₁ a).val :=
  ⟨SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X, (centerSubalgebraSupAdjoin X.C₂ a).val, isCentredPoint_secondChart_val hGK, val_comp_inclusion_centerSubalgebraAdjoin⟩

theorem extendedPoint_mem_chart_centerRing_of_mem (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)}
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))))
    {h : adjoinTuple (adjoinTuple K ![Y.u]) Z.b} (hh : h ∈ H₀) : Z.Qb h ∈ Z.R₁.R := by
  rw [← SetLike.mem_coe, hH₀]
  exact ⟨Z.Qb h, Algebra.subset_adjoin ⟨h, Or.inr hh, rfl⟩, 1, one_mem _, by simp, by simp⟩

theorem shiftedDynamicsMapsInto_of_henselianCommutesWithPoint (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (hSp : MemHenselizationIsPresented k Ω) (hGH : ExistsRingHomOfPresentedFunctions k Ω)
    (hEnv : IdentityPrinciple.ExistsAdmissibleLocalSubalgebra (X := X) (Y := Y)) (hGzA : HenselianCommutesWithPoint (X := X) (Y := Y)) : ShiftedDynamicsMapsInto (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hC
  have hC' := hC
  obtain ⟨-, hΘ, -, -, -, -, -, hb1, -, -, hB, hCS, hAC, hAK, -, ⟨g, hg⟩, -, hGQd, hH₀⟩ := hC'
  haveI := hCS; haveI := hAC; haveI := hAK
  have hRd1 : ∀ f ∈ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c), ‖f‖ ≤ 1 := fun f hf =>
    SecondChartExtension.norm_le_one_of_mem_centerSubalgebraAdjoin Z.R₁ hGQd ⟨f, hf⟩
  let T : Finset Ω := H₀.image (fun f => Z.Qb f) ∪ Finset.univ.image Z.R₁.x
  have hTR : ∀ t ∈ T, t ∈ Z.R₁.R := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      exact extendedPoint_mem_chart_centerRing_of_mem Z hH₀ hf
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact (Z.R₁.x_mem j).1
  let W : Finset Ω := T.image g ∪ Finset.univ.image (fun j => g (Z.R₁.x j) / Z.R₁.x j)
  have hWl : ∀ z ∈ W, z ∈ localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)) := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact (hg.2.2.2.1 t (hTR t ht)).1
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact hg.2.2.2.2 j
  have hsp : ∀ z : Ω, ∃ (U : Finset Ω) (z₀ : Ω), z ∈ W → (z₀ ∈ U ∧
      (↑U : Set Ω) ⊆ centerLocalization (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)) ∧ ‖z - z₀‖ < 1 ∧
      ∀ (A : Subalgebra k Ω) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), (∀ c ∈ Y.pushedGround, c ∈ A) → PushedBall.IsFFiniteSubfield Y.pushedGround →
        (∀ f ∈ A, ‖f‖ ≤ 1) → (∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A) →
        ∃ F : (A →+* Ω) → Ω, IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ⟨z₀, hz⟩ ∧ F (A.val : A →+* Ω) = z) := by
    intro z
    by_cases hz : z ∈ W
    · obtain ⟨U, z₀, h1, h2, h3, h4⟩ := hSp Y.pushedGround _ hRd1 z (hWl z hz)
      exact ⟨U, z₀, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hz⟩
  choose Uf zf hUf using hsp
  obtain ⟨A₂, hA₂aff, hA₂⟩ := X.secondChart_isCenterOfFiniteType
  obtain ⟨G₂, hG₂⟩ := hA₂aff.1.2.2
  obtain ⟨S₁, hS₁⟩ := Z.hA₁.1.1.2.2
  have hG₁ : Algebra.adjoin k ((κg : Set Ω) ∪ ↑S₁) = Z.A₁ := hS₁.symm
  let U : Finset Ω := W.biUnion Uf ∪ Finset.univ.image (allGaussVars Z) ∪ G₂.image (extendedPointFun Z) ∪ {secondChartRingHom Y X.ν₂ / Y.u} ∪
    Finset.univ.image Z.R₁.x
  have hG₂C : ∀ x ∈ G₂, x ∈ X.C₂.R := by
    intro x hx
    show x ∈ (X.C₂.R : Set Ω); rw [hA₂]
    exact ⟨x, hG₂ ▸ Algebra.subset_adjoin (Or.inr hx), 1, one_mem _, by simp, by simp⟩
  have hU : (↑U : Set Ω) ⊆ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) := by
    intro x hx
    simp only [U, Finset.coe_union, Finset.coe_biUnion, Finset.coe_image, Finset.coe_singleton,
      Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff, Finset.mem_coe] at hx
    rcases hx with ((((⟨t, ht, hx⟩ | ⟨i, -, rfl⟩) | ⟨y, hy, rfl⟩) | rfl) | ⟨j, -, rfl⟩)
    · exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.centerLocalization_centerSubalgebra_subset _ ((hUf t ht).2.1 hx)
    · exact centerSubalgebraAdjoin_le_append Z (variables_mem_centerSubalgebraAdjoin Z i)
    · rw [extendedPointFun_eq Z (mem_adjoinTuple_of_mem_secondChart Z _ (hG₂C y hy))]
      exact chart_centerRing_le_centerSubalgebraAdjoin Z (extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X (hG₂C y hy)))
    · exact chart_centerRing_le_centerSubalgebraAdjoin Z (secondChartRingHom_secondScale_div_mem_chart Z)
    · exact chart_centerRing_le_centerSubalgebraAdjoin Z (Z.R₁.x_mem j).1
  obtain ⟨H1, hH1⟩ := hEnv Z j hj D H₀ hC U hU
  obtain ⟨H2, hH2⟩ := hGzA Z j hj D H₀ hC
  obtain ⟨H3, hH3⟩ := genericSpecialization_norm_sub_gaussVariable_lt Z j D H₀ hC
  obtain ⟨H4, hH4⟩ := genericSpecialization_norm_monomialCoords Z j D H₀ hC
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4, fun c ϑ C' S hG hn => ?_⟩
  obtain ⟨A, ψ, hAle, hIC, hUA, hdA, -, hψU, hinv, hAdm, hψQb', hψd, hχex⟩ :=
    hH1 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  have A2 := hH2 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  have U3 := hH3 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  have X4 := hH4 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  intro hϑS π hπ P P₀ hP hP₀ hR2 hR2₀ hP₀a
  have hG' := hG
  obtain ⟨hTh, -, -, -, hvS', -, -, hS⟩ := hG'
  have hvS : ∀ i, allGaussVars Z i ∈ S := fun i => by rw [← SetLike.mem_coe, hS]; exact hvS' i
  have hRS : ∀ f ∈ C'.R, f ∈ S := fun f hf => by rw [← SetLike.mem_coe, hS]; exact StableToricRefinement.mem_localHenselization_of_mem _ _ (mem_centerRing_of_isCenterOfFiniteType hG.2.1.2.2.2) f hf
  have hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f :=
    fun f f' h => (hψQb' f f' h).1
  have hid : IsLiftedPoint Z ϑ S S.val (D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z)) :=
    A2 hϑS (identityPoint Z) S.val (IdentityBallPoint.isInUnitBall_val C' S) (fun f z h => by simpa [identityPoint] using h)
      (fun i f h => by simp [identityPoint, h]) (fun i z h => by simp [identityPoint, h]) (isRestrictionSecondChart_firstChart_val hGK)
  obtain ⟨π₁, hπ₁, ho₁⟩ := exists_isCentredPoint_liesOver_translate Z j hj D H₀ hC c ϑ S hϑS hvS hid P₀ hP₀ hR2₀ hP₀a
  rw [hΘ] at ho₁
  have hPu0 : P.2 0 = π ⟨allGaussVars Z 0, hvS 0⟩ := hP.2.2 0 _ rfl
  have hu : ‖P.2 0 - Y.u‖ < ‖Y.u‖ := by rw [hPu0]; exact U3 π hπ ⟨allGaussVars Z 0, hvS 0⟩ (variables_zero Z)
  let d' : Fin (N + X.e) → Ω := Fin.append (fun i => P.1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩)
    (fun i => shiftedParameter Z j c i * P.2 0)
  have hd' : ∀ i, ‖d' i - arrowParameterValues Y (constantsAtRatio Z j c) i‖ < 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [d', arrowParameterValues, Fin.append_left]
      exact hP.2.1 i _ rfl
    · simp only [d', arrowParameterValues, Fin.append_right]
      exact norm_shiftedParameter_mul_sub_lt_one Z hj hB c hu i
  obtain ⟨χ, hχψ, hχQb, hχd⟩ := hχex π hπ d' hd'
  have hχa : ∀ i (f' : A), (f' : Ω) = a i → χ f' = P.1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ := fun i f' hf' => by
    rw [hχd (Fin.castAdd X.e i) f' (by rw [Fin.append_left]; exact hf')]
    simp only [d', Fin.append_left]
  have hχc : ∀ i (f' : A), (f' : Ω) = Y.c i → χ f' = shiftedParameter Z j c i * P.2 0 := fun i f' hf' => by
    rw [hχd (Fin.natAdd N i) f' (by rw [Fin.append_right]; exact hf')]
    simp only [d', Fin.append_right]
  have hA1 : ∀ f ∈ A, ‖f‖ ≤ 1 := fun f hf => hRd1 f (hAle hf)
  have hUinv : ∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A := inv_mem_of_norm_eq_one_of_subset ψ (Finset.Subset.refl U) hUA hψU hinv
  have hvA : ∀ i, allGaussVars Z i ∈ A := fun i => hUA (by simp [U])
  have hxA : ∀ j, Z.R₁.x j ∈ A := fun j => hUA (by simp [U])
  have hnuA : secondChartRingHom Y X.ν₂ / Y.u ∈ A := hUA (by simp [U])
  have hR2₀' := hR2₀
  obtain ⟨h12₀, π₂₀, hπ₂₀, hπ₂₀P⟩ := hR2₀'
  have hR2' := hR2
  obtain ⟨h12', π₂', hπ₂', hπ₂'P⟩ := hR2'
  have hW : ∀ x ∈ A₂, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A := by
    refine exists_extendedPoint_mem_of_adjoin_eq Z hG₂.symm ?_
    rintro x (hx | hx)
    · exact ⟨⟨x, le_adjoinTuple_gaussVariable_gaussVars Z (X.mem_of_mem_ground x hx)⟩, rfl, hIC.1 _ ((UniformNearness.mem_groundField_iff_exists_extendedPoint Z).2 ⟨_, hx, rfl⟩)⟩
    exact ⟨⟨x, mem_adjoinTuple_of_mem_secondChart Z _ (hG₂C x hx)⟩, rfl,
      hUA (by
        rw [← extendedPointFun_eq Z (mem_adjoinTuple_of_mem_secondChart Z _ (hG₂C x hx))]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx)))))⟩
  have hAR : ContainsChartGenerators Y A := containsChartGenerators_of_isLiftedPoint Z ϑ S hϑS ψ hinv hψQb P₀ hP₀ π₂₀ hπ₂₀ hπ₂₀P hA₂ hW hnuA
    (fun i => by simpa using hdA (Fin.natAdd N i))
  have hWU : ∀ z (hz : z ∈ W), Uf z ⊆ U := fun z hz x hx => by
    simp only [U, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hz, hx⟩)))
  have hrepA : ∀ z (hz : z ∈ W), ∃ (hz₀ : zf z ∈ A) (F : (A →+* Ω) → Ω),
      IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ⟨zf z, hz₀⟩ ∧ F (A.val : A →+* Ω) = z := by
    intro z hz
    have hz₀ : zf z ∈ A := hUA (hWU z hz (hUf z hz).1)
    obtain ⟨F, hF⟩ := (hUf z hz).2.2.2 A (fun x hx => hUA (hWU z hz hx)) hz₀ hIC.1 hIC.2.1 hA1
      (inv_mem_of_norm_eq_one_of_subset ψ (hWU z hz) hUA hψU hinv)
    exact ⟨hz₀, F, hF⟩
  have hTrep : ∀ t ∈ (T : Set Ω), ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t := by
    intro t ht
    obtain ⟨hz, F, hF, e⟩ := hrepA (g t) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
    exact ⟨F, ⟨_, hF⟩, e⟩
  have hxj : ∀ j, ∃ (hx : Z.R₁.x j ∈ A) (w : Ω) (W' : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
      g (Z.R₁.x j) = Z.R₁.x j * w ∧ IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) W' ⟨z₀, hz₀⟩ ∧ W' (A.val : A →+* Ω) = w ∧ ‖w - z₀‖ < 1 ∧
      ‖w‖ = 1 ∧ z₀⁻¹ ∈ A ∧ ‖χ ⟨_, hx⟩ - ψ ⟨_, hx⟩‖ < ‖ψ ⟨_, hx⟩‖ := by
    intro j
    have hx0 : Z.R₁.x j ≠ 0 := Z.R₁.valIndep.1 j
    have hwW : g (Z.R₁.x j) / Z.R₁.x j ∈ W :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
    obtain ⟨hz₀, F, hF, hFv⟩ := hrepA _ hwW
    have hw1 : ‖g (Z.R₁.x j) / Z.R₁.x j‖ = 1 := by
      rw [norm_div, hg.1, div_self (norm_ne_zero_iff.2 hx0)]
    have hwz := (hUf _ hwW).2.2.1
    have hz1 : ‖zf (g (Z.R₁.x j) / Z.R₁.x j)‖ = 1 := by
      have := SecondChartExtension.norm_eq_of_norm_sub_lt (x := zf (g (Z.R₁.x j) / Z.R₁.x j)) (y := g (Z.R₁.x j) / Z.R₁.x j)
        (by rw [norm_sub_rev, hw1]; exact hwz)
      rwa [hw1] at this
    have hzi := hUinv _ (hWU _ hwW (hUf _ hwW).1) hz1
    obtain ⟨f, hf⟩ : ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb f = Z.R₁.x j :=
      AlgHom.mem_fieldRange.1 (MonomialElements.mem_of_mem_centerRing Z.R₁ (Z.R₁.x_mem j).1)
    obtain ⟨hψx, hϑC⟩ := hψQb' f ⟨_, hxA j⟩ hf.symm
    obtain ⟨-, -, hlt⟩ := X4 π hπ j f hf
    have hχx := hχQb f ⟨_, hxA j⟩ ⟨ϑ f, hRS _ hϑC⟩ hf.symm rfl
    refine ⟨hxA j, _, F, _, hz₀, by rw [mul_div_cancel₀ _ hx0], hF, hFv, hwz, hw1, hzi, ?_⟩
    rw [hχx, hψx]
    exact hlt _ rfl
  obtain ⟨π₁', ho', hsame⟩ := exists_liesOver_sameBall_of_isLiftedPoint hB hGH Z hj hg c ϑ hTh S hϑS hvS hA1 hIC hAR hvA hdA ψ hAdm hψQb hψd P₀ hP₀
    π₂₀ hπ₂₀ hπ₂₀P hP₀a π₁ hπ₁ ho₁ π P hP π₂' hπ₂' hπ₂'P χ hχψ hχQb hχa hχc hu H₀ hH₀ hG₁ Set.subset_union_left
    (fun t ht => hTR t ht) hTrep
    (fun h hh => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh))
    (fun j => Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
    hxj
  rw [hb1, hΘ]
  exact Or.inr ⟨π₁, π₁', hπ₁, ho₁, ho', hsame⟩

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
