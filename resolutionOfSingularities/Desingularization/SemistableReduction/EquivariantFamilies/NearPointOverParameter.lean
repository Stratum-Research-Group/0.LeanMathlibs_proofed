import Desingularization.SemistableReduction.EquivariantFamilies.GenericSpecialization
import Desingularization.SemistableReduction.EquivariantFamilies.FirstChartEqualityTransfer
import Desingularization.SemistableReduction.EquivariantFamilies.ProductChartRingAdjoin
import Desingularization.SemistableReduction.EquivariantFamilies.HenselianCompatibility
import Desingularization.SemistableReduction.StableCharts.GenericShiftOfHenselization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

variable {A : Subalgebra k Ω}

theorem letterMove_apply_eq_self_of_coe_eq (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (Q : productChartRing X.C₁ a →ₐ[k] Ω)
    (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂) (hπ₂P : π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart) = Q)
    (i : Fin N) (f : productChartRing X.C₁ a) (hf : (f : Ω) = a i) : X.mΘ true (shiftedParam Z j c) Q f = Q f :=
  (X.moves_apply_coordinate_eq _ (IdentityPoint.mem_pointLevel_one_of_isRestrictionOfPoint ⟨productChartRing_firstChart_le_secondChart, π₂, hπ₂, hπ₂P⟩) i f hf).1 true _ (nnnorm_shiftedParam_le_radius hB Z hj c)

theorem isAdmissible_of_near (χ ψ : A →ₐ[k] Ω) (hψ : Desingularization.HenselianFunctions.IsAdmissible (idealNormLtOne A) (ψ : A →+* Ω)) (h : ∀ f, ‖χ f - ψ f‖ < 1) :
    Desingularization.HenselianFunctions.IsAdmissible (idealNormLtOne A) (χ : A →+* Ω) := by
  refine MapsOntoGaussBall.isAdmissible_idealNormLtOne_of_norm_le_one A χ (fun f => ?_) (fun f hf => ?_)
  · exact BallPointLevels.norm_le_one_of_norm_sub_lt_one (hψ.1 f) (h f)
  · have h1 : ‖ψ f‖ < 1 := hψ.2 f (Ideal.subset_span hf)
    have e : χ f = (χ f - ψ f) + ψ f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h f) h1)

theorem exists_near_point_liesOver_actParameter [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (hGH : ExistsHomOfHenselianRepresentation k Ω)
    (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAut Z g)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecializationMap Z j c ϑ) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, parameterAndGaussVariables Z i ∈ S)
    (hA1 : ∀ f ∈ A, ‖f‖ ≤ 1) (hIC : IsIntegrallyClosed A) (hA : ContainsPushedGenerators Y A) (hvA : ∀ i, parameterAndGaussVariables Z i ∈ A)
    (hdA : ∀ i, Fin.append a Y.c i ∈ A) (ψ : A →ₐ[k] Ω) (hAdm : Desingularization.HenselianFunctions.IsAdmissible (idealNormLtOne A) (ψ : A →+* Ω))
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = parameterValues Y (polynomialConstants Z j c) i)
    (P₀ : Point Z) (hP₀ : IsPointOverComp Z ϑ S S.val P₀) (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart) = P₀.1)
    (hP₀a : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i)
    (π₁ : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (actParameter Z true (shiftedParam Z j c) P₀))
    (π : S →ₐ[k] Ω) (P : Point Z) (hP : IsPointOverComp Z ϑ S π P) (π₂' : productChartRing X.C₂ a →ₐ[k] Ω)
    (hπ₂' : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂') (hπ₂'P : π₂'.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart) = P.1)
    (χ : A →ₐ[k] Ω) (hχψ : ∀ f, ‖χ f - ψ f‖ < 1)
    (hχQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A) (z : S), (f' : Ω) = Z.Qb f → (z : Ω) = ϑ f → χ f' = π z)
    (hχa : ∀ i (f' : A), (f' : Ω) = a i → χ f' = P.1 ⟨a i, tuple_mem_productChartRing X.C₁ i⟩)
    (hχc : ∀ i (f' : A), (f' : Ω) = Y.c i → χ f' = shiftedParam Z j c i * P.2 0) (hPu : ‖P.2 0 - Y.u‖ < ‖Y.u‖)
    (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _))))
    {G₁ T : Set Ω} (hG₁ : Algebra.adjoin k G₁ = Z.A₁) (hT : T ⊆ Z.R₁.R)
    (hTrep : ∀ t ∈ T, ∃ F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F ∧ F (A.val : A →+* Ω) = g t)
    (hTH : ∀ h ∈ H₀, Z.Qb h ∈ T) (hTx : ∀ j, Z.R₁.x j ∈ T)
    (hxj : ∀ j, ∃ (hx : Z.R₁.x j ∈ A) (w : Ω) (W : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
      g (Z.R₁.x j) = Z.R₁.x j * w ∧ Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne A) W ⟨z₀, hz₀⟩ ∧ W (A.val : A →+* Ω) = w ∧ ‖w - z₀‖ < 1 ∧
      ‖w‖ = 1 ∧ z₀⁻¹ ∈ A ∧ ‖χ ⟨_, hx⟩ - ψ ⟨_, hx⟩‖ < ‖ψ ⟨_, hx⟩‖) :
    ∃ π₁' : productChartRing Z.R₁ a →ₐ[k] Ω, LiesOver Z π₁' (actParameter Z true (shiftedParam Z j c) P) ∧ InUnitBallOf Z.R₁.x π₁ π₁' := by
  classical
  have hrep := exists_isHenselianFunction_of_mem_generatorSet Z hg hA hvA hdA hG₁ hTrep
  have hAdmχ := isAdmissible_of_near χ ψ hAdm hχψ
  obtain ⟨Γ₀, hΓ₀⟩ := hGH A hA1 hIC g (generatorSet Z G₁ T) hrep ψ hAdm
  obtain ⟨Γ, hΓ⟩ := hGH A hA1 hIC g (generatorSet Z G₁ T) hrep χ hAdmχ
  have hΓ₀u : ∀ (h : Algebra.adjoin k (generatorSet Z G₁ T)) F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F → F (A.val : A →+* Ω) = g h →
      F (ψ : A →+* Ω) = Γ₀ h := fun h F hF e => (hΓ₀ h).2 F hF e
  have hΓu : ∀ (h : Algebra.adjoin k (generatorSet Z G₁ T)) F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F → F (A.val : A →+* Ω) = g h →
      F (χ : A →+* Ω) = Γ h := fun h F hF e => (hΓ h).2 F hF e
  have hR : ∀ t (ht : t ∈ Z.R₁.R) (htH : t ∈ Algebra.adjoin k (generatorSet Z G₁ T)),
      Γ₀ ⟨t, htH⟩ = π₁ ⟨t, chart_le_productChartRing Z ht⟩ := fun t ht htH =>
    hom_apply_eq_liesOver_of_mem_chart_localRing hB Z hj hg c ϑ hTh S hϑS hvS hA hvA ψ hψQb hψd P₀ hP₀ π₂ hπ₂ hπ₂P π₁ hπ₁ ho₁ Γ₀ hΓ₀u
      (extendedEmbedding_mem_adjoin_generatorSet Z hG₁) (variables_mem_adjoin_generatorSet Z G₁ T) ht htH
  have haA : ∀ i, a i ∈ A := fun i => by
    have := hdA (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have haH : ∀ i, a i ∈ Algebra.adjoin k (generatorSet Z G₁ T) := fun i => by
    have := append_mem_adjoin_generatorSet Z G₁ T (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have hψa : ∀ i, ψ ⟨a i, haA i⟩ = a i := fun i => by
    rw [hψd (Fin.castAdd X.e i) _ (by rw [Fin.append_left])]
    simp [parameterValues]
  have hΓa : ∀ i, Γ ⟨a i, haH i⟩ = χ ⟨a i, haA i⟩ ∧ Γ₀ ⟨a i, haH i⟩ = ψ ⟨a i, haA i⟩ := by
    intro i
    have hF : Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) (fun χ' : A →+* Ω => χ' ⟨a i, haA i⟩) := ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩
    have hv : (fun χ' : A →+* Ω => χ' ⟨a i, haA i⟩) (A.val : A →+* Ω) = g (a i) := (apply_tuple_eq_of_isCompatibleAut hg i).symm
    exact ⟨(hΓu ⟨a i, haH i⟩ _ hF hv).symm, (hΓ₀u ⟨a i, haH i⟩ _ hF hv).symm⟩
  have hvval : ∀ i, Γ ⟨_, variables_mem_adjoin_generatorSet Z G₁ T i⟩ = χ ⟨_, hvA i⟩ := fun i =>
    (hΓu ⟨_, variables_mem_adjoin_generatorSet Z G₁ T i⟩ (fun χ' : A →+* Ω => χ' ⟨_, hvA i⟩) ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩ (apply_variables_of_isCompatibleAut Z hg i).symm).symm
  have hπ₁a : ∀ i (ht : a i ∈ productChartRing Z.R₁ a), π₁ ⟨a i, ht⟩ = a i := by
    intro i ht
    have e := ho₁.1.2 i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ ⟨a i, ht⟩ rfl rfl
    rw [← e]
    show X.mΘ true (shiftedParam Z j c) P₀.1 ⟨a i, _⟩ = a i
    rw [letterMove_apply_eq_self_of_coe_eq hB Z hj c P₀.1 π₂ hπ₂ hπ₂P i _ rfl]
    exact hP₀a i _ rfl
  have hHsH : ∀ h ∈ H₀, Z.Qb h ∈ Algebra.adjoin k (generatorSet Z G₁ T) := fun h hh => mem_adjoin_generatorSet_of_mem Z G₁ T (hTH h hh)
  obtain ⟨π₁', hnear, hval⟩ := exists_near_productChartRing_eq_on_adjoin Z H₀ hH₀ hHsH haH Γ Γ₀ π₁ hπ₁
    (fun h hh ht htH => by rw [hR _ (hT (hTH h hh)) htH])
    (fun i ht htH => by rw [(hΓa i).2, hψa, hπ₁a i ht])
    (fun h => (MapsOntoGaussBall.norm_sub_lt_one_of_isHenselianCompatibleAt A χ ψ hAdmχ hAdm hχψ _ g Γ Γ₀ hΓ hΓ₀ h).1)
  have hP1R : ∀ r : chartSubring X.C₂, χ (chartSubringHom hA r) = π₂' ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩ :=
    apply_chartSubringHom_eq_of_eq_on_firstChart Z hA χ P.1 (fun f f' hf e => (hχQb f f' ⟨ϑ f, hϑS f hf⟩ e rfl).trans
      (hP.1 f ⟨f, firstChart_le_productChartRing X hf⟩ ⟨ϑ f, hϑS f hf⟩ hf rfl rfl).symm) π₂' hπ₂' hπ₂'P
  have huA : Y.u ∈ A := by have := hvA 0; rwa [variables_zero] at this
  have hχu : χ ⟨Y.u, huA⟩ = P.2 0 := by
    rw [hχQb ⟨parameterAndGaussVariables Z 0, variables_mem_adjoinTuple Z 0⟩ ⟨Y.u, huA⟩ ⟨parameterAndGaussVariables Z 0, hvS 0⟩ (by rw [extendedEmbedding_variables, variables_zero]) (hTh.2 0 _ rfl).symm]
    exact (hP.2.2 0 _ rfl).symm
  have hPu0 : P.2 0 ≠ 0 := by
    intro h0
    have := BallPointLevels.norm_eq_of_norm_sub_lt hPu
    rw [h0, norm_zero] at this
    exact parameter_ne_zero Y (norm_eq_zero.1 this.symm)
  have h2 := apply_scaledTranslation_of_apply_translationVariables Z hA j c χ huA (P.2 0) hPu0 hχu (fun i => hχc i _ rfl) π₂' hP1R
  have hgen : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : productChartRing X.C₁ a) (f₁ : productChartRing Z.R₁ a), (f : Ω) ∈ Z.A₁ → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → X.mΘ true (shiftedParam Z j c) P.1 f₀ = π₁' f₁ := by
    intro f f₀ f₁ hf h0 h1
    have hm := extendedEmbedding_mem_adjoin_generatorSet Z (T := T) hG₁ f hf
    have hmR : Z.Qb f ∈ productChartRing Z.R₁ a := by rw [← h1]; exact f₁.2
    have ef : f₁ = ⟨Z.Qb f, hmR⟩ := Subtype.ext h1
    rw [ef, hval _ hmR hm, hom_extendedEmbedding_eq_letterMove Z hA g hg.2.1 Γ (χ : A →+* Ω) hΓu π₂' hπ₂' (shiftedParam Z j c) (nnnorm_shiftedParam_le_radius hB Z hj c) hP1R h2 f
      (mem_firstChart_localRing_of_mem_affineModel Z hf) hm, hπ₂'P]
    congr 1
    exact Subtype.ext h0.symm
  have ha' : ∀ i (f₀ : productChartRing X.C₁ a) (f₁ : productChartRing Z.R₁ a), (f₀ : Ω) = a i → (f₁ : Ω) = a i →
      X.mΘ true (shiftedParam Z j c) P.1 f₀ = π₁' f₁ := by
    intro i f₀ f₁ h0 h1
    rw [letterMove_apply_eq_self_of_coe_eq hB Z hj c P.1 π₂' hπ₂' hπ₂'P i f₀ h0]
    have hmR : a i ∈ productChartRing Z.R₁ a := by rw [← h1]; exact f₁.2
    have ef : f₁ = ⟨a i, hmR⟩ := Subtype.ext h1
    have ef0 : f₀ = ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ := Subtype.ext h0
    rw [ef, ef0, hval (a i) hmR (haH i), (hΓa i).1, hχa i _ rfl]
  have hvars : ∀ i (f : productChartRing Z.R₁ a), (f : Ω) = parameterAndGaussVariables Z i → π₁' f = P.2 i := by
    intro i f hf
    have hmR : parameterAndGaussVariables Z i ∈ productChartRing Z.R₁ a := by rw [← hf]; exact f.2
    have ef : f = ⟨parameterAndGaussVariables Z i, hmR⟩ := Subtype.ext hf
    rw [ef, hval _ hmR (variables_mem_adjoin_generatorSet Z G₁ T i), hvval i,
      hχQb ⟨parameterAndGaussVariables Z i, variables_mem_adjoinTuple Z i⟩ ⟨_, hvA i⟩ ⟨parameterAndGaussVariables Z i, hvS i⟩ (extendedEmbedding_variables Z i).symm (hTh.2 i _ rfl).symm]
    exact (hP.2.2 i _ rfl).symm
  refine ⟨π₁', ⟨⟨eq_on_firstChart_of_eq_on_affineModel Z _ π₁' hgen, ha'⟩, hvars⟩, hnear, fun j f hf => ?_⟩
  obtain ⟨hx, w, W, z₀, hz₀, hw, hW, hWv, hwz, hw1, hzi, hrel⟩ := hxj j
  have hxH : Z.R₁.x j ∈ Algebra.adjoin k (generatorSet Z G₁ T) := mem_adjoin_generatorSet_of_mem Z G₁ T (hTx j)
  have hxR : Z.R₁.x j ∈ Z.R₁.R := hT (hTx j)
  have ef : f = ⟨Z.R₁.x j, chart_le_productChartRing Z hxR⟩ := Subtype.ext hf
  obtain ⟨-, -, hlt⟩ := MapsOntoGaussBall.eq_mul_and_norm_sub_lt_of_isHenselianCompatibleAt A χ ψ hAdmχ hAdm hχψ _ g Γ Γ₀ hΓ hΓ₀ ⟨_, hxH⟩ hx w hw W z₀ hz₀ hW
    hWv hwz hw1 hzi hrel
  rw [ef, hval _ _ hxH, ← hR _ hxR hxH]
  exact hlt

end
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
