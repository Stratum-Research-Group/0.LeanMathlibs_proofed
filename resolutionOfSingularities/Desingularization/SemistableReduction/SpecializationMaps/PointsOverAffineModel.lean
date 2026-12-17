import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SpecializationMaps.ScaledTranslationVariables
import Desingularization.SemistableReduction.EquivariantFamilies.SecondChartAgreement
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

open Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall in
theorem mem_firstChart_localRing_of_mem_affineModel (Z : LaterGaussExtension Y) {f : Ω} (hf : f ∈ Z.A₁) : f ∈ X.C₁.R := by
  have h : f ∈ localizationSetAtCenter (normValuation Ω) Z.A₁ := le_localizationAtCenterSubalgebra Z.A₁ hf
  rw [← Z.hA₁.2] at h
  exact h

theorem point_eq_of_forall_mem_affineModel (Z : LaterGaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω) (π : S →ₐ[k] Ω)
    (P1 : productChartRing X.C₁ a →ₐ[k] Ω) (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S)
    (hA : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : productChartRing X.C₁ a) (z : S), (f : Ω) ∈ Z.A₁ → (f : Ω) = f₀ →
      (z : Ω) = ϑ f → P1 f₀ = π z) :
    ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : productChartRing X.C₁ a) (z : S), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      (z : Ω) = ϑ f → P1 f₀ = π z := by
  intro f f₀ z hf hf₀ hz
  have h1 : (f : Ω) ∈ localizationSetAtCenter (normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
  obtain ⟨g, hg, h, hh, hw, he⟩ := h1
  have hgC := mem_firstChart_localRing_of_mem_affineModel Z hg
  have hhC := mem_firstChart_localRing_of_mem_affineModel Z hh
  let g' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨g, GenericShiftDynamics.mem_adjoinTuple_of_mem_thirdChart Z (GenericShiftDynamics.secondChart_le_thirdChart X (GenericShiftDynamics.firstChart_le_secondChart X hgC))⟩
  let h' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨h, GenericShiftDynamics.mem_adjoinTuple_of_mem_thirdChart Z (GenericShiftDynamics.secondChart_le_thirdChart X (GenericShiftDynamics.firstChart_le_secondChart X hhC))⟩
  have nh : ‖h‖ = 1 := by
    have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (show ‖h‖₊ = 1 from hw); simpa using h3
  have h0 : h ≠ 0 := fun h0 => by rw [h0, norm_zero] at nh; exact zero_ne_one nh
  let g₀ : productChartRing X.C₁ a := ⟨g, MonomialElements.localRing_le_productChartRing X.C₁ a hgC⟩
  let h₀ : productChartRing X.C₁ a := ⟨h, MonomialElements.localRing_le_productChartRing X.C₁ a hhC⟩
  have e1 : f₀ * h₀ = g₀ := Subtype.ext (by
    show (f₀ : Ω) * h = g
    rw [← hf₀, he, div_mul_cancel₀ _ h0])
  have e2 : ϑ f * ϑ h' = ϑ g' := by
    rw [← map_mul]; congr 1; exact Subtype.ext (by show (f : Ω) * h = g; rw [he, div_mul_cancel₀ _ h0])
  let zg : S := ⟨ϑ g', hϑS g' hgC⟩
  let zh : S := ⟨ϑ h', hϑS h' hhC⟩
  have e3 : z * zh = zg := Subtype.ext (by show (z : Ω) * ϑ h' = ϑ g'; rw [hz, e2])
  have kg : P1 g₀ = π zg := hA g' g₀ zg hg rfl rfl
  have kh : P1 h₀ = π zh := hA h' h₀ zh hh rfl rfl
  have hne : P1 h₀ ≠ 0 := Desingularization.SemistableReduction.EquivariantActions.ProductChartNear.map_ne_zero_of_norm_eq_one_productChartRing X.C₁ P1 h₀ nh
  have k1 : P1 f₀ * P1 h₀ = π z * P1 h₀ := by
    rw [← map_mul, e1, kg, kh, ← map_mul, e3]
  exact mul_right_cancel₀ hne k1

open Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall

theorem exists_isPointOverComp_actParameter_eq [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecializationMap Z j c ϑ)
    (C' : MonomialChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R)
    (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hC' : (C'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set _))))
    (hϑR : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ C'.R) (hvC : ∀ i, parameterAndGaussVariables Z i ∈ C'.R)
    (P₀ : Point Z) (hP₀ : IsPointOverComp Z ϑ S S.val P₀) (hR2₀ : BallPointLevels.IsRestrictionOfPoint X P₀.1)
    (hP₀a : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i)
    (Q'' : Point Z) (hQL : Q''.1 ∈ X.Lev 2) (hc' : ∀ i, ‖shiftedParam Z j c i‖₊ ≤ X.ρ)
    (hQa : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖Q''.1 f - a i‖ < 1)
    (A₂ : Subalgebra k Ω) (hA₂ : IsAffineModel (normValuation Ω) K A₂) (hA₂R : (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂)
    (Hs : Set Ω) (hH₀s : ∀ h ∈ H₀, Z.Qb h ∈ Hs) (hvs : ∀ i, parameterAndGaussVariables Z i ∈ Hs)
    (hA₁s : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Algebra.adjoin k Hs)
    (hA₂s : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ A₂ → Z.Qb f ∈ Algebra.adjoin k Hs)
    (Γ : Algebra.adjoin k Hs →ₐ[k] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hΓϑ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs), ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1)
    (hΓ1R : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs) (f₀ : productChartRing X.C₁ a),
      (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ → Γ ⟨_, hf⟩ = X.mΘ false (shiftedParam Z j c) Q''.1 f₀)
    (hΓx : ∀ j, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs),
      ϑ f = C'.x j ∧ ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖)
    (hΓx2 : ∀ i, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs),
      (f : Ω) = X.C₂.x i ∧ ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖)
    (hΓv : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs), (f : Ω) = parameterAndGaussVariables Z i →
      Γ ⟨_, hf⟩ = Q''.2 i) :
    ∃ π : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S C'.x π ∧
      ∃ P : Point Z, IsPointOverComp Z ϑ S π P ∧ BallPointLevels.IsRestrictionOfPoint X P.1 ∧ actParameter Z true (shiftedParam Z j c) P = Q'' := by
  classical
  obtain ⟨π, hπB, -, hπΓ⟩ := Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.exists_inUnitBall_algHom_eq_of_norm_sub_lt hB Z.Qb ϑ C' S hS H₀ hC' (Algebra.adjoin k Hs)
    (fun h hh => Algebra.subset_adjoin (hH₀s h hh)) Γ hΓ1 hΓϑ hΓx
  have hQ1 : Q''.1 ∈ X.Lev 1 := X.lev_anti 1 hQL
  have hfix : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → X.mΘ false (shiftedParam Z j c) Q''.1 f = Q''.1 f :=
    fun i f hf => (X.moves_apply_coordinate_eq _ hQ1 i f hf).1 false _ hc'
  have hRS : ∀ x ∈ C'.R, x ∈ S := fun x hx => by
    rw [← SetLike.mem_coe, hS]; exact LocalHenselizationToricRefinement.mem_localHenselization_of_mem hx
  have hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S := fun f hf => hRS _ (hϑR f hf)
  have hP0 : X.mΘ false (shiftedParam Z j c) Q''.1 ∈ X.Lev 0 := ((X.m_lev 0 (by norm_num) Q''.1 hQ1).1 false _ hc')
  refine ⟨π, hπB, (X.mΘ false (shiftedParam Z j c) Q''.1, Q''.2), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · apply point_eq_of_forall_mem_affineModel Z ϑ S π _ hϑS
    intro f f₀ z hf hf₀ hz
    have hC1 : (f : Ω) ∈ X.C₁.R := mem_firstChart_localRing_of_mem_affineModel Z hf
    have hq := hA₁s f hf
    rw [← hΓ1R f hq f₀ hC1 hf₀]
    exact (hπΓ f hq z hz (hϑR f hC1)).symm
  · intro i f hf
    show ‖X.mΘ false (shiftedParam Z j c) Q''.1 f - a i‖ < 1
    rw [hfix i f hf]; exact hQa i f hf
  · intro i z hz
    show Q''.2 i = π z
    have hq : Z.Qb ⟨parameterAndGaussVariables Z i, variables_mem_adjoinTuple Z i⟩ ∈ Algebra.adjoin k Hs := by
      rw [Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall.extendedEmbedding_variables Z i]; exact Algebra.subset_adjoin (hvs i)
    rw [← hΓv i _ hq rfl]
    have hth : ϑ ⟨parameterAndGaussVariables Z i, variables_mem_adjoinTuple Z i⟩ = parameterAndGaussVariables Z i := hTh.2 i _ rfl
    exact (hπΓ _ hq z (by rw [hz, hth]) (by rw [hth]; exact hvC i)).symm
  · obtain ⟨h12, π₀, hπ₀, hcomp⟩ := hR2₀
    have hπP : ∀ f₀ : productChartRing X.C₁ a, π₀ (Subalgebra.inclusion (BallPointLevels.firstChart_productChartRing_le_secondChart X) f₀) = P₀.1 f₀ := fun f₀ => by
      rw [← hcomp]; rfl
    have haR : ∀ i, a i ∈ productChartRing X.C₁ a := fun i =>
      MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
    refine Desingularization.SemistableReduction.EquivariantActions.ChartAgreement.isRestrictionOfPoint_of_agree_on_affineModel hG Z ϑ π₀ hπ₀ ?_ ?_ A₂ ?_ hA₂R (Algebra.adjoin k Hs) Γ hΓ1 hA₂s
      (fun f hf _ => hΓϑ f hf) hΓx2 _ ?_ hA₁s ?_ ?_
    · intro f f₀ hf hf₀
      rw [hπP]
      exact hP₀.1 f f₀ ⟨ϑ f, hϑS f hf⟩ hf hf₀ rfl
    · intro i f hf
      have e : f = Subalgebra.inclusion (BallPointLevels.firstChart_productChartRing_le_secondChart X) ⟨a i, haR i⟩ := Subtype.ext hf
      rw [e, hπP]
      exact hP₀a i _ rfl
    · intro f hf
      exact (IntermediateField.mem_toSubalgebra _ _).2 ((hA₂.2.2 f).2 ⟨f, hf, 1, one_mem _, (div_one f).symm⟩)
    · intro f
      exact ((X.lev_pt _ hP0).1 f).1
    · intro f hf f₀ hA hf₀
      exact (hΓ1R f hf f₀ (mem_firstChart_localRing_of_mem_affineModel Z hA) hf₀).symm
    · intro i f hf
      rw [hfix i f hf]; exact hQa i f hf
  · have e := (X.m_inv Q''.1 hQL false).1 _ hc'
    simp only [Bool.not_false] at e
    show (X.mΘ true (shiftedParam Z j c) (X.mΘ false (shiftedParam Z j c) Q''.1), Q''.2) = Q''
    rw [e]

end
end Desingularization.SemistableReduction.EquivariantActions.GaussBallOntoCharts
