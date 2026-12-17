import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LiftedPoints.ShiftedParameterValues
import Desingularization.LogResolution.HahnFieldEmbeddings.SecondChartAgreement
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

open Desingularization.LogResolution.AdditiveWords.PulledPointFunction in
theorem mem_centerRing_firstChart_of_mem_affineModel (Z : GaussExtension Y) {f : Ω} (hf : f ∈ Z.A₁) : f ∈ X.C₁.R := by
  have h : f ∈ centerLocalization (normValuation Ω) Z.A₁ := le_centerSubalgebra Z.A₁ hf
  rw [← Z.hA₁.2] at h
  exact h

theorem map_eq_on_centerRing_of_eq_on_affineModel (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω) (π : S →ₐ[k] Ω)
    (P1 : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S)
    (hA : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) ∈ Z.A₁ → (f : Ω) = f₀ →
      (z : Ω) = ϑ f → P1 f₀ = π z) :
    ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      (z : Ω) = ϑ f → P1 f₀ = π z := by
  intro f f₀ z hf hf₀ hz
  have h1 : (f : Ω) ∈ centerLocalization (normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
  obtain ⟨g, hg, h, hh, hw, he⟩ := h1
  have hgC := mem_centerRing_firstChart_of_mem_affineModel Z hg
  have hhC := mem_centerRing_firstChart_of_mem_affineModel Z hh
  let g' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨g, GaussStableDynamics.mem_adjoinTuple_of_mem_thirdChart Z (GaussStableDynamics.centerRing_secondChart_le_thirdChart X (GaussStableDynamics.centerRing_firstChart_le_secondChart X hgC))⟩
  let h' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨h, GaussStableDynamics.mem_adjoinTuple_of_mem_thirdChart Z (GaussStableDynamics.centerRing_secondChart_le_thirdChart X (GaussStableDynamics.centerRing_firstChart_le_secondChart X hhC))⟩
  have nh : ‖h‖ = 1 := by
    have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (show ‖h‖₊ = 1 from hw); simpa using h3
  have h0 : h ≠ 0 := fun h0 => by rw [h0, norm_zero] at nh; exact zero_ne_one nh
  let g₀ : centerSubalgebraSupAdjoin X.C₁ a := ⟨g, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hgC⟩
  let h₀ : centerSubalgebraSupAdjoin X.C₁ a := ⟨h, MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₁ a hhC⟩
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
  have hne : P1 h₀ ≠ 0 := Desingularization.LogResolution.AdditiveWords.NearGaussExtension.centerSubalgebraAdjoin_apply_ne_zero_of_norm_eq_one X.C₁ P1 h₀ nh
  have k1 : P1 f₀ * P1 h₀ = π z * P1 h₀ := by
    rw [← map_mul, e1, kg, kh, ← map_mul, e3]
  exact mul_right_cancel₀ hne k1

open Desingularization.LogResolution.AdditiveWords.PulledPointFunction

theorem exists_isLiftedPoint_thetaMap_eq [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R)
    (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hC' : ((C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) ∧ Desingularization.LogResolution.PushedBall.IsLinkedThickChart κg ϑ C'))
    (hϑR : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ C'.R) (hvC : ∀ i, allGaussVars Z i ∈ C'.R)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (hR2₀ : SecondChartExtension.IsRestrictionSecondChart X P₀.1)
    (hP₀a : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₀.1 f = a i)
    (Q'' : Point Z) (hQL : Q''.1 ∈ X.Lev 2) (hc' : ∀ i, ‖shiftedParameter Z j c i‖₊ ≤ X.ρ)
    (hQa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖Q''.1 f - a i‖ < 1)
    (A₂ : Subalgebra k Ω) (hA₂ : IsAffineModel κg (normValuation Ω) K A₂) (hA₂R : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂)
    (Hs : Set Ω) (hH₀s : ∀ h ∈ H₀, Z.Qb h ∈ Hs) (hvs : ∀ i, allGaussVars Z i ∈ Hs)
    (hA₁s : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Algebra.adjoin k Hs)
    (hA₂s : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ A₂ → Z.Qb f ∈ Algebra.adjoin k Hs)
    (Γ : Algebra.adjoin k Hs →ₐ[k] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hΓϑ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs), ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1)
    (hκs : (Y.pushedGround : Set Ω) ⊆ Hs)
    (hΓU : ∃ θ : ℝ, θ < 1 ∧ ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs), (f : Ω) ∈ κg →
      ‖Γ ⟨_, hf⟩ - ϑ f‖ ≤ θ)
    (hΓ1R : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs) (f₀ : centerSubalgebraSupAdjoin X.C₁ a),
      (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ → Γ ⟨_, hf⟩ = X.mΘ false (shiftedParameter Z j c) Q''.1 f₀)
    (hΓx : ∀ j, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs),
      ϑ f = C'.x j ∧ ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖)
    (hΓx2 : ∀ i, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs),
      (f : Ω) = X.C₂.x i ∧ ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖)
    (hΓv : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs), (f : Ω) = allGaussVars Z i →
      Γ ⟨_, hf⟩ = Q''.2 i) :
    ∃ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧
      ∃ P : Point Z, IsLiftedPoint Z ϑ S π P ∧ SecondChartExtension.IsRestrictionSecondChart X P.1 ∧ thetaMap Z true (shiftedParameter Z j c) P = Q'' := by
  classical
  obtain ⟨π, hπB, -, hπΓ⟩ := Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne.exists_isInUnitBall_centeredPoint_of_near hB Z.Qb ϑ C' S hS H₀ hC' (Algebra.adjoin k Hs)
    (fun h hh => Algebra.subset_adjoin (hh.elim (fun hκ => hκs (by rw [← Z.movedGround_extendedPoint]; exact ⟨h, hκ, rfl⟩)) (hH₀s h)))
    Γ hΓ1 hΓϑ hΓU hΓx
  have hQ1 : Q''.1 ∈ X.Lev 1 := X.lev_anti 1 hQL
  have hfix : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → X.mΘ false (shiftedParameter Z j c) Q''.1 f = Q''.1 f :=
    fun i f hf => (X.moves_apply_eq_of_mem_pointLevel_one _ hQ1 i f hf).1 false _ hc'
  have hRS : ∀ x ∈ C'.R, x ∈ S := fun x hx => by
    rw [← SetLike.mem_coe, hS]; exact LocalHenselization.mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hC'.2.2.2) hx
  have hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S := fun f hf => hRS _ (hϑR f hf)
  have hP0 : X.mΘ false (shiftedParameter Z j c) Q''.1 ∈ X.Lev 0 := ((X.m_lev 0 (by norm_num) Q''.1 hQ1).1 false _ hc')
  refine ⟨π, hπB, (X.mΘ false (shiftedParameter Z j c) Q''.1, Q''.2), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · apply map_eq_on_centerRing_of_eq_on_affineModel Z ϑ S π _ hϑS
    intro f f₀ z hf hf₀ hz
    have hC1 : (f : Ω) ∈ X.C₁.R := mem_centerRing_firstChart_of_mem_affineModel Z hf
    have hq := hA₁s f hf
    rw [← hΓ1R f hq f₀ hC1 hf₀]
    exact (hπΓ f hq z hz (hϑR f hC1)).symm
  · intro i f hf
    show ‖X.mΘ false (shiftedParameter Z j c) Q''.1 f - a i‖ < 1
    rw [hfix i f hf]; exact hQa i f hf
  · intro i z hz
    show Q''.2 i = π z
    have hq : Z.Qb ⟨allGaussVars Z i, variables_mem_adjoinTuple Z i⟩ ∈ Algebra.adjoin k Hs := by
      rw [Desingularization.LogResolution.AdditiveWords.PulledPointFunction.extendedPoint_variables Z i]; exact Algebra.subset_adjoin (hvs i)
    rw [← hΓv i _ hq rfl]
    have hth : ϑ ⟨allGaussVars Z i, variables_mem_adjoinTuple Z i⟩ = allGaussVars Z i := hTh.2 i _ rfl
    exact (hπΓ _ hq z (by rw [hz, hth]) (by rw [hth]; exact hvC i)).symm
  · obtain ⟨h12, π₀, hπ₀, hcomp⟩ := hR2₀
    have hπP : ∀ f₀ : centerSubalgebraSupAdjoin X.C₁ a, π₀ (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) f₀) = P₀.1 f₀ := fun f₀ => by
      rw [← hcomp]; rfl
    have haR : ∀ i, a i ∈ centerSubalgebraSupAdjoin X.C₁ a := fun i =>
      MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
    refine Desingularization.LogResolution.AdditiveWords.SecondChartExtension.isRestrictionSecondChart_of_near_on_affineModel hG Z ϑ π₀ hπ₀ ?_ ?_ A₂ ?_ hA₂R (Algebra.adjoin k Hs) Γ hΓ1 hA₂s
      (fun f hf _ => hΓϑ f hf) hΓx2 _ ?_ hA₁s ?_ ?_
    · intro f f₀ hf hf₀
      rw [hπP]
      exact hP₀.1 f f₀ ⟨ϑ f, hϑS f hf⟩ hf hf₀ rfl
    · intro i f hf
      have e : f = Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X) ⟨a i, haR i⟩ := Subtype.ext hf
      rw [e, hπP]
      exact hP₀a i _ rfl
    · intro f hf
      exact (IntermediateField.mem_toSubalgebra _ _).2 ((hA₂.2.2 f).2 ⟨f, hf, 1, one_mem _, (div_one f).symm⟩)
    · intro f
      exact ((X.lev_pt _ hP0).1 f).1
    · intro f hf f₀ hA hf₀
      exact (hΓ1R f hf f₀ (mem_centerRing_firstChart_of_mem_affineModel Z hA) hf₀).symm
    · intro i f hf
      rw [hfix i f hf]; exact hQa i f hf
  · have e := (X.m_inv Q''.1 hQL false).1 _ hc'
    simp only [Bool.not_false] at e
    show (X.mΘ true (shiftedParameter Z j c) (X.mΘ false (shiftedParameter Z j c) Q''.1), Q''.2) = Q''
    rw [e]

end
end Desingularization.LogResolution.AdditiveWords.ShiftedDynamicsSurjectivity
