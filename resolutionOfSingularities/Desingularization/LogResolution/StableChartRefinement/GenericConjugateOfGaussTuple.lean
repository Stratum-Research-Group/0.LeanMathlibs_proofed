import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.RestrictedPointAdmissibility
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem firstChart_centerRing_le_thirdChart (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₃.R := fun _ h => centerRing_secondChart_le_thirdChart X (centerRing_firstChart_le_secondChart X h)

theorem letterMove_eq_secondPointMap_restrictPoint (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (P : Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hP1 : ∀ f : centerSubalgebraSupAdjoin X.C₁ a, P.1 f = j f) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (b : centerSubring X.C₁) :
    X.mΘ true s P.1 ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (centerSubring X.C₂)))
        fun i => (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (centerSubring X.C₂))) X.ν₂ * s i) b := by
  have hπ := isCentredPoint_comp_of_isometry hB Y X.C₂ j hj
  have hm := (X.mΘ_eq centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X) (secondChart_centerRing_le_centerSubalgebraAdjoin X) _ hπ).1 true s hs
  have e := algHom_eq_comp_inclusion centerSubalgebraAdjoin_firstChart_le_secondChart P.1 (j : Ω →ₐ[k] Ω) hP1
  have hκ : restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin X.C₂ a).val) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (centerSubring X.C₂)) := RingHom.ext fun _ => rfl
  rw [hκ] at hm
  rw [e, ← hm]
  rfl

theorem isOverOfGenericConjugate_of_isGaussTuple [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω)
    (hTC : ThetaExtensionsCompatible (X := X)) (Z : GaussExtension Y)
    (hGs : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b).val Y.s' 1) : IsOverOfGenericConjugate Z := by
  intro P s hP hgen
  obtain ⟨j, hj, hja, hP1, hP2⟩ := hP
  set L := adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b
  have htr : IsSmall L :=
    ((X.isSmall.adjoinTuple _).adjoinTuple _).adjoinTuple _
  have hσ : ∀ z : L, ‖((j : Ω →ₐ[k] Ω).comp L.val) z‖ = ‖(z : Ω)‖ := fun z => hj _
  have hx' := isGaussTuple_of_isConjugateOfIdentity hB Z P j hj hja hP1 hP2 s hgen
  obtain ⟨ι, hι, hιL, hιs⟩ := exists_isometry_extending_of_isGaussTuple hB htr _ hσ Y.s' (fun i => s i * P.2 0) hGs hx'
  have hKL : K ≤ L := le_trans (le_trans (le_sup_left : K ≤ adjoinTuple K a) le_sup_left) le_sup_left
  have haL : ∀ i, a i ∈ L := fun i => (le_trans (le_sup_left : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K a) ![Y.u]) le_sup_left)
    ((le_sup_right : _ ≤ adjoinTuple K a) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩))
  have huL : Y.u ∈ L := (le_sup_left : adjoinTuple (adjoinTuple K a) ![Y.u] ≤ L)
    ((le_sup_right : _ ≤ adjoinTuple (adjoinTuple K a) ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩))
  have hbL : ∀ i, Z.b i ∈ L := fun i => (le_sup_right : _ ≤ L) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  have hvL : ∀ i, allGaussVars Z i ∈ L := fun i => by
    rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact huL
    · exact hbL l
  have hιz : ∀ z ∈ L, ι z = j z := fun z hz => hιL ⟨z, hz⟩
  have hP0 : P.2 0 = j Y.u := by rw [hP2, variables_zero]
  have hu0 : j Y.u ≠ 0 := by
    intro h; have := congrArg j.symm h; simp only [AlgEquiv.symm_apply_apply, map_zero] at this
    have hn := nnnorm_gaussVariable Y; rw [this, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  have hs := mem_closedBallSubgroup_of_isGenericParam Z P s hgen
  refine ⟨ι, hι, fun i => by rw [hιz _ (haL i)]; exact hja i, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro f f₀ f₁ hf hf₀ hf₁
    have hK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hf
    let b : centerSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
    let b₃ : centerSubring X.C₃ := ⟨⟨f, hK⟩, firstChart_centerRing_le_thirdChart X hf⟩
    have e₀ : f₀ = ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ := Subtype.ext hf₀.symm
    show X.mΘ true s P.1 f₀ = ι f₁
    rw [e₀, letterMove_eq_secondPointMap_restrictPoint hB Z P j hj hP1 s hs b]
    let f' : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
    have hQb : (f₁ : Ω) = Y.Q f' := hf₁.trans (Z.Qb_Q f' f rfl)
    have hT4 := Y.Q_eq b₃ f' rfl
    have hC := hTC hB inferInstance inferInstance inferInstance (restrictPoint K.val (centerSubring X.C₄)) (isAdmissible_span_norm_lt_one_restrictPoint X.C₄)
      (restrictPoint K.val (centerSubring X.C₂)) (fun b b' hbb => by show ((b : K) : Ω) = ((b' : K) : Ω); rw [hbb])
      (fun i => Y.s' i / Y.u) (nnnorm_scaledParams_div_le_radius Y) (MonomialElements.norm_fourthScale_mul_scaledParams_div_le_one Y) b b₃ rfl
    have hC' : X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)) b₃ =
        X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (Y.s' i / Y.u)) b :=
      hC.symm
    rw [hQb, hT4, hC']
    have hιr : X.T₂ true (((ι : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂))
        fun i => restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (Y.s' i / Y.u))) b =
        ι (X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (Y.s' i / Y.u)) b) :=
      secondPointMap_comp_isometry X true ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) hι _ (isAdmissible_evalPoint_restrictPoint X.C₂ _ (norm_secondScale_mul_scaledParams_div_le_one Y)) b
    rw [← hιr, comp_evalPoint]
    have hρ : ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (centerSubring X.C₂)) =
        ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (centerSubring X.C₂)) :=
      RingHom.ext fun r => hιz _ (hKL (r : K).2)
    have ht : (((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ fun i => restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (Y.s' i / Y.u)) =
        fun i => (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (centerSubring X.C₂))) X.ν₂ * s i := by
      funext i
      show ι (restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (Y.s' i / Y.u)) = j (restrictPoint K.val (centerSubring X.C₂) X.ν₂) * s i
      have e1 : ι ((X.ν₂ : K) : Ω) = j ((X.ν₂ : K) : Ω) := hιz _ (hKL (X.ν₂ : K).2)
      have e2 : ι Y.u = j Y.u := hιz _ huL
      rw [show restrictPoint K.val (centerSubring X.C₂) X.ν₂ = ((X.ν₂ : K) : Ω) from rfl, map_mul, map_div₀, e1, hιs, e2, hP0]
      field_simp
    rw [hρ, ht]
  · intro i f₀ f₁ hf₀ hf₁
    have hL : P.1 ∈ X.Lev 1 := pointLevel_subset_of_le X (by omega) (mem_levelSet_six_of_isConjugateOfIdentity hB Z P ⟨j, hj, hja, hP1, hP2⟩).1
    show X.mΘ true s P.1 f₀ = ι f₁
    rw [(X.moves_apply_eq_of_mem_pointLevel_one P.1 hL i f₀ hf₀).1 true s hs, hP1, hf₀, hf₁, hιz _ (haL i)]
  · intro i f hf
    show ι f = P.2 i
    rw [hf, hιz _ (hvL i), hP2]

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
