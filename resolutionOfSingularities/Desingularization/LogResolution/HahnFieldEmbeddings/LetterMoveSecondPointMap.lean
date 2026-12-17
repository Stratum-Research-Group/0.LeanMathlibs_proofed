import Desingularization.LogResolution.HahnFieldEmbeddings.PulledPointFunctionInverse
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem secondChartRingHom_mem_chart (Z : GaussExtension Y) (r : centerSubring X.C₂) : secondChartRingHom Y r ∈ Z.R₁.R := by
  rw [secondChartRingHom_eq_extendedPoint Z r]
  exact extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X r.2)

theorem secondChartRingHom_mem_centerSubalgebraAdjoin (Z : GaussExtension Y) (r : centerSubring X.C₂) : secondChartRingHom Y r ∈ centerSubalgebraSupAdjoin Z.R₁ a := centerRing_chart_le_centerSubalgebraAdjoin Z (secondChartRingHom_mem_chart Z r)

theorem letterMove_apply_eq_secondPointMap [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (Q₀ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hU : Z.LiesUnder π Q₀)
    (bo : Bool) (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ) (b : centerSubring X.C₁) :
    X.mΘ bo c Q₀ ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ =
      X.T₂ bo (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussAdjoin hGQ π))
        fun i => restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussAdjoin hGQ π) X.ν₂ * c i) b := by
  have e := eq_extendedSecondChartPoint_comp_of_liesUnder hB Z hGaussAdjoin hGQ π Q₀ hU
  have hm := (X.mΘ_eq centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X) (secondChart_centerRing_le_centerSubalgebraAdjoin X) _ (isCentredPoint_extendedSecondChartPoint hB Z hGaussAdjoin hGQ π hπ)).1 bo c hc
  rw [← hm, e]
  rfl

theorem restrictCenterSubring_secondChartPoint_apply [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (r : centerSubring X.C₂) :
    restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussAdjoin hGQ π) r = π ⟨secondChartRingHom Y r, secondChartRingHom_mem_centerSubalgebraAdjoin Z r⟩ := by
  have hb : ((r : K) : Ω) ∈ X.C₂.R := r.2
  have hS : ((r : K) : Ω) ∈ secondChartAdjoin X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) hb
  show extendedSecondChartPoint hB Z hGaussAdjoin hGQ _ ⟨((r : K) : Ω), _⟩ = _
  rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussAdjoin hGQ _ _ hS, secondChartAdjoinPoint_of_mem_centerRing Z hGaussAdjoin _ _ hb]
  congr 1
  apply Subtype.ext
  show Z.Qb _ = secondChartRingHom Y r
  rw [secondChartRingHom_eq_extendedPoint Z r]

variable {A : Subalgebra k Ω}

theorem pulledPointFunction_apply_eq_letterMove [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hA : ContainsChartGenerators Y A) (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (Q₀ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)
    (hU : Z.LiesUnder π Q₀) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (χ : A →+* Ω)
    (hχr : ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π ⟨secondChartRingHom Y r, secondChartRingHom_mem_centerSubalgebraAdjoin Z r⟩)
    (hχt : ∀ i, χ (letterVarValue hA i) = π ⟨secondChartRingHom Y X.ν₂, secondChartRingHom_mem_centerSubalgebraAdjoin Z X.ν₂⟩ * s i) (b : centerSubring X.C₁) :
    pulledPointFunction hA b χ = X.mΘ false s Q₀ ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ := by
  rw [letterMove_apply_eq_secondPointMap hB Z hGaussAdjoin hGQ π hπ Q₀ hU false s hs b]
  show X.T₂ false (χ.comp (evalHom hA)) b = _
  congr 1
  rw [comp_evalHom]
  have e1 : χ.comp (centerRingHom hA) = restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussAdjoin hGQ π) :=
    RingHom.ext fun r => by rw [RingHom.comp_apply, hχr, restrictCenterSubring_secondChartPoint_apply]
  rw [e1]
  have e2 : (fun i => χ (letterVarValue hA i)) = fun i => restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussAdjoin hGQ π) X.ν₂ * s i := by
    funext i
    rw [hχt, restrictCenterSubring_secondChartPoint_apply]
  rw [e2]

end
end Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne
