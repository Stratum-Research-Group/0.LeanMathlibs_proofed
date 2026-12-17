import Desingularization.SemistableReduction.EquivariantFamilies.PulledBackFunctionSymm
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem secondChartRingHom_mem_chart (Z : LaterGaussExtension Y) (r : chartSubring X.C₂) : secondChartRingHom Y r ∈ Z.R₁.R := by
  rw [secondChartRingHom_eq_extendedEmbedding Z r]
  exact extendedEmbedding_mem_chart_localRing Z (secondChart_le_thirdChart X r.2)

theorem secondChartRingHom_mem_productChartRing (Z : LaterGaussExtension Y) (r : chartSubring X.C₂) : secondChartRingHom Y r ∈ productChartRing Z.R₁ a :=
  chart_le_productChartRing Z (secondChartRingHom_mem_chart Z r)

theorem letterMove_eq_secondExtensionMap [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) (Q₀ : productChartRing X.C₁ a →ₐ[k] Ω) (hU : Z.IsPointUnder π Q₀)
    (bo : Bool) (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ) (b : chartSubring X.C₁) :
    X.mΘ bo c Q₀ ⟨((b : K) : Ω), firstChart_le_productChartRing X b.2⟩ =
      X.T₂ bo (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) (secondChartLocPoint hB Z hGaussAdjoin hGQ π))
        fun i => restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) (secondChartLocPoint hB Z hGaussAdjoin hGQ π) X.ν₂ * c i) b := by
  have e := eq_secondChartLocPoint_comp_of_isPointUnder hB Z hGaussAdjoin hGQ π Q₀ hU
  have hm := (X.mΘ_eq productChartRing_firstChart_le_secondChart (firstChart_le_productChartRing X) (secondChart_localRing_le_productChartRing X) _ (isCentredPoint_secondChartLocPoint hB Z hGaussAdjoin hGQ π hπ)).1 bo c hc
  rw [← hm, e]
  rfl

theorem restrictToChartRing_secondChartLocPoint [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (r : chartSubring X.C₂) :
    restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) (secondChartLocPoint hB Z hGaussAdjoin hGQ π) r = π ⟨secondChartRingHom Y r, secondChartRingHom_mem_productChartRing Z r⟩ := by
  have hb : ((r : K) : Ω) ∈ X.C₂.R := r.2
  have hS : ((r : K) : Ω) ∈ secondChartAdjoinParams X :=
    (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) hb
  show secondChartLocPoint hB Z hGaussAdjoin hGQ _ ⟨((r : K) : Ω), _⟩ = _
  rw [secondChartLocPoint_eq_secondChartAdjoinPoint hB Z hGaussAdjoin hGQ _ _ hS, secondChartAdjoinPoint_of_mem_localRing Z hGaussAdjoin _ _ hb]
  congr 1
  apply Subtype.ext
  show Z.Qb _ = secondChartRingHom Y r
  rw [secondChartRingHom_eq_extendedEmbedding Z r]

variable {A : Subalgebra k Ω}

theorem pulledBackFunction_eq_letterMove [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hA : ContainsPushedGenerators Y A) (π : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) (Q₀ : productChartRing X.C₁ a →ₐ[k] Ω)
    (hU : Z.IsPointUnder π Q₀) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (χ : A →+* Ω)
    (hχr : ∀ r : chartSubring X.C₂, χ (chartSubringHom hA r) = π ⟨secondChartRingHom Y r, secondChartRingHom_mem_productChartRing Z r⟩)
    (hχt : ∀ i, χ (scaledTranslation hA i) = π ⟨secondChartRingHom Y X.ν₂, secondChartRingHom_mem_productChartRing Z X.ν₂⟩ * s i) (b : chartSubring X.C₁) :
    pulledBackFunction hA b χ = X.mΘ false s Q₀ ⟨((b : K) : Ω), firstChart_le_productChartRing X b.2⟩ := by
  rw [letterMove_eq_secondExtensionMap hB Z hGaussAdjoin hGQ π hπ Q₀ hU false s hs b]
  show X.T₂ false (χ.comp (evalScaledTranslations hA)) b = _
  congr 1
  rw [comp_evalScaledTranslations]
  have e1 : χ.comp (chartSubringHom hA) = restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) (secondChartLocPoint hB Z hGaussAdjoin hGQ π) :=
    RingHom.ext fun r => by rw [RingHom.comp_apply, hχr, restrictToChartRing_secondChartLocPoint]
  rw [e1]
  have e2 : (fun i => χ (scaledTranslation hA i)) =
      fun i => restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) (secondChartLocPoint hB Z hGaussAdjoin hGQ π) X.ν₂ * s i := by
    funext i
    rw [hχt, restrictToChartRing_secondChartLocPoint]
  rw [e2]

end
end Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
