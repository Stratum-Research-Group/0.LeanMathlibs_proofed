import Desingularization.SemistableReduction.EquivariantFamilies.ExtendedEmbeddingOrZero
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

theorem apply_chartSubringHom_eq_of_eq_on_firstChart (Z : LaterGaussExtension Y) (hA : ContainsPushedGenerators Y A) (χ : A →ₐ[k] Ω) (Q : productChartRing X.C₁ a →ₐ[k] Ω)
    (hχQ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A) (hf : (f : Ω) ∈ X.C₁.R), (f' : Ω) = Z.Qb f →
      χ f' = Q ⟨f, firstChart_le_productChartRing X hf⟩)
    (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart) = Q) :
    ∀ r : chartSubring X.C₂, χ (chartSubringHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩ := by
  refine apply_eq_centredPoint_of_eq_on_firstChart π₂ hπ₂ ((χ : A →+* Ω).comp (chartSubringHom hA)) (fun r hr => ?_)
  show χ (chartSubringHom hA r) = _
  rw [hχQ ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ (chartSubringHom hA r) hr (by rw [← secondChartRingHom_eq_extendedEmbedding Z r]; rfl), ← hπ₂P,
    AlgHom.comp_apply]
  congr 1

theorem apply_scaledTranslation_of_apply_translationVariables (Z : LaterGaussExtension Y) (hA : ContainsPushedGenerators Y A) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (χ : A →ₐ[k] Ω) (huA : Y.u ∈ A) (U : Ω) (hU : U ≠ 0)
    (hχu : χ ⟨Y.u, huA⟩ = U) (hχc : ∀ i, χ ⟨Y.c i, hA.c i⟩ = shiftedParam Z j c i * U)
    (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (h1 : ∀ r : chartSubring X.C₂, χ (chartSubringHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩) (i : Fin X.e) :
    χ (scaledTranslation hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_localRing_le_productChartRing X X.ν₂.2⟩ * shiftedParam Z j c i := by
  have hu0 := parameter_ne_zero Y
  have e : scaledTranslation hA i * ⟨Y.u, huA⟩ = chartSubringHom hA X.ν₂ * ⟨Y.c i, hA.c i⟩ := by
    apply Subtype.ext
    show secondChartRingHom Y X.ν₂ / Y.u * Y.c i * Y.u = secondChartRingHom Y X.ν₂ * Y.c i
    field_simp
  have e2 := congrArg χ e
  rw [map_mul, map_mul, hχu, hχc, h1 X.ν₂] at e2
  apply mul_right_cancel₀ hU
  rw [e2]; ring

theorem eq_on_firstChart_of_eq_on_affineModel (Z : LaterGaussExtension Y) (Q : productChartRing X.C₁ a →ₐ[k] Ω) (π' : productChartRing Z.R₁ a →ₐ[k] Ω)
    (hgen : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : productChartRing X.C₁ a) (f₁ : productChartRing Z.R₁ a), (f : Ω) ∈ Z.A₁ → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → Q f₀ = π' f₁) :
    ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : productChartRing X.C₁ a) (f₁ : productChartRing Z.R₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → Q f₀ = π' f₁ := by
  intro f f₀ f₁ hf h0 h1
  have hfc : (f : Ω) ∈ localizationSetAtCenter (normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
  obtain ⟨g, hg, h, hh, wh, hfe⟩ := hfc
  have hh0 : h ≠ 0 := by rintro rfl; simp at wh
  have hgK : g ∈ K := Z.hA₁.1.le_toSubalgebra hg
  have hhK : h ∈ K := Z.hA₁.1.le_toSubalgebra hh
  let gF : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨g, le_adjoinTuple_gaussVariables Z hgK⟩
  let hF : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨h, le_adjoinTuple_gaussVariables Z hhK⟩
  have hgC : g ∈ X.C₁.R := mem_firstChart_localRing_of_mem_affineModel Z hg
  have hhC : h ∈ X.C₁.R := mem_firstChart_localRing_of_mem_affineModel Z hh
  have hgR : Z.Qb gF ∈ Z.R₁.R := extendedEmbedding_mem_chart_localRing Z (secondChart_le_thirdChart X (firstChart_le_secondChart X hgC))
  have hhR : Z.Qb hF ∈ Z.R₁.R := extendedEmbedding_mem_chart_localRing Z (secondChart_le_thirdChart X (firstChart_le_secondChart X hhC))
  let g₀ : productChartRing X.C₁ a := ⟨g, firstChart_le_productChartRing X hgC⟩
  let h₀ : productChartRing X.C₁ a := ⟨h, firstChart_le_productChartRing X hhC⟩
  let g₁ : productChartRing Z.R₁ a := ⟨Z.Qb gF, chart_le_productChartRing Z hgR⟩
  let h₁ : productChartRing Z.R₁ a := ⟨Z.Qb hF, chart_le_productChartRing Z hhR⟩
  have eg : Q g₀ = π' g₁ := hgen gF g₀ g₁ hg rfl rfl
  have eh : Q h₀ = π' h₁ := hgen hF h₀ h₁ hh rfl rfl
  have hfh : f * hF = gF := Subtype.ext (by
    show (f : Ω) * h = g
    rw [hfe, div_mul_cancel₀ _ hh0])
  have r0 : f₀ * h₀ = g₀ := Subtype.ext (by
    show (f₀ : Ω) * h = g
    rw [← h0, hfe, div_mul_cancel₀ _ hh0])
  have r1 : f₁ * h₁ = g₁ := Subtype.ext (by
    show (f₁ : Ω) * Z.Qb hF = Z.Qb gF
    rw [h1, ← map_mul, hfh])
  have hiC : h⁻¹ ∈ X.C₁.R := by
    have : h⁻¹ ∈ localizationSetAtCenter (normValuation Ω) Z.A₁ := ⟨1, one_mem _, h, hh, wh, by rw [one_div]⟩
    rw [← Z.hA₁.2] at this; exact this
  have hu : h₀ * ⟨h⁻¹, firstChart_le_productChartRing X hiC⟩ = 1 := Subtype.ext (by
    show h * h⁻¹ = 1
    exact mul_inv_cancel₀ hh0)
  have hQh : Q h₀ ≠ 0 := by
    intro e
    have := congrArg Q hu
    rw [map_mul, e, zero_mul, map_one] at this
    exact zero_ne_one this
  have q0 := congrArg Q r0
  have q1 := congrArg π' r1
  rw [map_mul] at q0 q1
  apply mul_right_cancel₀ hQh
  rw [q0, eg, ← q1, eh]

end
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
