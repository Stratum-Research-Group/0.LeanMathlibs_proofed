import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraAdjoin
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

variable {A : Subalgebra k Ω}

theorem apply_centerRingHom_eq_of_comp_inclusion_eq (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (χ : A →ₐ[k] Ω) (Q : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)
    (hχQ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A) (hf : (f : Ω) ∈ X.C₁.R), (f' : Ω) = Z.Qb f →
      χ f' = Q ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = Q) :
    ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ := by
  refine ringHom_eq_of_isCentredPoint_of_eqOn_firstChart π₂ hπ₂ ((χ : A →+* Ω).comp (centerRingHom hA)) (fun r hr => ?_)
  show χ (centerRingHom hA r) = _
  rw [hχQ ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ (centerRingHom hA r) hr (by rw [← secondChartRingHom_eq_extendedPoint Z r]; rfl), ← hπ₂P,
    AlgHom.comp_apply]
  congr 1

theorem apply_letterVarValue_eq_mul_shiftedParameter (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (χ : A →ₐ[k] Ω) (huA : Y.u ∈ A) (U : Ω) (hU : U ≠ 0)
    (hχu : χ ⟨Y.u, huA⟩ = U) (hχc : ∀ i, χ ⟨Y.c i, hA.c i⟩ = shiftedParameter Z j c i * U)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (h1 : ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩) (i : Fin X.e) :
    χ (letterVarValue hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X X.ν₂.2⟩ * shiftedParameter Z j c i := by
  have hu0 := gaussVariable_ne_zero Y
  have e : letterVarValue hA i * ⟨Y.u, huA⟩ = centerRingHom hA X.ν₂ * ⟨Y.c i, hA.c i⟩ := by
    apply Subtype.ext
    show secondChartRingHom Y X.ν₂ / Y.u * Y.c i * Y.u = secondChartRingHom Y X.ν₂ * Y.c i
    field_simp
  have e2 := congrArg χ e
  rw [map_mul, map_mul, hχu, hχc, h1 X.ν₂] at e2
  apply mul_right_cancel₀ hU
  rw [e2]; ring

theorem eq_on_firstChart_of_eq_on_affineModel (Z : GaussExtension Y) (Q : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (π' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω)
    (hgen : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ Z.A₁ → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → Q f₀ = π' f₁) :
    ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → Q f₀ = π' f₁ := by
  intro f f₀ f₁ hf h0 h1
  have hfc : (f : Ω) ∈ centerLocalization (normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
  obtain ⟨g, hg, h, hh, wh, hfe⟩ := hfc
  have hh0 : h ≠ 0 := by rintro rfl; simp at wh
  have hgK : g ∈ K := Z.hA₁.1.le_toSubalgebra hg
  have hhK : h ∈ K := Z.hA₁.1.le_toSubalgebra hh
  let gF : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨g, le_adjoinTuple_gaussVariable_gaussVars Z hgK⟩
  let hF : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨h, le_adjoinTuple_gaussVariable_gaussVars Z hhK⟩
  have hgC : g ∈ X.C₁.R := mem_firstChart_centerRing_of_mem_affineModel Z hg
  have hhC : h ∈ X.C₁.R := mem_firstChart_centerRing_of_mem_affineModel Z hh
  have hgR : Z.Qb gF ∈ Z.R₁.R := extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X (centerRing_firstChart_le_secondChart X hgC))
  have hhR : Z.Qb hF ∈ Z.R₁.R := extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X (centerRing_firstChart_le_secondChart X hhC))
  let g₀ : centerSubalgebraSupAdjoin X.C₁ a := ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hgC⟩
  let h₀ : centerSubalgebraSupAdjoin X.C₁ a := ⟨h, centerRing_firstChart_le_centerSubalgebraAdjoin X hhC⟩
  let g₁ : centerSubalgebraSupAdjoin Z.R₁ a := ⟨Z.Qb gF, centerRing_chart_le_centerSubalgebraAdjoin Z hgR⟩
  let h₁ : centerSubalgebraSupAdjoin Z.R₁ a := ⟨Z.Qb hF, centerRing_chart_le_centerSubalgebraAdjoin Z hhR⟩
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
    have : h⁻¹ ∈ centerLocalization (normValuation Ω) Z.A₁ := ⟨1, one_mem _, h, hh, wh, by rw [one_div]⟩
    rw [← Z.hA₁.2] at this; exact this
  have hu : h₀ * ⟨h⁻¹, centerRing_firstChart_le_centerSubalgebraAdjoin X hiC⟩ = 1 := Subtype.ext (by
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
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
