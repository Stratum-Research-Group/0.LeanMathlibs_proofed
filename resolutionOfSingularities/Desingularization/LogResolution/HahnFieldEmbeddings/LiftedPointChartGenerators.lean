import Desingularization.LogResolution.HahnFieldEmbeddings.LiftedPointCenterRing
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

theorem exists_extendedPoint_mem_of_adjoin_eq (Z : GaussExtension Y) {A₂ : Subalgebra k Ω} {G₂ : Set Ω} (hG : Algebra.adjoin k G₂ = A₂)
    (hGW : ∀ x ∈ G₂, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A) :
    ∀ x ∈ A₂, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A := by
  have hle : A₂ ≤ (A.comap Z.Qb).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    rw [← hG]
    refine Algebra.adjoin_le fun x hx => ?_
    obtain ⟨f, rfl, hf⟩ := hGW x hx
    exact ⟨f, hf, rfl⟩
  intro x hx
  obtain ⟨f, hf, rfl⟩ := hle hx
  exact ⟨f, rfl, hf⟩

theorem containsChartGenerators_of_isLiftedPoint (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (ψ : A →ₐ[k] Ω)
    (hinv : ∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) = P₀.1)
    {A₂ : Subalgebra k Ω} (hA₂ : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂)
    (hW : ∀ x ∈ A₂, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A)
    (hnu : secondChartRingHom Y X.ν₂ / Y.u ∈ A) (hc : ∀ i, Y.c i ∈ A) : ContainsChartGenerators Y A := by
  let β : centerSubring X.C₂ →+* Ω :=
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →+* Ω).comp
      (((IntermediateField.inclusion (le_adjoinTuple_gaussVariable_gaussVars Z)) : K →+* adjoinTuple (adjoinTuple K ![Y.u]) Z.b).comp (centerSubring X.C₂).subtype)
  have hβ : ∀ r : centerSubring X.C₂, β r = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩ := by
    refine ringHom_eq_of_isCentredPoint_of_eqOn_firstChart π₂ hπ₂ β (fun r hr => ?_)
    have e1 := hP₀.1 ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ ⟨_, centerRing_firstChart_le_centerSubalgebraAdjoin X hr⟩ ⟨_, hϑS ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ hr⟩ hr rfl rfl
    rw [← hπ₂P] at e1
    exact e1.symm
  refine ⟨fun r => ?_, hnu, hc⟩
  have hr : ((r : K) : Ω) ∈ centerLocalization (normValuation Ω) A₂ := by rw [← hA₂]; exact r.2
  obtain ⟨g₀, hg₀, h₀, hh₀, h1, e⟩ := hr
  obtain ⟨fg, rfl, hfg⟩ := hW g₀ hg₀
  obtain ⟨fh, rfl, hfh⟩ := hW h₀ hh₀
  have hh1 : ‖(fh : Ω)‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1; simpa [normValuation_apply] using this
  have hfh0 : fh ≠ 0 := fun h0 => by rw [h0] at hh1; simp at hh1
  have hhC : (fh : Ω) ∈ X.C₂.R := by
    show (fh : Ω) ∈ (X.C₂.R : Set Ω); rw [hA₂]; exact ⟨fh, hh₀, 1, one_mem _, by simp, by simp⟩
  have hψh : ψ ⟨Z.Qb fh, hfh⟩ = π₂ ⟨(fh : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X hhC⟩ := by
    rw [hψQb fh _ rfl]
    exact hβ (toCenterSubring hhC)
  have hn : ‖ψ ⟨Z.Qb fh, hfh⟩‖ = 1 := by rw [hψh]; exact norm_isCentredPoint_apply_eq_one_of_norm_eq_one π₂ hπ₂ hhC hh1
  have hi := hinv ⟨Z.Qb fh, hfh⟩ hn
  have e2 : secondChartRingHom Y r = Z.Qb fg * (Z.Qb fh)⁻¹ := by
    rw [secondChartRingHom_eq_extendedPoint Z r, ← map_inv₀, ← map_mul]
    congr 1
    apply Subtype.ext
    show ((r : K) : Ω) = (fg : Ω) * ((fh⁻¹ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω)
    rw [e]; simp [div_eq_mul_inv]
  rw [e2]
  exact mul_mem hfg hi

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
