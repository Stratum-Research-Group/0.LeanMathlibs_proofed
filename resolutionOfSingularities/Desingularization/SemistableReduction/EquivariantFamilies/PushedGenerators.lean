import Desingularization.SemistableReduction.EquivariantFamilies.CompatibleAutomorphism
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

theorem exists_extendedEmbedding_mem_of_adjoin_eq (Z : LaterGaussExtension Y) {A₂ : Subalgebra k Ω} {G₂ : Set Ω} (hG : Algebra.adjoin k G₂ = A₂)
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

theorem containsPushedGenerators_of_isPointOverComp (Z : LaterGaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (ψ : A →ₐ[k] Ω)
    (hinv : ∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (P₀ : Point Z) (hP₀ : IsPointOverComp Z ϑ S S.val P₀) (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart) = P₀.1)
    {A₂ : Subalgebra k Ω} (hA₂ : (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂)
    (hW : ∀ x ∈ A₂, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A)
    (hnu : secondChartRingHom Y X.ν₂ / Y.u ∈ A) (hc : ∀ i, Y.c i ∈ A) : ContainsPushedGenerators Y A := by
  let β : chartSubring X.C₂ →+* Ω :=
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →+* Ω).comp
      (((IntermediateField.inclusion (le_adjoinTuple_gaussVariables Z)) : K →+* adjoinTuple (adjoinTuple K ![Y.u]) Z.b).comp (chartSubring X.C₂).subtype)
  have hβ : ∀ r : chartSubring X.C₂, β r = π₂ ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩ := by
    refine apply_eq_centredPoint_of_eq_on_firstChart π₂ hπ₂ β (fun r hr => ?_)
    have e1 := hP₀.1 ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ ⟨_, firstChart_le_productChartRing X hr⟩ ⟨_, hϑS ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ hr⟩ hr rfl rfl
    rw [← hπ₂P] at e1
    exact e1.symm
  refine ⟨fun r => ?_, hnu, hc⟩
  have hr : ((r : K) : Ω) ∈ localizationSetAtCenter (normValuation Ω) A₂ := by rw [← hA₂]; exact r.2
  obtain ⟨g₀, hg₀, h₀, hh₀, h1, e⟩ := hr
  obtain ⟨fg, rfl, hfg⟩ := hW g₀ hg₀
  obtain ⟨fh, rfl, hfh⟩ := hW h₀ hh₀
  have hh1 : ‖(fh : Ω)‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1; simpa [normValuation_apply] using this
  have hfh0 : fh ≠ 0 := fun h0 => by rw [h0] at hh1; simp at hh1
  have hhC : (fh : Ω) ∈ X.C₂.R := by
    show (fh : Ω) ∈ (X.C₂.R : Set Ω); rw [hA₂]; exact ⟨fh, hh₀, 1, one_mem _, by simp, by simp⟩
  have hψh : ψ ⟨Z.Qb fh, hfh⟩ = π₂ ⟨(fh : Ω), secondChart_localRing_le_productChartRing X hhC⟩ := by
    rw [hψQb fh _ rfl]
    exact hβ (toChartSubring hhC)
  have hn : ‖ψ ⟨Z.Qb fh, hfh⟩‖ = 1 := by rw [hψh]; exact norm_centredPoint_apply_of_norm_eq_one π₂ hπ₂ hhC hh1
  have hi := hinv ⟨Z.Qb fh, hfh⟩ hn
  have e2 : secondChartRingHom Y r = Z.Qb fg * (Z.Qb fh)⁻¹ := by
    rw [secondChartRingHom_eq_extendedEmbedding Z r, ← map_inv₀, ← map_mul]
    congr 1
    apply Subtype.ext
    show ((r : K) : Ω) = (fg : Ω) * ((fh⁻¹ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω)
    rw [e]; simp [div_eq_mul_inv]
  rw [e2]
  exact mul_mem hfg hi

end
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
