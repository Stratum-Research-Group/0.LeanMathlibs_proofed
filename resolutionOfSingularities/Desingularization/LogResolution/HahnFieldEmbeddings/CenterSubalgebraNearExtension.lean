import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraAdjoin
import Desingularization.LogResolution.HahnFieldEmbeddings.CenterSubalgebraExtension
import Desingularization.LogResolution.StableChartRefinement.UniformNearIdentity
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

theorem eq_on_adjoin_of_eq_on_set {Hs : Set Ω} {R : Subalgebra k Ω} (Γ₀ : Algebra.adjoin k Hs →ₐ[k] Ω) (π₁ : R →ₐ[k] Ω)
    {G : Set Ω} (hGH : Algebra.adjoin k G ≤ Algebra.adjoin k Hs) (hGR : Algebra.adjoin k G ≤ R)
    (h : ∀ t (ht : t ∈ G), Γ₀ ⟨t, hGH (Algebra.subset_adjoin ht)⟩ = π₁ ⟨t, hGR (Algebra.subset_adjoin ht)⟩) :
    ∀ t (ht : t ∈ Algebra.adjoin k G), Γ₀ ⟨t, hGH ht⟩ = π₁ ⟨t, hGR ht⟩ := by
  intro t ht
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c =>
    have e1 : (⟨algebraMap k Ω c, hGH (Subalgebra.algebraMap_mem _ c)⟩ : Algebra.adjoin k Hs) =
        algebraMap k (Algebra.adjoin k Hs) c := rfl
    have e2 : (⟨algebraMap k Ω c, hGR (Subalgebra.algebraMap_mem _ c)⟩ : R) = algebraMap k R c := rfl
    rw [e1, e2, AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy ihx ihy =>
    have e1 : (⟨x + y, hGH (add_mem hx hy)⟩ : Algebra.adjoin k Hs) = ⟨x, hGH hx⟩ + ⟨y, hGH hy⟩ := rfl
    have e2 : (⟨x + y, hGR (add_mem hx hy)⟩ : R) = ⟨x, hGR hx⟩ + ⟨y, hGR hy⟩ := rfl
    rw [e1, e2, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e1 : (⟨x * y, hGH (mul_mem hx hy)⟩ : Algebra.adjoin k Hs) = ⟨x, hGH hx⟩ * ⟨y, hGH hy⟩ := rfl
    have e2 : (⟨x * y, hGR (mul_mem hx hy)⟩ : R) = ⟨x, hGR hx⟩ * ⟨y, hGR hy⟩ := rfl
    rw [e1, e2, map_mul, map_mul, ihx, ihy]

theorem exists_near_eq_on_centerSubalgebra_of_near {B₀ T R : Subalgebra k Ω} (hR : R = centerSubalgebra (normValuation Ω) B₀) (hB₀T : B₀ ≤ T) (Γ Γ₀ : T →ₐ[k] Ω)
    (π₁ : R →ₐ[k] Ω) (hπ₁ : ∀ f, ‖π₁ f‖ ≤ 1)
    (h0 : ∀ t (h1 : t ∈ T) (h2 : t ∈ R), t ∈ B₀ → Γ₀ ⟨t, h1⟩ = π₁ ⟨t, h2⟩) (hcl : ∀ h, ‖Γ h - Γ₀ h‖ < 1) :
    ∃ π₁' : R →ₐ[k] Ω, (∀ f, ‖π₁' f - π₁ f‖ < 1) ∧ ∀ t (ht : t ∈ R) (htH : t ∈ T), π₁' ⟨t, ht⟩ = Γ ⟨t, htH⟩ := by
  subst hR
  let φ : B₀ →ₐ[k] Ω := Γ.comp (Subalgebra.inclusion hB₀T)
  have hφv : ∀ f : B₀, φ f = Γ ⟨f, hB₀T f.2⟩ := fun _ => rfl
  have hφ : ∀ f : B₀, ‖φ f - π₁ (Subalgebra.inclusion (le_centerSubalgebra (w := normValuation Ω) B₀) f)‖ < 1 := by
    intro f
    have e1 : Subalgebra.inclusion (le_centerSubalgebra (w := normValuation Ω) B₀) f = ⟨(f : Ω), le_centerSubalgebra (w := normValuation Ω) B₀ f.2⟩ :=
      Subtype.ext rfl
    rw [e1, hφv, ← h0 (f : Ω) (hB₀T f.2) _ f.2]
    exact hcl _
  obtain ⟨φ', hφ'e, hφ'n⟩ := PulledPointFunction.exists_extend_centerSubalgebra_near π₁ hπ₁ φ hφ
  refine ⟨φ', hφ'n, fun t htc htH => ?_⟩
  obtain ⟨g, h, hh, hq⟩ := PulledPointFunction.exists_eq_div_of_mem_centerSubalgebra htc
  have hn : ‖φ h‖ = 1 := PulledPointFunction.norm_apply_eq_one_of_norm_sub_lt_one π₁ hπ₁ φ hφ hh
  have hΓh : φ h ≠ 0 := PulledPointFunction.ne_zero_of_norm_eq_one hn
  have h0' : (h : Ω) ≠ 0 := PulledPointFunction.ne_zero_of_norm_eq_one hh
  have ethg : t * (h : Ω) = g := by rw [hq]; field_simp
  have e1 : φ' ⟨t, htc⟩ * φ h = φ g := by
    rw [← hφ'e, ← hφ'e, ← map_mul]
    congr 1
    apply Subtype.ext
    show t * (h : Ω) = g
    exact ethg
  have e2 : Γ ⟨t, htH⟩ * φ h = φ g := by
    rw [hφv, hφv, ← map_mul]
    congr 1
    apply Subtype.ext
    show t * (h : Ω) = g
    exact ethg
  exact mul_right_cancel₀ hΓh (e1.trans e2.symm)

theorem centerSubalgebraAdjoin_chart_eq_centerSubalgebra (Z : GaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)))) :
    centerSubalgebraSupAdjoin Z.R₁ a = centerSubalgebra (normValuation Ω) (Algebra.adjoin k (((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) ∪ Set.range a)) := by
  have hR : Z.R₁.R = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) :=
    SetLike.coe_injective (by rw [hH₀]; rfl)
  show centerSubalgebra (normValuation Ω) (Z.R₁.R ⊔ Algebra.adjoin k (Set.range a)) = _
  rw [hR, centerSubalgebra_sup_centerSubalgebra, Algebra.adjoin_union]

theorem exists_near_eq_on_centerSubalgebraAdjoin_chart (Z : GaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))))
    {Hs : Set Ω} (hHsH : ∀ h ∈ Desingularization.LogResolution.PushedBall.groundUnion κg H₀, Z.Qb h ∈ Algebra.adjoin k Hs) (hHsa : ∀ i, a i ∈ Algebra.adjoin k Hs)
    (Γ Γ₀ : Algebra.adjoin k Hs →ₐ[k] Ω) (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁)
    (h0H : ∀ h ∈ Desingularization.LogResolution.PushedBall.groundUnion κg H₀, ∀ (ht : Z.Qb h ∈ centerSubalgebraSupAdjoin Z.R₁ a) (htH : Z.Qb h ∈ Algebra.adjoin k Hs),
      Γ₀ ⟨Z.Qb h, htH⟩ = π₁ ⟨Z.Qb h, ht⟩)
    (h0a : ∀ i (ht : a i ∈ centerSubalgebraSupAdjoin Z.R₁ a) (htH : a i ∈ Algebra.adjoin k Hs), Γ₀ ⟨a i, htH⟩ = π₁ ⟨a i, ht⟩)
    (hcl : ∀ h, ‖Γ h - Γ₀ h‖ < 1) :
    ∃ π₁' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, (∀ f, ‖π₁' f - π₁ f‖ < 1) ∧
      ∀ t (ht : t ∈ centerSubalgebraSupAdjoin Z.R₁ a) (htH : t ∈ Algebra.adjoin k Hs), π₁' ⟨t, ht⟩ = Γ ⟨t, htH⟩ := by
  have hctr := centerSubalgebraAdjoin_chart_eq_centerSubalgebra Z H₀ hH₀
  have hGH : Algebra.adjoin k (((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) ∪ Set.range a) ≤ Algebra.adjoin k Hs := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨h, hh, rfl⟩ | ⟨i, rfl⟩)
    · exact hHsH h hh
    · exact hHsa i
  have hGR : Algebra.adjoin k (((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) ∪ Set.range a) ≤ centerSubalgebraSupAdjoin Z.R₁ a :=
    (le_centerSubalgebra (w := normValuation Ω) _).trans hctr.ge
  have h0 := eq_on_adjoin_of_eq_on_set Γ₀ π₁ hGH hGR (by
    rintro t (⟨h, hh, rfl⟩ | ⟨i, rfl⟩)
    · exact h0H h hh _ _
    · exact h0a i _ _)
  exact exists_near_eq_on_centerSubalgebra_of_near hctr hGH Γ Γ₀ π₁ (fun f => (hπ₁.1 f).1) (fun t h1 h2 ht => h0 t ht) hcl

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
