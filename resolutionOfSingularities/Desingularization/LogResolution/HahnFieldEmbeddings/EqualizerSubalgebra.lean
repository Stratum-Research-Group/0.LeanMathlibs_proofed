import Desingularization.LogResolution.HahnFieldEmbeddings.PulledPointFunction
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

theorem denominatorRing_le_equalizerSubalgebra (Z : GaussExtension Y) {B : Subalgebra k Ω} (π π' : B →ₐ[k] Ω)
    (hA1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ equalizerSubalgebra π π')
    (hu : Y.u ∈ equalizerSubalgebra π π') (hb : ∀ i, Z.b i ∈ equalizerSubalgebra π π') : denominatorRing Z ≤ equalizerSubalgebra π π' := by
  set F := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  set T : Subalgebra k Ω := ((equalizerSubalgebra π π').comap Z.Qb).map F.val
  have hT : Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) ≤ T := by
    refine sup_le (fun g hg => ?_) (Algebra.adjoin_le ?_)
    · have gK : g ∈ K := Z.hA₁.1.le_toSubalgebra hg
      have gF : g ∈ F := le_adjoinTuple_gaussVariable_gaussVars Z gK
      exact ⟨⟨g, gF⟩, hA1 ⟨g, gF⟩ hg, rfl⟩
    · rintro z (rfl | ⟨i, rfl⟩)
      · refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩, ?_, rfl⟩
        show Z.Qb ⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩ ∈ equalizerSubalgebra π π'
        rw [extendedPoint_gaussVariable Z]
        exact hu
      · refine ⟨⟨Z.b i, gaussVars_mem_adjoinTuple Z i⟩, ?_, rfl⟩
        show Z.Qb ⟨Z.b i, gaussVars_mem_adjoinTuple Z i⟩ ∈ equalizerSubalgebra π π'
        rw [Z.Qb_b i _ rfl]
        exact hb i
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨f', hf', e⟩ := hT hf
  have : f' = f := Subtype.ext e
  subst this
  exact hf'

theorem mem_equalizerSubalgebra_of_mem_chart_centerRing (Z : GaussExtension Y) {B : Subalgebra k Ω} (hBR : B ≤ centerSubalgebraSupAdjoin Z.R₁ a) (π π' : B →ₐ[k] Ω)
    (π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = Z.R₁.x i → ‖π₁ f‖ = ‖Z.R₁.x i‖)
    (h' : ∀ f : B, π' f = π₁ (Subalgebra.inclusion hBR f))
    (hD : denominatorRing Z ≤ equalizerSubalgebra π π') {t : Ω} (ht : t ∈ Z.R₁.R) (htB : t ∈ B) : t ∈ equalizerSubalgebra π π' := by
  obtain ⟨b', hb'D, hm, htb⟩ := Z.den.2 t ht
  refine mem_equalizerSubalgebra_of_mul_mem π π' htB (hD hb'D) (hD htb) (fun hg' => ?_)
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra π π').1 (hD hb'D)
  rw [e, h']
  exact map_ne_zero_of_isMonomial Z.R₁ (centerRing_chart_le_centerSubalgebraAdjoin Z) (inv_mem_centerSubalgebraAdjoin Z.R₁) π₁ hπ₁ _ hm

variable {A : Subalgebra k Ω}

theorem algHom_extendedPoint_eq_letterMove_of_mem_firstChart [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (hA : ContainsChartGenerators Y A) (g : Ω ≃ₐ[k] Ω)
    (hg2 : ∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) {Hs : Set Ω}
    (Γ : Algebra.adjoin k Hs →ₐ[k] Ω) (χ : A →+* Ω)
    (hΓ : ∀ (h : Algebra.adjoin k Hs) F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F → F (A.val : A →+* Ω) = g h → F χ = Γ h)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (h1 : ∀ r : centerSubring X.C₂, χ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩)
    (h2 : ∀ i, χ (letterVarValue hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X X.ν₂.2⟩ * s i)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ X.C₁.R) (hm : Z.Qb f ∈ Algebra.adjoin k Hs) :
    Γ ⟨Z.Qb f, hm⟩ = X.mΘ true s (π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart)) ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ := by
  let b : centerSubring X.C₁ := ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₁ hf⟩, hf⟩
  have e := hΓ ⟨Z.Qb f, hm⟩ (pulledPointFunction hA b) ⟨_, isPresentedFunctionWithResidue_pulledPointFunction Z hA b⟩ (algEquiv_extendedPoint_eq_pulledPointFunction Z hA g hg2 b f rfl).symm
  rw [← e, pulledPointFunction_apply_eq_letterMove hA χ π₂ hπ₂ s hs h1 h2 b]

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
