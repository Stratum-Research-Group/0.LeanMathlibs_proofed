import Desingularization.SemistableReduction.EquivariantFamilies.PulledBackFunction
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

theorem denominatorRing_le_equalizerSubalgebra (Z : LaterGaussExtension Y) {B : Subalgebra k Ω} (π π' : B →ₐ[k] Ω)
    (hA1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ equalizerSubalgebra π π')
    (hu : Y.u ∈ equalizerSubalgebra π π') (hb : ∀ i, Z.b i ∈ equalizerSubalgebra π π') : denominatorRing Z ≤ equalizerSubalgebra π π' := by
  set F := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  set T : Subalgebra k Ω := ((equalizerSubalgebra π π').comap Z.Qb).map F.val
  have hT : Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) ≤ T := by
    refine sup_le (fun g hg => ?_) (Algebra.adjoin_le ?_)
    · have gK : g ∈ K := Z.hA₁.1.le_toSubalgebra hg
      have gF : g ∈ F := le_adjoinTuple_gaussVariables Z gK
      exact ⟨⟨g, gF⟩, hA1 ⟨g, gF⟩ hg, rfl⟩
    · rintro z (rfl | ⟨i, rfl⟩)
      · refine ⟨⟨Y.u, parameter_mem_adjoinTuple Z⟩, ?_, rfl⟩
        show Z.Qb ⟨Y.u, parameter_mem_adjoinTuple Z⟩ ∈ equalizerSubalgebra π π'
        rw [extendedEmbedding_parameter Z]; exact hu
      · refine ⟨⟨Z.b i, gaussVariables_mem_adjoinTuple Z i⟩, ?_, rfl⟩
        show Z.Qb ⟨Z.b i, gaussVariables_mem_adjoinTuple Z i⟩ ∈ equalizerSubalgebra π π'
        rw [Z.Qb_b i _ rfl]; exact hb i
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨f', hf', e⟩ := hT hf
  have : f' = f := Subtype.ext e
  subst this
  exact hf'

theorem mem_equalizerSubalgebra_of_mem_chart_localRing (Z : LaterGaussExtension Y) {B : Subalgebra k Ω} (hBR : B ≤ productChartRing Z.R₁ a) (π π' : B →ₐ[k] Ω)
    (π₁ : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ₁ : ∀ i (f : productChartRing Z.R₁ a), (f : Ω) = Z.R₁.x i → ‖π₁ f‖ = ‖Z.R₁.x i‖)
    (h' : ∀ f : B, π' f = π₁ (Subalgebra.inclusion hBR f))
    (hD : denominatorRing Z ≤ equalizerSubalgebra π π') {t : Ω} (ht : t ∈ Z.R₁.R) (htB : t ∈ B) : t ∈ equalizerSubalgebra π π' := by
  obtain ⟨b', hb'D, hm, htb⟩ := Z.den.2 t ht
  refine mem_equalizerSubalgebra_of_mul_mem π π' htB (hD hb'D) (hD htb) (fun hg' => ?_)
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra π π').1 (hD hb'D)
  rw [e, h']
  exact apply_ne_zero_of_isMonomial Z.R₁ (chart_le_productChartRing Z) (inv_mem_productChartRing Z.R₁) π₁ hπ₁ _ hm

variable {A : Subalgebra k Ω}

theorem hom_extendedEmbedding_eq_letterMove [CompleteSpace Ω] [IsAlgClosed Ω] (Z : LaterGaussExtension Y) (hA : ContainsPushedGenerators Y A) (g : Ω ≃ₐ[k] Ω)
    (hg2 : ∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) {Hs : Set Ω}
    (Γ : Algebra.adjoin k Hs →ₐ[k] Ω) (χ : A →+* Ω)
    (hΓ : ∀ (h : Algebra.adjoin k Hs) F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F → F (A.val : A →+* Ω) = g h → F χ = Γ h)
    (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (h1 : ∀ r : chartSubring X.C₂, χ (chartSubringHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩)
    (h2 : ∀ i, χ (scaledTranslation hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_localRing_le_productChartRing X X.ν₂.2⟩ * s i)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ X.C₁.R) (hm : Z.Qb f ∈ Algebra.adjoin k Hs) :
    Γ ⟨Z.Qb f, hm⟩ = X.mΘ true s (π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart)) ⟨f, firstChart_le_productChartRing X hf⟩ := by
  let b : chartSubring X.C₁ := ⟨⟨f, MonomialElements.mem_of_mem_localRing X.C₁ hf⟩, hf⟩
  have e := hΓ ⟨Z.Qb f, hm⟩ (pulledBackFunction hA b) ⟨_, isHenselianFunctionWithResidue_pulledBackFunction Z hA b⟩ (algEquiv_extendedEmbedding_eq_pulledBackFunction Z hA g hg2 b f rfl).symm
  rw [← e, pulledBackFunction_apply_eq_letterMove hA χ π₂ hπ₂ s hs h1 h2 b]

end
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
