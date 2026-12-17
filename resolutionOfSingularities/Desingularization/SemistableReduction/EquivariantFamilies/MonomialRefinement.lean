import Desingularization.SemistableReduction.EquivariantFamilies.RefinedChartRing
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem fg_adjoin_union_finite (A : Subalgebra k Ω) (hA : A.FG) (t₁ t₂ t₃ : Set Ω) (h₁ : t₁.Finite)
    (h₂ : t₂.Finite) (h₃ : t₃.Finite) : (Algebra.adjoin k ((A : Set Ω) ∪ t₁ ∪ t₂ ∪ t₃)).FG := by
  rw [union_assoc, union_assoc, Algebra.adjoin_union, Algebra.adjoin_eq]
  exact hA.sup (Subalgebra.fg_def.2 ⟨_, h₁.union (h₂.union h₃), rfl⟩)

def IsMonomialRefinement {K : IntermediateField k Ω} (C₀ : MonomialChart (normValuation Ω) K) (A₂ : Subalgebra k Ω) {jT : ℕ} (T : Fin jT → Ω)
    {K' : IntermediateField k Ω} (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ)) (C : MonomialChart (normValuation Ω) K') : Prop :=
  ∃ Z₁ : Finset Ω,
    (∀ i, ∃ γ, C.x i = laurentMonomial (Sum.elim C₀.x T) γ) ∧
    (∀ z ∈ Z₁, normValuation Ω z = 1 ∧ ∃ γ, z = laurentMonomial (Sum.elim C₀.x T) γ) ∧
    (C.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ range T ∪ range C.x ∪ (Z₁ : Set Ω))) ∧
    IsAffineModel (normValuation Ω) K' (Algebra.adjoin k ((A₂ : Set Ω) ∪ range T ∪ range C.x ∪ (Z₁ : Set Ω))) ∧
    C.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin k (range T)) ∧ C₀.R ≤ C.R ∧
    (∀ e γ, e ∈ C₀.R → normValuation Ω e = 1 → C.IsMonomial (e * laurentMonomial (Sum.elim C₀.x T) γ)) ∧
    ∀ γ ∈ Φ, ∀ e, e ∈ C₀.R → normValuation Ω e = 1 → C.IsAdaptedMonomial (e * laurentMonomial (Sum.elim C₀.x T) γ)

theorem isMonomialRefinement_of_perronBasisData {K : IntermediateField k Ω} (C₀ : MonomialChart (normValuation Ω) K) (A₂ : Subalgebra k Ω)
    (hA₂ : IsAffineModel (normValuation Ω) K A₂) (hC₀ : (C₀.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂) {jT : ℕ} {T : Fin jT → Ω}
    (D : PerronBasisData C₀.x T) (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)
    {K' : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K') {θ : Ω}
    (hCR : C.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert θ (range (refinedCoordinates C₀ D)))))
    (hxy : C.HasParameters D.shiftedSmallMonomial C₀.y)
    (hTpos : ∀ m j, 0 < D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j))
    {G : Polynomial (MvPolynomial C₀.CoordinateIndex k)} (hstd : C₀.IsStandardEtale θ G)
    (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ))
    (hΦ : ∀ γ ∈ Φ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → ∀ j, 0 < D.b.repr γ (Sum.inl j))
    (hz : ∀ γ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) = 1 → ∀ j, D.b.repr γ (Sum.inl j) = 0) :
    IsMonomialRefinement C₀ A₂ T Φ C := by
  have hReq := localRing_eq_localizationAtCenter_refinedChartRing C₀ D hu hCR hxy hTpos hstd A₂ hC₀
  have hZ : (((finite_range D.unitMonomial).toFinset : Finset Ω) : Set Ω) = range D.unitMonomial := Set.Finite.coe_toFinset _
  unfold refinedChartRing at hReq
  rw [← hZ] at hReq
  have hle := localRing_le_of_isStandardEtale C₀ D hu hCR hstd
  refine ⟨(finite_range D.unitMonomial).toFinset, fun i => ?_, fun z hz => ?_, hReq,
    isAffineModel_of_fg_of_eq_localizationAtCenter C _ (fg_adjoin_union_finite A₂ hA₂.1 _ _ _ (finite_range T) (finite_range C.x)
      (Finset.finite_toSet _)) hReq, hasMonomialDenominatorsOver_sup_adjoin_tuple C₀ D hu hCR hxy hTpos hstd A₂ hC₀, hle,
    fun e γ he he1 => isMonomial_mul_laurentMonomial C₀ D hu hCR hxy e (hle he) he1 γ,
    fun γ hγ e he he1 => isAdaptedMonomial_mul_laurentMonomial C₀ D hu hCR hxy e (hle he) he1 γ (hΦ γ hγ) (hz γ)⟩
  · have hxy' := hxy
    obtain ⟨hr, -, hx, -⟩ := hxy'
    exact ⟨_, by rw [hx, shiftedSmallMonomial_eq_laurentMonomial C₀ D hu]⟩
  · rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨l, rfl⟩ := hz
    exact ⟨D.heq1 l, D.b (Sum.inr l), rfl⟩

end Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
