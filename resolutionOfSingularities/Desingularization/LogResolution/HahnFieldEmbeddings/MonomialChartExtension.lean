import Desingularization.LogResolution.HahnFieldEmbeddings.ChartSubalgebra
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem fg_adjoin_union_finite_of_isAffineModel {K : IntermediateField k Ω} (A : Subalgebra k Ω) (hA : IsAffineModel κg (normValuation Ω) K A) (t₁ t₂ t₃ : Set Ω)
    (h₁ : t₁.Finite) (h₂ : t₂.Finite) (h₃ : t₃.Finite) :
    (∀ c ∈ κg, c ∈ Algebra.adjoin k ((A : Set Ω) ∪ t₁ ∪ t₂ ∪ t₃)) ∧
      (∃ _ : ExpChar κg (ringExpChar Ω), (frobenius κg (ringExpChar Ω)).Finite) ∧
      ∃ S : Finset Ω, Algebra.adjoin k ((A : Set Ω) ∪ t₁ ∪ t₂ ∪ t₃) = Algebra.adjoin k ((κg : Set Ω) ∪ ↑S) := by
  classical
  obtain ⟨h1, h2, S, hS⟩ := hA.1
  refine ⟨fun c hc => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (h1 c hc)))), h2,
    S ∪ (h₁.union (h₂.union h₃)).toFinset, ?_⟩
  rw [union_assoc, union_assoc, Algebra.adjoin_union, Algebra.adjoin_eq, Finset.coe_union, Set.Finite.coe_toFinset,
    ← union_assoc (κg : Set Ω), Algebra.adjoin_union (s := (κg : Set Ω) ∪ ↑S), ← hS]

def IsMonomialChartExtension (κg : Subfield Ω) {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) (A₂ : Subalgebra k Ω) {jT : ℕ} (T : Fin jT → Ω)
    {K' : IntermediateField k Ω} (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ)) (C : ValuationChart (normValuation Ω) K') : Prop :=
  ∃ Z₁ : Finset Ω,
    (∀ i, ∃ γ, C.x i = laurentMonomial (Sum.elim C₀.x T) γ) ∧
    (∀ z ∈ Z₁, normValuation Ω z = 1 ∧ ∃ γ, z = laurentMonomial (Sum.elim C₀.x T) γ) ∧
    (C.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ range T ∪ range C.x ∪ (Z₁ : Set Ω))) ∧
    IsAffineModel κg (normValuation Ω) K' (Algebra.adjoin k ((A₂ : Set Ω) ∪ range T ∪ range C.x ∪ (Z₁ : Set Ω))) ∧
    C.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (range T)) ∧ C₀.R ≤ C.R ∧
    (∀ e γ, e ∈ C₀.R → normValuation Ω e = 1 → C.IsMonomial (e * laurentMonomial (Sum.elim C₀.x T) γ)) ∧
    ∀ γ ∈ Φ, ∀ e, e ∈ C₀.R → normValuation Ω e = 1 → C.IsAdaptedMonomial (e * laurentMonomial (Sum.elim C₀.x T) γ)

theorem isMonomialChartExtension_of {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) (A₂ : Subalgebra k Ω)
    (hA₂ : IsAffineModel κg (normValuation Ω) K A₂) (hC₀ : (C₀.R : Set Ω) = centerLocalization (normValuation Ω) A₂) {jT : ℕ} {T : Fin jT → Ω}
    (D : MonomialBasisChange C₀.x T) (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)
    {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K')
    (hCR : C.R = centerSubalgebra (normValuation Ω) (C₀.R ⊔ Algebra.adjoin k (range D.unitMonomial ∪ range D.shiftedSmallMonomial)))
    (hxy : C.HasParams D.shiftedSmallMonomial C₀.y)
    (hTpos : ∀ m j, 0 < D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j))
    (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ))
    (hΦ : ∀ γ ∈ Φ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → ∀ j, 0 < D.b.repr γ (Sum.inl j))
    (hz : ∀ γ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) = 1 → ∀ j, D.b.repr γ (Sum.inl j) = 0) :
    IsMonomialChartExtension κg C₀ A₂ T Φ C := by
  have hReq := centerRing_eq_centerLocalization C₀ D hu hCR hxy hTpos A₂ hC₀
  have hZ : (((finite_range D.unitMonomial).toFinset : Finset Ω) : Set Ω) = range D.unitMonomial := Set.Finite.coe_toFinset _
  unfold adjoinChartSubalgebra at hReq
  rw [← hZ] at hReq
  have hle := base_centerRing_le_centerRing C₀ D hCR
  refine ⟨(finite_range D.unitMonomial).toFinset, fun i => ?_, fun z hz => ?_, hReq,
    isAffineModel_of_eq_centerLocalization C _ (fg_adjoin_union_finite_of_isAffineModel A₂ hA₂ _ _ _ (finite_range T) (finite_range C.x)
      (Finset.finite_toSet _)) hReq, hasMonomialDenominators_sup_adjoin_tuple C₀ D hu hCR hxy hTpos A₂ hC₀, hle,
    fun e γ he he1 => isMonomial_mul_laurentMonomial C₀ D hu hCR hxy e (hle he) he1 γ,
    fun γ hγ e he he1 => isAdaptedMonomial_mul_laurentMonomial C₀ D hu hCR hxy e (hle he) he1 γ (hΦ γ hγ) (hz γ)⟩
  · have hxy' := hxy
    obtain ⟨hr, -, hx, -⟩ := hxy'
    exact ⟨_, by rw [hx, shiftedSmallMonomial_eq_laurentMonomial C₀ D hu]⟩
  · rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨l, rfl⟩ := hz
    exact ⟨D.heq1 l, D.b (Sum.inr l), rfl⟩

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
