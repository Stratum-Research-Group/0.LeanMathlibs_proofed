import Foliation.AllRanks.Local.Slicing.HenselizationComparisonInValuationRing

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing Curves.Local.Derivations

section Transfer

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D) (κ₂ : IntermediateField k E) (R₂ : Subalgebra k E) (hR : C.R ≤ R₂)
  (eps₂ : R₂ →ₐ[k] Ω)

theorem laurentMonomial_enlarge (b : Fin C.r → ℤ) : (enlargeResidueField C κ₂ R₂ hR eps₂).laurentMonomial b = C.laurentMonomial b := rfl

theorem monomial_enlarge (b : Fin C.r → ℕ) : (enlargeResidueField C κ₂ R₂ hR eps₂).monomial b = C.monomial b := rfl

theorem vars_enlarge (v : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) :
    (((enlargeResidueField C κ₂ R₂ hR eps₂).vars v : R₂) : E) = ((C.vars v : C.R) : E) := by
  rcases v with i | i | p <;> rfl

theorem chartBoundary_enlarge_eq_chartBoundary : chartBoundary (enlargeResidueField C κ₂ R₂ hR eps₂) = chartBoundary C := by
  funext b; rcases b with i | i <;> rfl

theorem isUnit_subalgebraInclusion_of_isUnit {z : C.R} (hz : IsUnit z) : IsUnit (Subalgebra.inclusion hR z) := hz.map _

theorem isUnitMulMonomial_enlarge {z : E} (h : C.IsUnitMulMonomial z) : (enlargeResidueField C κ₂ R₂ hR eps₂).IsUnitMulMonomial z := by
  obtain ⟨w, hw, b, hb⟩ := h
  exact ⟨Subalgebra.inclusion hR w, isUnit_subalgebraInclusion_of_isUnit C R₂ hR hw, b, hb⟩

theorem isUnitMulLaurentMonomial_enlarge {z : E} (h : C.IsUnitMulLaurentMonomial z) : (enlargeResidueField C κ₂ R₂ hR eps₂).IsUnitMulLaurentMonomial z := by
  obtain ⟨w, hw, b, hb⟩ := h
  exact ⟨Subalgebra.inclusion hR w, isUnit_subalgebraInclusion_of_isUnit C R₂ hR hw, b, hb⟩

theorem memLocalizationAwayXPrime_enlarge {z : E} (h : C.MemLocalizationAwayXPrime z) : (enlargeResidueField C κ₂ R₂ hR eps₂).MemLocalizationAwayXPrime z := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, hR hN⟩

theorem isAdmissibleQuotient_enlarge {z : E} (h : C.IsAdmissibleQuotient z) : (enlargeResidueField C κ₂ R₂ hR eps₂).IsAdmissibleQuotient z := by
  obtain ⟨f, g, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨f, g, h1, h2, h3, h4, h5, isUnitMulMonomial_enlarge C κ₂ R₂ hR eps₂ h6⟩

variable {C κ₂ R₂ hR eps₂}
variable (hext : ∀ z : C.R, eps₂ (Subalgebra.inclusion hR z) = C.toAmbient z)
include hext

theorem valuation_eps_enlarge_eq_lat (i : Fin C.r) : addValReal (eps₂ (Subalgebra.inclusion hR (C.monomialParam i))) = C.valuationXPrime i := by
  rw [hext]; rfl

theorem monomialValue_enlarge (b : Fin C.r → ℤ) : monomialValue (enlargeResidueField C κ₂ R₂ hR eps₂) b = monomialValue C b := by
  show ∑ j, (b j : ℝ) * addValReal (eps₂ (Subalgebra.inclusion hR (C.monomialParam j))) = ∑ j, (b j : ℝ) * C.valuationXPrime j
  simp only [valuation_eps_enlarge_eq_lat hext]

theorem epsExtended_enlarge {z : E} (hz : z ∈ C.R) : (enlargeResidueField C κ₂ R₂ hR eps₂).epsExtended z = C.epsExtended z := by
  classical
  have h2 : z ∈ R₂ := hR hz
  show (if h : z ∈ R₂ then eps₂ ⟨z, h⟩ else 0) = (if h : z ∈ C.R then C.toAmbient ⟨z, h⟩ else 0)
  rw [dif_pos h2, dif_pos hz]
  exact hext ⟨z, hz⟩

theorem hasValueLatticeBasis_enlarge (hA : C.MonomialCondition) : (enlargeResidueField C κ₂ R₂ hR eps₂).MonomialCondition := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hA
  have hl : (fun i : Fin C.r => addValReal (eps₂ (Subalgebra.inclusion hR (C.monomialParam i)))) = C.valuationXPrime :=
    funext fun i => valuation_eps_enlarge_eq_lat hext i
  refine ⟨h1, h2, h3, fun (i : Fin C.r) => ?_, fun (i : Fin C.r) => ?_, ?_, fun γ hγ => ?_, fun a ha => ?_, fun a ha => ?_, h10⟩
  · show eps₂ (Subalgebra.inclusion hR (C.monomialParam i)) ≠ 0
    rw [hext]; exact h4 i
  · show addValReal (eps₂ (Subalgebra.inclusion hR (C.monomialParam i))) ∈ _
    rw [valuation_eps_enlarge_eq_lat hext]; exact h5 i
  · show LinearIndependent ℤ (fun i : Fin C.r => addValReal (eps₂ (Subalgebra.inclusion hR (C.monomialParam i))))
    rw [hl]; exact h6
  · obtain ⟨c, hc1, hc2⟩ := h7 γ hγ
    refine ⟨c, hc1, ?_⟩
    show γ = ∑ i, (c i : ℝ) * addValReal (eps₂ (Subalgebra.inclusion hR (C.monomialParam i)))
    simp only [valuation_eps_enlarge_eq_lat hext]
    exact hc2
  · exact isUnitMulMonomial_enlarge C κ₂ R₂ hR eps₂ (h8 a ha)
  · obtain ⟨g, hg⟩ := h9 a ha
    exact ⟨Subalgebra.inclusion hR g, hg⟩

omit hext in
theorem hasTriangularPresentation_enlarge (hB : C.CoordinateCondition) : (enlargeResidueField C κ₂ R₂ hR eps₂).CoordinateCondition := by
  intro p
  obtain ⟨h1, h2, h3⟩ := hB p
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h | ⟨h3, h4, h5, h6, h7, h8, h9, h10⟩
  · exact Or.inl h
  · refine Or.inr ⟨h3, h4, h5, h6, h7, fun a' ha' => memLocalizationAwayXPrime_enlarge C κ₂ R₂ hR eps₂ (h8 a' ha'),
      isUnitMulLaurentMonomial_enlarge C κ₂ R₂ hR eps₂ h9, fun a' ha' a'' ha'' hne => ?_⟩
    obtain ⟨hu, hor⟩ := h10 a' ha' a'' ha'' hne
    refine ⟨isUnitMulLaurentMonomial_enlarge C κ₂ R₂ hR eps₂ hu, ?_⟩
    rcases hor with h | h
    · exact Or.inl (hR h)
    · exact Or.inr (hR h)

omit hext in
theorem quotientCondition_enlarge (hQ : C.QuotientCondition) : (enlargeResidueField C κ₂ R₂ hR eps₂).QuotientCondition := by
  obtain ⟨h1, h2, h3, h4⟩ := hQ
  exact ⟨fun j => isAdmissibleQuotient_enlarge C κ₂ R₂ hR eps₂ (h1 j), fun j => isAdmissibleQuotient_enlarge C κ₂ R₂ hR eps₂ (h2 j),
    fun p hp i => isAdmissibleQuotient_enlarge C κ₂ R₂ hR eps₂ (h3 p hp i), fun p => isAdmissibleQuotient_enlarge C κ₂ R₂ hR eps₂ (h4 p)⟩

omit hext in
theorem containsRootsOfUnity_enlarge (hκ : C.κ ≤ κ₂) (hS : C.ContainsRootsOfUnity) : (enlargeResidueField C κ₂ R₂ hR eps₂).ContainsRootsOfUnity := by
  obtain ⟨h1, ζ, hζ, h2⟩ := hS
  exact ⟨h1, ζ, hκ hζ, h2⟩

theorem isChart_enlarge (hc : C.IsChart) (hκ : C.κ ≤ κ₂)
    (hfin : ∃ h : IntermediateField.adjoin k (Set.range C.transcendenceBasis) ≤ κ₂,
      FiniteDimensional (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) (IntermediateField.extendScalars h))
    (hens : IsHenselizationAtOrigin κ₂ R₂ (enlargeResidueField C κ₂ R₂ hR eps₂).vars)
    (hint : ∀ z, ‖eps₂ z‖ ≤ 1) (hloc : ∀ z, ¬ IsUnit z ↔ ‖eps₂ z‖ < 1) :
    (enlargeResidueField C κ₂ R₂ hR eps₂).IsChart := by
  refine ⟨fun j => hκ (hc.transcendenceBasis_mem j), hc.transcendenceBasis_algebraicIndependent, hfin, hens, hc.trdeg_eq, hc.r_eq_finrank_divisibleValueGroup, fun a ha ha1 => ?_,
    fun a => hR (hc.A_subset_R a), fun i => hR (hc.n_mem i), hint, hloc, fun a h => ?_⟩
  · obtain ⟨Q, hQ0, hQc, hQ⟩ := hc.residue_isAlgebraic a ha ha1
    refine ⟨Q, hQ0, fun i => hκ (hQc i), ?_⟩
    have hQR : ∀ i, Q.coeff i ∈ C.R := fun i => hc.isHenselizationAtOrigin.1 _ (hQc i)
    have e : Q.sum (fun i q => (enlargeResidueField C κ₂ R₂ hR eps₂).epsExtended q * a ^ i) =
        Q.sum (fun i q => C.epsExtended q * a ^ i) := by
      apply Finset.sum_congr rfl
      intro i _
      show (enlargeResidueField C κ₂ R₂ hR eps₂).epsExtended (Q.coeff i) * a ^ i = C.epsExtended (Q.coeff i) * a ^ i
      rw [epsExtended_enlarge hext (hQR i)]
    rw [e]; exact hQ
  · have h' : (a : E) ∈ C.R := hc.A_subset_R a
    have : (⟨(a : E), h⟩ : R₂) = Subalgebra.inclusion hR ⟨a, h'⟩ := rfl
    show eps₂ ⟨(a : E), h⟩ = D.ρ a
    rw [this, hext]
    exact hc.toAmbient_A a h'

theorem isOfRationalType_enlarge (hrat : C.IsOfRationalType) (hκ : C.κ ≤ κ₂)
    (hfin : ∃ h : IntermediateField.adjoin k (Set.range C.transcendenceBasis) ≤ κ₂,
      FiniteDimensional (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) (IntermediateField.extendScalars h))
    (hens : IsHenselizationAtOrigin κ₂ R₂ (enlargeResidueField C κ₂ R₂ hR eps₂).vars)
    (hint : ∀ z, ‖eps₂ z‖ ≤ 1) (hloc : ∀ z, ¬ IsUnit z ↔ ‖eps₂ z‖ < 1) :
    (enlargeResidueField C κ₂ R₂ hR eps₂).IsOfRationalType :=
  ⟨isChart_enlarge hext hrat.1 hκ hfin hens hint hloc, hasValueLatticeBasis_enlarge hext hrat.2.1, hasTriangularPresentation_enlarge hrat.2.2.1,
    quotientCondition_enlarge hrat.2.2.2.1, containsRootsOfUnity_enlarge hκ hrat.2.2.2.2⟩

end Transfer

end Foliation.AllRanks.Local.Slicing
