import Foliation.AllRanks.Local.Slicing.EnlargementTransferParts

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Slicing Algebra

section Enl2

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

theorem coeffField_finite_and_eps_extends_of_isFiniteResidueEnlargement {C : RationalChart D} {κ₂ : IntermediateField k E} {R₂ : Subalgebra k E} {hR : C.R ≤ R₂}
    {eps₂ : R₂ →ₐ[k] Ω} (hE : IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂)) :
    (∃ h : C.κ ≤ κ₂, FiniteDimensional C.κ (IntermediateField.extendScalars h)) ∧
      ∀ z : C.R, eps₂ (Subalgebra.inclusion hR z) = C.toAmbient z := by
  classical
  obtain ⟨κ₃, R₃, hR₃, eps₃, heq, hfin, hext⟩ := hE
  have hκ : κ₃ = κ₂ := congrArg RationalChart.κ heq.symm
  subst hκ
  have hRR : R₃ = R₂ := congrArg RationalChart.R heq.symm
  subst hRR
  refine ⟨hfin, fun z => ?_⟩
  have := congrArg (fun C' : RationalChart D => C'.epsExtended ((z : C.R) : E)) heq
  rw [RationalChart.epsExtended, RationalChart.epsExtended, dif_pos (show ((z : C.R) : E) ∈ (enlargeResidueField C κ₃ R₃ hR eps₂).R from hR z.2),
    dif_pos (show ((z : C.R) : E) ∈ (enlargeResidueField C κ₃ R₃ hR₃ eps₃).R from hR₃ z.2)] at this
  rw [← hext z]
  exact this

variable {n ρ : ℕ} {C : RationalChart D} {X : Derivation k E E} {al : Fin D.numBoundary → ℤ} {cg : Fin C.r → ℤ} {p0 : Fin C.c}
  {κ₂ : IntermediateField k E} {R₂ : Subalgebra k E} {hR : C.R ≤ R₂} {eps₂ : R₂ →ₐ[k] Ω}

theorem slicingHypotheses_enlarge (hS : SlicingHypotheses n ρ D C X al cg p0) (hE : IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂))
    (hrat₂ : (enlargeResidueField C κ₂ R₂ hR eps₂).IsOfRationalType) : SlicingHypotheses n ρ D (enlargeResidueField C κ₂ R₂ hR eps₂) X al cg p0 := by
  have hac : IsAlgClosed E := hS.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity.isAlgClosed
  obtain ⟨-, hext⟩ := coeffField_finite_and_eps_extends_of_isFiniteResidueEnlargement hE
  have hb := enlarge_isLocalIndEtaleOver_and_derivation_mem C κ₂ R₂ hR eps₂ hac hS.isOfRationalType hE hrat₂
  obtain ⟨hXR1, hXR2⟩ := hS.scaled_isLogDerivation
  have hk : ∀ c ∈ C.κ, c ∈ C.R := hS.isOfRationalType.1.isHenselizationAtOrigin.1
  refine ⟨hS.two_le_dim, hS.ρ1, hS.satisfiesConditionsWithoutDensity, hS.standingConventions, hrat₂, hS.isHomogeneous, hS.isFoliationLogDerivation, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact hb.2 (C.laurentMonomial (-cg) • X) (fun j => hR (hXR1 _ (hk _ (hS.isOfRationalType.1.transcendenceBasis_mem j))))
      (fun v => hR (hXR1 _ (C.vars v).2))
  · intro i
    obtain ⟨w, hw, hw'⟩ := hXR2 i
    refine ⟨w, hR hw, ?_⟩
    rw [chartBoundary_enlarge_eq_chartBoundary]
    exact hw'
  · exact isUnitIn_mono hR hS.scaled_apply_isUnit
  · intro ha a' ha' hne
    obtain ⟨w, hw, b, hb1, hb2⟩ := hS.centre_separated ha a' ha' hne
    refine ⟨Subalgebra.inclusion hR w, hw.map _, b, hb1, ?_⟩
    rw [monomialValue_enlarge (κ₂ := κ₂) hext]
    exact le_of_le_of_eq hb2 (monomialValue_enlarge (κ₂ := κ₂) hext (C.radiusExponent p0)).symm

theorem chartPresentationFacts_enlarge (hS : SlicingHypotheses n ρ D C X al cg p0) {A1 : Subalgebra k E} (hP : ChartPresentationFacts C A1)
    (hE : IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂)) (hrat₂ : (enlargeResidueField C κ₂ R₂ hR eps₂).IsOfRationalType)
    (h1 : IsLocalIndEtaleOver ((enlargeResidueField C κ₂ R₂ hR eps₂).R ⊓ ((IntermediateField.adjoin D.K
      ({z : E | z ^ (enlargeResidueField C κ₂ R₂ hR eps₂).chartRootOrder = 1} ∪ Set.range (chartBoundary (enlargeResidueField C κ₂ R₂ hR eps₂)))).restrictScalars
        k).toSubalgebra) (enlargeResidueField C κ₂ R₂ hR eps₂).R) :
    ChartPresentationFacts (enlargeResidueField C κ₂ R₂ hR eps₂) A1 ∧ chartIntersectBase (enlargeResidueField C κ₂ R₂ hR eps₂) = chartIntersectBase C := by
  have hac : IsAlgClosed E := hS.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity.isAlgClosed
  have hind := (enlarge_isLocalIndEtaleOver_and_derivation_mem C κ₂ R₂ hR eps₂ hac hS.isOfRationalType hE hrat₂).1
  haveI : IsLocalRing C.R := isLocalRing_of_isHenselizationAtOrigin hS.isOfRationalType.1.isHenselizationAtOrigin
  haveI : IsLocalRing R₂ := isLocalRing_of_isHenselizationAtOrigin hrat₂.1.isHenselizationAtOrigin
  have hO1 : chartIntersectBase (enlargeResidueField C κ₂ R₂ hR eps₂) = chartIntersectBase C :=
    o1_enlarge hind hS.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity.K_eq_fractions hS.isOfRationalType.1.A_subset_R
  obtain ⟨-, h2, h3, h4, h5, h6, ⟨M, hM, hMi, hML⟩, h8⟩ := hP
  refine ⟨⟨h1, ?_, h3, ?_, h5, h6, ⟨M, hM, fun a => ?_, ?_⟩, fun z hz => ?_⟩, hO1⟩
  · have hbF : chartBoundaryFin (enlargeResidueField C κ₂ R₂ hR eps₂) = chartBoundaryFin C := by
      funext i; unfold chartBoundaryFin; rw [chartBoundary_enlarge_eq_chartBoundary]; rfl
    rw [hO1, hbF]; exact h2
  · rw [hO1]; exact h4
  · rw [hMi a]
    have haR : (a : E) ∈ C.R := (h4 a.2).1
    show (↑a ∈ C.R ∧ ¬IsUnitIn C.R ↑a) ↔ (↑a ∈ R₂ ∧ ¬IsUnitIn R₂ ↑a)
    rw [isUnitIn_iff_of_isLocalIndEtaleOver hR hind haR]
    exact ⟨fun h => ⟨hR h.1, h.2⟩, fun h => ⟨haR, h.2⟩⟩
  · rw [hO1]; exact hML
  · rw [hO1] at hz
    obtain ⟨f, g, hg0, hfg, hu⟩ := h8 z hz
    exact ⟨f, g, hg0, hfg, isUnitMulMonomial_enlarge C κ₂ R₂ hR eps₂ hu⟩

end Enl2

end Foliation.AllRanks.Local.Slicing
