import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictedFamilyCorrespondence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {X : BirationalSpace k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

lemma monomials_congr {π₁ π₂ : IdealSheaf k K} {R : Subalgebra k K} (h : π₁ R = π₂ R) : monomials π₁ R = monomials π₂ R := by
  simp [monomials, h]

lemma restrictFamily_stable (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hV : VarietyProperties k)
    (hIc : IntegralClosureProperties k) (hId : IdealSheafProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') {j : ℕ} (F' : TorusVarietyWithBoundary k K' j)
    (hX' : F'.X = restrictSpace X ρ) (φ : IdealSheaf k K) (hπ' : F'.π = restrictIdeal X ρ φ) (hst : m.StabilizesIdeal X φ)
    (hpr : ∀ R ∈ X, IsPrincipalAt φ R) :
    (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX').StabilizesIdeal F'.X (pullback F'.X F'.π) := by
  obtain ⟨hvar, -, -, -, h5, -⟩ := hRB X ξ ρ hX hξ hρ
  intro R' hR' p' hp' f hf
  rw [hId.pull_self F'.var F'.idl hR'] at hf ⊢
  have hR'' : R' ∈ restrictSpace X ρ := hX' ▸ hR'
  obtain ⟨R, hBel, -⟩ := id hR''
  obtain ⟨i, rfl, hRi, hR'i⟩ := exists_eq_restrictPres_of_mem_restrictFamily hB hK hAlg hI hRB hV hX hξ hρ m hex F'.X hX' hR'' hBel hp'
  have hloc : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem hB hV hvar hR''
  have h5' : F'.π R' = spanIn R' (residueImageSet ρ (φ R)) := by rw [hπ']; exact h5 φ R' R hloc hBel
  rw [h5'] at hf ⊢
  have hkR' : Preserves (restrictPres m hex i).τ R' :=
    hK.kloc _ (isConstantCoeffSection_expansion _) (preserves_restrictPres_normalization hB hK hI hRB hX hξ hρ m hex i) (hB.spec_iff.1 hR'i).2
  have hgen : ∀ g ∈ residueImageSet ρ (φ R), HasCoeffsIn (spanIn R' (residueImageSet ρ (φ R))) ((restrictPres m hex i).τ g) := by
    rintro g ⟨f, hfφ, rfl⟩
    have h1 : HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (φ R)) ((m.p i.1).τ f) :=
      hst R hBel.1 (m.p i.1) (presentation_mem_presentationsAt_of_mem_spec m i.1 hRi) f hfφ
    obtain ⟨g0, hg0⟩ := hpr R hBel.1
    have hicl : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (φ R) = φ R := by
      rw [hg0, (hIc.span (R := R) (I := {g0})).2.1, hIc.princ (isNormal_of_mem hB hV hX hBel.1)]
    rw [hicl] at h1
    intro d
    exact Submodule.subset_span (hI.coef ξ ρ (m.p i.1) (restrictPres m hex i) (φ R) f (inducesPresentation_restrictPres m hex i) h1 d)
  have h2 := hK.kspan _ hkR' hgen f hf
  intro d
  exact (hIc.span (R := R') (I := spanIn R' (residueImageSet ρ (φ R)))).2.2.1 (Submodule.subset_span (h2 d))

lemma restrictFamily_radius_mem_monomials (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hV : VarietyProperties k)
    (hId : IdealSheafProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') {j : ℕ} (F' : TorusVarietyWithBoundary k K' j)
    (hX' : F'.X = restrictSpace X ρ) (φ π : IdealSheaf k K) (hπ' : F'.π = restrictIdeal X ρ φ)
    (hpull : ∀ R ∈ X, pullback X π R = π R)
    (hmono : ∀ R' ∈ restrictSpace X ρ, ∀ R, LiesOverInClosure X ρ R' R → ∀ a : ξ, (a : K) ∈ monomials π R → ρ a ≠ 0 →
      ρ a ∈ monomials (restrictIdeal X ρ φ) R')
    (hrad : ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ spec (m.A i), (m.p i).T ∈ monomials (pullback X π) R) :
    ∀ i, ((restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX').p i).T = 0 ∨
      ∀ R' ∈ spec ((restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX').A i),
        ((restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX').p i).T ∈ monomials (pullback F'.X F'.π) R' := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  intro i
  have hc := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  obtain ⟨-, -, ⟨hT, e⟩, -⟩ := inducesPresentation_restrictPres m hex i
  show (restrictPres m hex i).T = 0 ∨ ∀ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ (m.A i.1))),
    (restrictPres m hex i).T ∈ monomials (pullback F'.X F'.π) R'
  rw [e]
  by_cases h0 : ρ ⟨_, hT⟩ = 0
  · exact Or.inl h0
  rcases hrad i.1 with h | h
  · left
    have : (⟨(m.p i.1).T, hT⟩ : ξ) = 0 := Subtype.ext h
    rw [this, map_zero]
  right
  intro R' hR'
  obtain ⟨hR'', R, hRi, hBel⟩ := (hc.2.2.1 R').1 hR'
  have hMemVar : R' ∈ F'.X := hX' ▸ hR''
  rw [monomials_congr (hId.pull_self F'.var F'.idl hMemVar), hπ']
  refine hmono R' hR'' R hBel ⟨_, hT⟩ ?_ h0
  rw [← monomials_congr (hpull R hBel.1)]
  exact h R hRi

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
