import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NonunitCoeffSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallAtPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallPresentationGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isPureTranscendentalGeneratedBy_single (i : K →ₐ[k] K') (T : K') (h1 : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (h2 : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) : IsPureTranscendentalGeneratedBy i ![T] := by
  have e : (![T] : Fin 1 → K') = (fun _ : Unit => T) ∘ (fun _ => ()) := by
    funext a
    fin_cases a
    rfl
  have hr : Set.range (![T] : Fin 1 → K') = Set.range (fun _ : Unit => T) := by
    ext x
    simp
  refine ⟨?_, by rw [hr]; exact h2⟩
  rw [e]
  exact h1.comp _ (fun a b _ => Subsingleton.elim a b)

theorem pullback_subset_and_exists_ne_zero (hb : CommutativeAlgebra.SpecLocalizationProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K}
    (hJ : IsCoherentIdealSheaf W J) {R R₁ : Subalgebra vk.integer K} (hR₁ : R₁ ∈ W) (hloc : CommutativeAlgebra.IsLocalSubalgebra R) (hd : Dominates R R₁) :
    pullback W J R ⊆ R ∧ ∃ f ∈ pullback W J R, f ≠ 0 := by
  rw [hI.pull_at hW hR₁ hloc hd]
  obtain ⟨hsub, -, -, -, -, -, f, hf, hf0⟩ := exists_finite_generators_of_isCoherentIdealSheaf hI hW hJ hR₁
  exact ⟨CubeMonomials.span_subset_of_subset R R le_rfl _ (hsub.trans hd.1), f, Submodule.subset_span hf, hf0⟩

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A B : CubeTowers.LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K}

theorem exists_subst_isBallPresentation_eq (hb : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hNormalizedBlowupProperties : CommutativeAlgebra.NormalizedBlowupProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk)
    (hBallPresentationProperties : BallPresentationProperties vk) (hset : CubeTowers.IsBallLocalization A B i T N s V C c J') {z : Subalgebra vk.integer B.K} (hz : z ∈ C.X)
    {p : LocalPresentation vk B.K} (hp : IsBallPresentationAt i A.boundaryIdeal V ![T] T z p) {y : Subalgebra vk.integer A.K} (hy : y ∈ V)
    (hdy : Dominates z (y.map (i.restrictScalars vk.integer))) {p₀ : LocalPresentation vk B.K} (hp₀ : IsBallPresentation i A.boundaryIdeal y ![T] T p₀) :
    ∃ (M : ℕ) (c' : Fin p.N → MvPowerSeries (Fin M) B.K) (c₁ : Fin M → MvPowerSeries (Fin p₀.N) B.K),
      HasCoeffsInWithoutConstant (z : Set B.K) c' ∧ HasCoeffsInWithoutConstant (z : Set B.K) c₁ ∧ ∀ f, p₀.τ f = subst c₁ (subst c' (p.τ f)) := by
  obtain ⟨-, R, hR, hdR, p'', hp'', cc, hrep, hpc⟩ := hp
  have hloc : CommutativeAlgebra.IsLocalSubalgebra z := (hb.pt (isPoint_of_mem hV C.var hz)).1
  have hvar : IsSeparatedVariety (normalizedBlowup A.F.X s) := (hNormalizedBlowupProperties.var A.F.var hset.st.1.1).1
  have hRy : R = y := hV.dom_eq hvar (hset.op.1 hR) (hset.op.1 hy) (CubeMonomials.isLocalSubalgebra_comap i z hloc)
    (CubeMonomials.dominates_comap i R z hdR) (CubeMonomials.dominates_comap i y z hdy)
  subst hRy
  have hpt : CommutativeAlgebra.IsPoint R := isPoint_of_mem hV hvar (hset.op.1 hR)
  have hRloc : CommutativeAlgebra.IsLocalSubalgebra R := (hb.pt hpt).1
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd₁⟩ := hset.op.1 hR
  obtain ⟨hπR, hπ0⟩ := pullback_subset_and_exists_ne_zero hb hI A.F.var A.F.idl hR₁ hRloc hd₁
  obtain ⟨cR, e'', hb''⟩ := (hBallPresentationProperties.pres_iff i T A.boundaryIdeal R p'').1 hp''
  obtain ⟨c0, e0, hb0⟩ := (hBallPresentationProperties.pres_iff i T A.boundaryIdeal R p₀).1 hp₀
  obtain ⟨τ'', hL''⟩ := (hBallPresentationProperties.pt A.boundaryIdeal R cR hpt hπR hπ0).1
  obtain ⟨τ0, hL0⟩ := (hBallPresentationProperties.pt A.boundaryIdeal R c0 hpt hπR hπ0).1
  have hvars : IsPureTranscendentalGeneratedBy i ![T] := isPureTranscendentalGeneratedBy_single i T hset.cube.indep hset.cube.gen
  obtain ⟨hEK, hEK'⟩ := ExistsBallFamily.essFiniteType_of_isPureTranscendentalGeneratedBy i hvars hpt
  obtain ⟨c₁, hc₁, hc₁e⟩ := hBallPresentationProperties.rel i T A.boundaryIdeal R z _ _ τ'' _ _ τ0 p'' p₀ e'' e0 hvars hEK hEK' hL'' hL0 hb'' hb0 hdR.1
    (AgreementModNonunits.mem_of_isBallLocalization hb hset hz)
  obtain ⟨hcc0, hN, hdet⟩ := hrep
  obtain ⟨c', hc', hinv⟩ := hPowerSeriesExtension.inv cc (Fin.cast hN.symm) (fun a => ⟨(hcc0 a).1, (hcc0 a).2.1⟩) hdet
  refine ⟨p''.N, c', c₁, hc', fun a => ⟨(hc₁.1 a).1, (hc₁.1 a).2.1⟩, fun f => ?_⟩
  rw [hpc f, hinv, hc₁e f]

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallPresentationGenerators
