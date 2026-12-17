import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DoubleSubstitutionCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isAlgIndepGenerators_single (i : K →ₐ[k] K') (T : K') (h1 : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (h2 : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) : IsAlgIndepGenerators i ![T] := by
  have e : (![T] : Fin 1 → K') = (fun _ : Unit => T) ∘ (fun _ => ()) := by
    funext a; fin_cases a; rfl
  have hr : Set.range (![T] : Fin 1 → K') = Set.range (fun _ : Unit => T) := by
    ext x; simp
  refine ⟨?_, by rw [hr]; exact h2⟩
  rw [e]
  exact h1.comp _ (fun a b _ => Subsingleton.elim a b)

theorem pullback_subset_and_exists_ne_zero (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal W J) {R R₁ : Subalgebra k K} (hR₁ : R₁ ∈ W) (hloc : BirationalSubalgebras.IsLocalSubalgebra R) (hd : Dominates R R₁) :
    pullback W J R ⊆ R ∧ ∃ f ∈ pullback W J R, f ≠ 0 := by
  rw [hI.pull_at hW hR₁ hloc hd]
  obtain ⟨hsub, -, -, -, -, -, f, hf, hf0⟩ := subset_and_exists_finite_generators hI hW hJ hR₁
  exact ⟨CubePullbackMonomials.spanIn_subset_of_le R R le_rfl _ (hsub.trans hd.1), f, Submodule.subset_span hf, hf0⟩

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : BallAppending.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem exists_subst_expansion_eq_of_isBallPresentation (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k)
    (hBallTranslationProperties : BallTranslationProperties k) (hset : BallAppending.IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K} (hz : z ∈ C.X)
    {p : LocalPresentation k B.K} (hp : IsBallPresentationAt i A.boundaryIdeal V ![T] T z p) {y : Subalgebra k A.K} (hy : y ∈ V)
    (hdy : Dominates z (y.map i)) {p₀ : LocalPresentation k B.K} (hp₀ : IsBallPresentation i A.boundaryIdeal y ![T] T p₀) :
    ∃ (M : ℕ) (c' : Fin p.N → MvPowerSeries (Fin M) B.K) (c₁ : Fin M → MvPowerSeries (Fin p₀.N) B.K),
      HasZeroConstantCoeffIn (z : Set B.K) c' ∧ HasZeroConstantCoeffIn (z : Set B.K) c₁ ∧ ∀ f, p₀.τ f = subst c₁ (subst c' (p.τ f)) := by
  obtain ⟨-, R, hR, hdR, p'', hp'', cc, hrep, hpc⟩ := hp
  have hloc : BirationalSubalgebras.IsLocalSubalgebra z := (hb.pt (isPoint_of_mem hV C.var hz)).1
  have hvar : IsNormalSeparatedVariety (normalizedBlowup A.F.X s) := (hNormalizedBlowupProperties.var A.F.var hset.st.1.1).1
  have hRy : R = y := hV.dom_eq hvar (hset.op.1 hR) (hset.op.1 hy) (CubePullbackMonomials.isLocal_comap i z hloc)
    (CubePullbackMonomials.dominates_comap i R z hdR) (CubePullbackMonomials.dominates_comap i y z hdy)
  subst hRy
  have hpt : BirationalSubalgebras.IsPoint R := isPoint_of_mem hV hvar (hset.op.1 hR)
  have hRloc : BirationalSubalgebras.IsLocalSubalgebra R := (hb.pt hpt).1
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd₁⟩ := hset.op.1 hR
  obtain ⟨hπR, hπ0⟩ := pullback_subset_and_exists_ne_zero hb hI A.F.var A.F.idl hR₁ hRloc hd₁
  obtain ⟨cR, e'', hb''⟩ := (hBallTranslationProperties.pres_iff i T A.boundaryIdeal R p'').1 hp''
  obtain ⟨c0, e0, hb0⟩ := (hBallTranslationProperties.pres_iff i T A.boundaryIdeal R p₀).1 hp₀
  obtain ⟨τ'', hL''⟩ := (hBallTranslationProperties.pt A.boundaryIdeal R cR hpt hπR hπ0).1
  obtain ⟨τ0, hL0⟩ := (hBallTranslationProperties.pt A.boundaryIdeal R c0 hpt hπR hπ0).1
  have hvars : IsAlgIndepGenerators i ![T] := isAlgIndepGenerators_single i T hset.cube.indep hset.cube.gen
  obtain ⟨c₁, hc₁, hc₁e⟩ := hBallTranslationProperties.rel i T A.boundaryIdeal R z _ _ τ'' _ _ τ0 p'' p₀ e'' e0 hvars hL'' hL0 hb'' hb0 hdR.1
    (CongruenceModNonUnits.mem_of_isBallLocalization hb hset hz)
  obtain ⟨hcc0, hN, hdet⟩ := hrep
  obtain ⟨c', hc', hinv⟩ := hPowerSeriesHomExtensionLaws.inv cc (Fin.cast hN.symm) hcc0 hdet
  refine ⟨p''.N, c', c₁, hc', hc₁.1, fun f => ?_⟩
  rw [hpc f, hinv, hc₁e f]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
