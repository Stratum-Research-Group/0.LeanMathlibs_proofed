import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartAtCenterOfRationalRank
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAlgebraicIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SpecializationMemHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionValuesInHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsLocalHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem le_rationalRank_of_valuesMulIndependent [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω)) {L : IntermediateField k Ω}
    (hL : Algebra.EssFiniteType k L) {m : ℕ} (x : Fin m → Ω) (hx : ValuesMulIndependent k (normValuation Ω) x)
    (halg : ∀ i, IsAlgebraic L (x i)) : m ≤ rationalRank k (restrictValuation (normValuation Ω) L) := by
  have hE : Algebra.EssFiniteType k (adjoinParams L x) := AdjoinParams.essFiniteType_adjoinParams hL x
  have hle : adjoinParams L x ≤ (algebraicClosure L Ω).restrictScalars k := by
    apply sup_le
    · intro l hl
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨l, hl⟩ : L)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact halg i
  have hsub : ∀ a ∈ adjoinParams L x, IsAlgebraic L a := by
    intro a ha
    have := hle ha
    rwa [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at this
  have hS := ((HenselianValuations.HenselizationAndKrasner.rationalRankResidueTrdegProperties hw) L (adjoinParams L x) le_sup_left).1 (fun a ha ha0 =>
    ⟨a, (hsub a ha).isIntegral, by rw [sub_self, map_zero]; exact (Valuation.pos_iff _).2 ha0⟩)
  rw [hS.1]
  have hb := (HenselianValuations.IndependentValuesResidues.bddAbove_valuesMulIndependent_residuesAlgebraicIndependent hw (adjoinParams L x)).1
  apply le_csSup hb
  exact ⟨fun i => ⟨x i, (le_sup_right : IntermediateField.adjoin k (Set.range x) ≤ adjoinParams L x) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)⟩,
    (HenselianValuations.ValuationResidueField.valuesMulIndependent_restrictValuation_iff (adjoinParams L x) _).2 hx⟩

theorem mem_of_mem_ring {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) : ∀ f ∈ C.R, f ∈ L := by
  intro f hf
  obtain ⟨B, ⟨-, -, hfrac⟩, hR⟩ := C.aff
  have hf' : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact L.div_mem ((hfrac g).2 ⟨g, hg, 1, one_mem _, by simp⟩) ((hfrac h).2 ⟨h, hh, 1, one_mem _, by simp⟩)

theorem rationalRankOfSpecializationLeRationalRank : RationalRankOfSpecializationLeRationalRank (X := X) (Y := Y) := by
  intro Z j hj hZ A₂ C₂' A₂' hC2 c ϑ hT
  obtain ⟨hB, hc, hΩ, hk, -⟩ := hZ
  obtain ⟨hA₂, hC₂, hP, -⟩ := hC2
  have := hΩ; have := hk; have := hc
  have hw : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω) := Or.inr hB.ground
  have hHenselValues : HenselianFunctionValuesMemHenselization k Ω := henselianFunctionValuesMemHenselization_of_isGround hB.ground
  obtain ⟨hAff, -, -⟩ := isAffineModel_adjoinVars hB Z
  have hL : Algebra.EssFiniteType k (adjoinParams (adjoinParams K ![Y.u]) Z.b) := IsAffineModel.essFiniteType hAff
  have halgA : ∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ adjoinVars Z → IsAlgebraic (adjoinParams (adjoinParams K ![Y.u]) Z.b) (ϑ f) := by
    intro f hf
    exact BallPointCompatibility.isAlgebraic_of_mem_localHenselization (mem_of_mem_ring C₂') (specializationMemHenselization_of_henselianFunctionValues hHenselValues Z j hj hB hc hΩ hk A₂ C₂' A₂' hA₂ hC₂ hP c ϑ hT f hf)
  have halg : ∀ z ∈ ϑ.fieldRange, IsAlgebraic (adjoinParams (adjoinParams K ![Y.u]) Z.b) z := by
    intro z hz
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    obtain ⟨g, hg, h, hh, hgh⟩ := (hAff.2.2 (y : Ω)).1 y.2
    have hgL : g ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := (hAff.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
    have hhL : h ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := (hAff.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
    have hy : y = ⟨g, hgL⟩ / ⟨h, hhL⟩ := Subtype.ext (by rw [hgh]; rfl)
    rw [hy, map_div₀]
    have h1 := halgA ⟨g, hgL⟩ hg
    have h2 := halgA ⟨h, hhL⟩ hh
    rw [← mem_algebraicClosure_iff] at h1 h2 ⊢
    exact div_mem h1 h2
  unfold rationalRank
  apply csSup_le (show Set.Nonempty {m | ∃ x : Fin m → ϑ.fieldRange, ValuesMulIndependent k (restrictValuation (normValuation Ω) ϑ.fieldRange) x} from
    ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0⟩⟩)
  rintro m ⟨x, hx⟩
  exact le_rationalRank_of_valuesMulIndependent hw hL (fun i => (x i : Ω)) ((HenselianValuations.ValuationResidueField.valuesMulIndependent_restrictValuation_iff _ x).1 hx) (fun i => halg _ (x i).2)

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
