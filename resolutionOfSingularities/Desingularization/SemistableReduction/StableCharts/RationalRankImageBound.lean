import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ChartPushDownOfRegularParameters
import Desingularization.SemistableReduction.StableCharts.AlgebraicIndependenceOfGaussTuple
import Desingularization.SemistableReduction.StableCharts.HenselianValuesInLocalHenselization
import Desingularization.SemistableReduction.StableCharts.HenselianValuesInHenselization
import Desingularization.SemistableReduction.StableCharts.AdjoinTupleLocalHenselization
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem le_rationalRank_of_isAlgebraic [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω)) {L : IntermediateField k Ω}
    (hL : Algebra.EssFiniteType k L) {m : ℕ} (x : Fin m → Ω) (hx : Desingularization.MultiplicativelyIndependentValues (normValuation Ω) x)
    (halg : ∀ i, IsAlgebraic L (x i)) : m ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) L) := by
  have hE : Algebra.EssFiniteType k (adjoinTuple L x) := AdjoinTupleHenselization.essFiniteType_adjoinTuple hL x
  have hle : adjoinTuple L x ≤ (algebraicClosure L Ω).restrictScalars k := by
    apply sup_le
    · intro l hl
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨l, hl⟩ : L)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact halg i
  have hsub : ∀ a ∈ adjoinTuple L x, IsAlgebraic L a := by
    intro a ha
    have := hle ha
    rwa [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at this
  have hS := ((ImmediateExtensions.HenselizationPropositions.ratRankResTrdegImmediateAndMonotone hw) L (adjoinTuple L x) le_sup_left).1 (fun a ha ha0 =>
    ⟨a, (hsub a ha).isIntegral, by rw [sub_self, map_zero]; exact (Valuation.pos_iff _).2 ha0⟩)
  rw [hS.1]
  have hb := (ImmediateExtensions.AbhyankarIndependence.bddAbove_card_independentValues_and_residues hw (adjoinTuple L x)).1
  apply le_csSup hb
  exact ⟨fun i => ⟨x i, (le_sup_right : IntermediateField.adjoin k (Set.range x) ≤ adjoinTuple L x) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)⟩,
    (ImmediateExtensions.ValuationSubalgebraRanks.multiplicativelyIndependentValues_restrict_iff (adjoinTuple L x) _).2 hx⟩

theorem mem_of_mem_localRing {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) : ∀ f ∈ C.R, f ∈ L := by
  intro f hf
  obtain ⟨B, ⟨-, -, hfrac⟩, hR⟩ := C.aff
  have hf' : f ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact L.div_mem ((hfrac g).2 ⟨g, hg, 1, one_mem _, by simp⟩) ((hfrac h).2 ⟨h, hh, 1, one_mem _, by simp⟩)

theorem ratRankImageLe : RatRankImageLe (X := X) (Y := Y) := by
  intro Z j hj hZ A₂ C₂' A₂' hC2 c ϑ hT
  obtain ⟨hB, hc, hΩ, hk, -⟩ := hZ
  obtain ⟨hA₂, hC₂, hP, -⟩ := hC2
  have := hΩ; have := hk; have := hc
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := NormValuation.isTrivialOnBase_of_largeField hB
  have hHenselValues : HenselianValuesMemHenselization k Ω := henselianValuesMemHenselization_of_isAlgClosed hw
  obtain ⟨hAff, -, -⟩ := isAffineModel_adjoinVars hB Z
  have hL : Algebra.EssFiniteType k (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := IsAffineModel.essFiniteType hAff
  have halgA : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ adjoinVars Z → IsAlgebraic (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (ϑ f) := by
    intro f hf
    exact UnitBallLifting.isAlgebraic_of_mem_localHenselization (mem_of_mem_localRing C₂') (mapMemLocalHenselization_of_henselianValues hHenselValues Z j hj hB hc hΩ hk A₂ C₂' A₂' hA₂ hC₂ hP c ϑ hT f hf)
  have halg : ∀ z ∈ ϑ.fieldRange, IsAlgebraic (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) z := by
    intro z hz
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    obtain ⟨g, hg, h, hh, hgh⟩ := (hAff.2.2 (y : Ω)).1 y.2
    have hgL : g ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (hAff.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
    have hhL : h ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (hAff.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
    have hy : y = ⟨g, hgL⟩ / ⟨h, hhL⟩ := Subtype.ext (by rw [hgh]; rfl)
    rw [hy, map_div₀]
    have h1 := halgA ⟨g, hgL⟩ hg
    have h2 := halgA ⟨h, hhL⟩ hh
    rw [← mem_algebraicClosure_iff] at h1 h2 ⊢
    exact div_mem h1 h2
  unfold Desingularization.rationalRank
  apply csSup_le (show Set.Nonempty {m | ∃ x : Fin m → ϑ.fieldRange, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) x} from
    ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun _ _ => funext fun i => i.elim0⟩⟩)
  rintro m ⟨x, hx⟩
  exact le_rationalRank_of_isAlgebraic hw hL (fun i => (x i : Ω)) ((ImmediateExtensions.ValuationSubalgebraRanks.multiplicativelyIndependentValues_restrict_iff _ x).1 hx) (fun i => halg _ (x i).2)

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
