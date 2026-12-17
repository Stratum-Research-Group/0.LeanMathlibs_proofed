import Foliation.AllRanks.Local.Slicing.SlicingLemmaAssembly
import Foliation.AllRanks.Local.Slicing.PowerSeriesEvalUltrametric
import Foliation.Algebra.HenselianValuationRing

universe u

open IsLocalRing Foliation.Curves.Local.Derivations Foliation.Statement.RationalCharts Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def coefficientFieldToChart {E : Type u} [Field E] [Algebra k E] (κ : IntermediateField k E) (R : Subalgebra k E)
    (h : ∀ c ∈ κ, c ∈ R) : κ →+* R where
  toFun c := ⟨c, h c c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem exists_uniform_norm_bound_lt_one {V : Type*} [Finite V] (y : V → Ω) (hy : ∀ v, ‖y v‖ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ v, ‖y v‖ ≤ r := by
  rcases isEmpty_or_nonempty V with h | h
  · exact ⟨0, le_rfl, one_pos, fun v => (IsEmpty.false v).elim⟩
  · obtain ⟨v0, hv0⟩ := Finite.exists_max (fun v => ‖y v‖)
    exact ⟨‖y v0‖, norm_nonneg _, hy v0, hv0⟩

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

open Slicing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem continuousPointExtensionExists : ContinuousPointExtensionExists.{u} k Ω := by
  intro n ρ E _ _ D P hP cmp hcmp
  have hS := hP.1
  have hch : P.chart.IsChart := hS.isOfRationalType.1
  have : CompleteSpace Ω := hS.satisfiesConditionsWithoutDensity.completeSpace
  obtain ⟨hκR, hHL, hy, -, hUP⟩ := hch.isHenselizationAtOrigin
  let ce : P.chart.κ →+* Ω := P.chart.toAmbient.toRingHom.comp (coefficientFieldToChart P.chart.κ P.chart.R hκR)
  have hce : ∀ c, ‖ce c‖ ≤ 1 := fun c => hch.norm_toAmbient_le_one _
  let y : ChartVars P.chart → Ω := fun v => P.chart.toAmbient (P.chart.vars v)
  have hy1 : ∀ v, ‖y v‖ < 1 := by
    intro v
    exact (hch.not_isUnit_iff_norm_toAmbient_lt_one _).mp (hy v)
  obtain ⟨r, hr0, hr1, hyr⟩ := exists_uniform_norm_bound_lt_one y hy1
  let epsh : ChartCompletion P.chart →+* Ω := powerSeriesEvalHom hce hr0 hr1 hyr
  have hle : ∀ f, ‖epsh f‖ ≤ 1 := by
    intro f
    have h := norm_powerSeriesEval_le_of_mem hce hr0 hr1 hyr 0 (f := f) (by simp)
    change ‖powerSeriesEval ce y f‖ ≤ 1
    simpa using h
  refine ⟨epsh, ?_, ?_⟩
  ·
    let B := Algebra.normLeOneValuationSubring Ω
    have hB : HenselianLocalRing B := Algebra.henselianLocalRing_normLeOneValuationSubring
    let ceB : P.chart.κ →+* B := ce.codRestrict B (fun c => (Algebra.mem_normLeOneValuationSubring_iff _).2 (hce c))
    letI : Algebra P.chart.κ B := ceB.toAlgebra
    let ψ1 : P.chart.R →+* B := P.chart.toAmbient.toRingHom.codRestrict B (fun z => (Algebra.mem_normLeOneValuationSubring_iff _).2 (hch.norm_toAmbient_le_one z))
    let ψ2 : P.chart.R →+* B := (epsh.comp cmp).codRestrict B (fun z => (Algebra.mem_normLeOneValuationSubring_iff _).2 (hle _))
    let b : ChartVars P.chart → B := fun v => ψ1 (P.chart.vars v)
    have hb : ∀ v, b v ∈ maximalIdeal B := fun v => (Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff _).2 (hy1 v)
    obtain ⟨ψ, -, huniq⟩ := hUP B b hb
    have h1 : ψ1 = ψ := huniq ψ1 ⟨fun c h => Subtype.ext rfl, fun v => rfl⟩
    have h2 : ψ2 = ψ := by
      refine huniq ψ2 ⟨fun c h => Subtype.ext ?_, fun v => Subtype.ext ?_⟩
      · show epsh (cmp ⟨c, h⟩) = ce c
        rw [hcmp.1 c h]
        exact powerSeriesEval_C hce hr0 hr1 hyr c
      · show epsh (cmp (P.chart.vars v)) = y v
        rw [hcmp.2 v]
        exact powerSeriesEval_X hce hr0 hr1 hyr v
    intro z
    have := congrArg (fun φ : P.chart.R →+* B => ((φ z : B) : Ω)) (h2.trans h1.symm)
    exact this
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr1
    exact ⟨N, fun f hf => lt_of_le_of_lt (norm_powerSeriesEval_le_of_mem hce hr0 hr1 hyr N hf) hN⟩

end Foliation.AllRanks.Local.Slicing
