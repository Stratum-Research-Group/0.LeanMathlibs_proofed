import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.AlmostPowerBasis
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.PullbackProperties
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.MultiplicativeWeightNorm

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem exists_weight_bound {p : ℕ} [hp : Fact p.Prime] : differentialMultiplicity.{u} p := by
  intro Ω _ _ _ _ n r O hr0 hr1 hO
  set N : O → ℝ := fun f => WeightSpace r (f : MvPowerSeries (Fin n) Ω) with hN_def
  have hbdd : ∀ f : O, IsBounded (f : MvPowerSeries (Fin n) Ω) := fun f => (hO _).1 f.2
  have hNo : ∀ f : O, N f = 0 ↔ f = 0 := fun f => by
    rw [hN_def]
    dsimp only
    rw [weight_eq_zero (hbdd f) hr0 hr1]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  have hNmul : ∀ a b : O, N (a * b) = N a * N b := fun a b =>
    weight_mul (hbdd a) (hbdd b) hr0 hr1
  haveI : NoZeroDivisors O := ⟨fun {a b} h => by
    have h1 := congrArg N h
    rw [hNmul, (hNo 0).2 rfl] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl ((hNo a).1 h2)
    · exact Or.inr ((hNo b).1 h2)⟩
  haveI : IsDomain O := NoZeroDivisors.to_isDomain O
  have hMN : IsMultiplicativeNorm N :=
    { mul := hNmul
      add := fun a b => weight_add_le hr0.le _ _ (hbdd a) (hbdd b) hr1
      nonneg := fun a => weight_nonneg hr0.le _
      eq_zero := hNo
      one := weight_one hr0 hr1 }
  letI NF : NormedField (FractionRing O) := (absoluteValue hMN).toNormedField
  haveI UM : IsUltrametricDist (FractionRing O) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (valuation_add hMN)
  have hp0 : ((p : O) : MvPowerSeries (Fin n) Ω) = 0 := by
    push_cast
    rw [← map_natCast (C (σ := Fin n) (R := Ω)) p, CharP.cast_eq_zero, map_zero]
  haveI CP : CharP (FractionRing O) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (algebraMap O (FractionRing O)) p]
    rw [show (p : O) = 0 from Subtype.ext hp0, map_zero]
  have hψ : ∀ f : O, ‖algebraMap O (FractionRing O) f‖ = WeightSpace r (f : MvPowerSeries (Fin n) Ω) :=
    fun f => valuation_algebraMap hMN f
  have hfrac : ∀ x : FractionRing O, ∃ f d : O, algebraMap O (FractionRing O) d ≠ 0 ∧
      x = algebraMap O (FractionRing O) f / algebraMap O (FractionRing O) d := fun x => by
    obtain ⟨a, b, hb, h⟩ := exists_eq_div x
    exact ⟨a, b, algebraMap_ne_zero hb, h⟩
  let rt : Ω → Ω := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.out.pos)
  have hrt : ∀ c, rt c ^ p = c := fun c =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.out.pos)
  refine ⟨FractionRing O, NF, UM, algebraMap O (FractionRing O), fun f => hψ f, ?_⟩
  intro a z ha hz
  exact almostPowerBasis_generates (algebraMap O (FractionRing O)) hr0 hr1 hO hψ hfrac rt hrt a z ha hz

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
