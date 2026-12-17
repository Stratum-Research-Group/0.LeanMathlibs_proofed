import Desingularization.SemistableReduction.WeightedGaussCompletion.AlmostOrthonormalPBasis
import Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisProperties
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.WeightedNormMonomials Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem existsWeightedGaussCompletion {p : ℕ} [hp : Fact p.Prime] : ExistsWeightedGaussCompletion.{u} p := by
  intro Ω _ _ _ _ n r O hr0 hr1 hO
  set N : O → ℝ := fun f => Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (f : MvPowerSeries (Fin n) Ω) with hN_def
  have hbdd : ∀ f : O, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : MvPowerSeries (Fin n) Ω) := fun f => (hO _).1 f.2
  have hNo : ∀ f : O, N f = 0 ↔ f = 0 := fun f => by
    rw [hN_def]
    dsimp only
    rw [Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_eq_zero (hbdd f) hr0 hr1]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  have hNmul : ∀ a b : O, N (a * b) = N a * N b := fun a b =>
    Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_mul (hbdd a) (hbdd b) hr0 hr1
  haveI : NoZeroDivisors O := ⟨fun {a b} h => by
    have h1 := congrArg N h
    rw [hNmul, (hNo 0).2 rfl] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl ((hNo a).1 h2)
    · exact Or.inr ((hNo b).1 h2)⟩
  haveI : IsDomain O := NoZeroDivisors.to_isDomain O
  have hMN : Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.IsMulUltrametricNorm N :=
    { mul := hNmul
      add := fun a b => Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_add_le_max hr0.le _ _ (hbdd a) (hbdd b) hr1
      nonneg := fun a => Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_nonneg hr0.le _
      eq_zero := hNo
      one := Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_one hr0 hr1 }
  letI NF : NormedField (FractionRing O) := (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.fractionAbsoluteValue hMN).toNormedField
  haveI UM : IsUltrametricDist (FractionRing O) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.fractionValue_add_le_max hMN)
  have hp0 : ((p : O) : MvPowerSeries (Fin n) Ω) = 0 := by
    push_cast
    rw [← map_natCast (C (σ := Fin n) (R := Ω)) p, CharP.cast_eq_zero, map_zero]
  haveI CP : CharP (FractionRing O) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (algebraMap O (FractionRing O)) p]
    rw [show (p : O) = 0 from Subtype.ext hp0, map_zero]
  have hψ : ∀ f : O, ‖algebraMap O (FractionRing O) f‖ = Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (f : MvPowerSeries (Fin n) Ω) :=
    fun f => Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.fractionValue_algebraMap hMN f
  have hfrac : ∀ x : FractionRing O, ∃ f d : O, algebraMap O (FractionRing O) d ≠ 0 ∧
      x = algebraMap O (FractionRing O) f / algebraMap O (FractionRing O) d := fun x => by
    obtain ⟨a, b, hb, h⟩ := Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.exists_eq_div x
    exact ⟨a, b, Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.algebraMap_ne_zero hb, h⟩
  let rt : Ω → Ω := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.out.pos)
  have hrt : ∀ c, rt c ^ p = c := fun c =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.out.pos)
  refine ⟨FractionRing O, NF, UM, algebraMap O (FractionRing O), fun f => hψ f, ?_⟩
  intro a z ha hz
  exact isAlmostOrthonormalPBasis_of_eq_C_add_X (algebraMap O (FractionRing O)) hr0 hr1 hO hψ hfrac rt hrt a z ha hz

end Desingularization.SemistableReduction.AdditivePolynomials
