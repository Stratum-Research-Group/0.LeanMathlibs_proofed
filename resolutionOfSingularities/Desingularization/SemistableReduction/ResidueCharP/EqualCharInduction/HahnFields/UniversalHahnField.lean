import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInduction
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.EqualCharAmbientFields
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartRingsInField.GroundProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharHahnFields
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords Desingularization.SemistableReduction.LevelIdeals

theorem forallStandingHypotheses_of_forallEqualCharAmbientField {X : AmbientStatement.{u}} (h : ForallEqualCharAmbientField X) : ForallStandingHypotheses.{u} fun kk _ g _ κ _ _ _ p => X kk g (RealHahnSeriesField κ) p := by
  intro kk _ _ g hX κ _ _ _ _ p _ _ hrk hH
  haveI : CharP g.Eb p := charP_of_injective_algebraMap (algebraMap kk g.Eb).injective p
  exact h kk g p hX.s κ hrk hH

theorem hahnFieldsOverCharPGrounds_of_forallStandingHypotheses {X : AmbientStatement.{u}} (h : ForallStandingHypotheses.{u} fun kk _ g _ κ _ _ _ p => X kk g (RealHahnSeriesField κ) p) : IsValidOnCharPOpenGroundHahnFields X := by
  intro kk _ _ g p _ _ hE s κ _ _ _ _ hrk hH
  letI : GroundWithCoefficientField g := ⟨s, hE.openE⟩
  exact h kk g κ p hrk hH

theorem isUniversalHahnField : IsUniversalHahnField.{u} := forallStandingHypotheses_of_forallEqualCharAmbientField Desingularization.SemistableReduction.LevelIdeals.EqualCharHahnEmbedding.equalCharAmbientFieldsSatisfyAxioms

abbrev HahnFieldDivisibility : Prop := ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (RealHahnSeriesField κ) (normValuation _)

theorem hahnFieldDivisibility : HahnFieldDivisibility.{u} := by
  intro kk _ _ g hX κ _ _ _ _ p _ _ hrk hH
  exact Desingularization.SemistableReduction.LevelIdeals.divisorOfMonomialIsMonomial_of_isAmbientFieldOfGround g (RealHahnSeriesField κ) (isUniversalHahnField kk g κ p hrk hH) hX.openE

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem eq_charP_of_norm_natCast_lt_one (p₀ : ℕ) [Fact p₀.Prime] [CharP k p₀] (p : ℕ) [hp : Fact p.Prime] (h : normValuation Ω (p : Ω) < 1) : p = p₀ := by
  by_contra hne
  haveI : CharP Ω p₀ := charP_of_injective_algebraMap (algebraMap k Ω).injective p₀
  have hco : Nat.Coprime p p₀ := (Nat.coprime_primes hp.out (Fact.out : p₀.Prime)).2 hne
  have hb : ((p : ℤ) * Nat.gcdA p p₀ + (p₀ : ℤ) * Nat.gcdB p p₀ : ℤ) = 1 := by
    have := Nat.gcd_eq_gcd_ab p p₀
    rw [hco] at this
    exact_mod_cast this.symm
  have hΩ : (p : Ω) * ((Nat.gcdA p p₀ : ℤ) : Ω) = 1 := by
    have := congrArg (Int.cast : ℤ → Ω) hb
    push_cast at this
    rwa [CharP.cast_eq_zero Ω p₀, zero_mul, add_zero] at this
  have h1 : ‖(p : Ω)‖ * ‖((Nat.gcdA p p₀ : ℤ) : Ω)‖ = 1 := by rw [← norm_mul, hΩ, norm_one]
  have h2 : ‖((Nat.gcdA p p₀ : ℤ) : Ω)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one Ω _
  have h3 : ‖(p : Ω)‖ < 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (p : Ω), norm_nonneg ((Nat.gcdA p p₀ : ℤ) : Ω)]

theorem stabilizingGaussExtensionExistsAtCorank_iff (p₀ : ℕ) [Fact p₀.Prime] [CharP k p₀] (c : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionExistsAtCorank k Ω c ↔ Desingularization.SemistableReduction.LevelIdeals.CorankInductionAtCorank k Ω c := by
  constructor
  · intro h p _ hp1
    obtain rfl := eq_charP_of_norm_natCast_lt_one (k := k) (Ω := Ω) p₀ p hp1
    exact h p
  · intro h p _ _ _ _ _ hB
    haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
    exact h p (by rw [CharP.cast_eq_zero Ω p, map_zero]; exact zero_lt_one) hB

theorem corankInductionStep_of_stabilizingGaussExtension (p₀ : ℕ) [Fact p₀.Prime] [CharP k p₀] (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc k Ω) : Desingularization.SemistableReduction.LevelIdeals.CorankInductionStep k Ω :=
  fun c hc => (stabilizingGaussExtensionExistsAtCorank_iff p₀ (c + 1)).1 (h c fun c' hc' => (stabilizingGaussExtensionExistsAtCorank_iff p₀ c').2 (hc c' hc'))

end

theorem inductionAtCharPOpenGrounds_of_inductionStepHahn (h : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.InductionStepHahn.{u}) : CorankInductionStepOnCharPGroundsWithMonoidFamily.{u} :=
  hahnFieldsOverCharPGrounds_of_forallStandingHypotheses (X := fun _ _ g Ω _ _ _ _ => CorankInductionStep g.Eb Ω) (by
    intro kk _ _ g hX κ _ _ _ _ p _ _ hrk hH
    haveI : CharP g.Eb p := charP_of_injective_algebraMap (algebraMap kk g.Eb).injective p
    exact corankInductionStep_of_stabilizingGaussExtension p (h kk g κ p hrk hH))

end Desingularization.SemistableReduction.EqualCharHahnFields
