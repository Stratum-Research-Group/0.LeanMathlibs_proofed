import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.CompatibleHahnEmbedding
import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding

theorem isAlgClosed_of_valuedGround {kk : Type u} [Field kk] (g : ValuedGround kk) : IsAlgClosed kk := by
  have hac : IsAlgClosed g.Eb := g.ground.1
  refine IsAlgClosed.of_exists_root kk fun f hm hirr => ?_
  let φ : kk →+* g.vE.integer := (algebraMap kk g.Eb).codRestrict g.vE.integer (fun c => g.valuation_algebraMap_le_one c)
  let F : g.Eb[X] := f.map (algebraMap kk g.Eb)
  have hdeg : F.degree ≠ 0 := by
    rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root F hdeg
  have e : (algebraMap g.vE.integer g.Eb).comp φ = algebraMap kk g.Eb := by ext c; rfl
  have hint : IsIntegral g.vE.integer x := by
    refine ⟨f.map φ, hm.map φ, ?_⟩
    rw [eval₂_map]
    rw [e, ← eval_map]; exact hx
  have hxle : g.vE x ≤ 1 := by
    have := Valuation.Integers.mem_of_integral (Valuation.integer.integers g.vE) hint
    exact_mod_cast this
  let xo : g.vE.integer := ⟨x, hxle⟩
  have hxo : (xo : g.Eb) = x := rfl
  obtain ⟨c, hc⟩ := g.res x hxle
  refine ⟨c, ?_⟩
  by_contra hne
  have hv1 := g.triv _ hne
  have hdvd := Polynomial.sub_dvd_eval_sub (φ c) xo (f.map φ)
  have h0 : eval xo (f.map φ) = 0 := by
    apply Subtype.ext
    have : ((eval xo (f.map φ) : g.vE.integer) : g.Eb) = eval x F := by
      rw [← hxo]
      show algebraMap g.vE.integer g.Eb (eval xo (f.map φ)) = _
      rw [← eval₂_at_apply, eval₂_map, e, eval_map]
      rfl
    rw [this, hx]; rfl
  rw [h0, sub_zero] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hfc : ((eval (φ c) (f.map φ) : g.vE.integer) : g.Eb) = algebraMap kk g.Eb (eval c f) := by
    rw [eval_map, ← eval₂_at_apply]
    show g.vE.integer.subtype (eval₂ φ (φ c) f) = _
    exact hom_eval₂ f φ g.vE.integer.subtype (φ c)
  have hlt : g.vE (algebraMap kk g.Eb (eval c f)) < 1 := by
    rw [← hfc, hq]
    rw [Subring.coe_mul, map_mul]
    have h1 : g.vE (((φ c - xo : g.vE.integer) : g.Eb)) < 1 := by
      show g.vE (algebraMap kk g.Eb c - x) < 1
      rw [Valuation.map_sub_swap]; exact hc
    calc g.vE (((φ c - xo : g.vE.integer) : g.Eb)) * g.vE (q : g.Eb)
        ≤ g.vE (((φ c - xo : g.vE.integer) : g.Eb)) * 1 := mul_le_mul_of_nonneg_left q.2 (by positivity)
      _ < 1 := by rw [mul_one]; exact h1
  exact absurd hv1 (ne_of_lt hlt)

theorem hahnFieldIsAmbient : HahnFieldIsAmbient.{u} := by
  intro kk _ _ g κ _ _ _ inst p _ _ hinf hH
  have : IsAlgClosed kk := isAlgClosed_of_valuedGround g
  letI inst' : Algebra g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) := inst
  have hE : @IsCompatibleHahnEmbedding kk _ g κ _ _ inst' :=
    ⟨fun c => (hH.const c).trans (Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C (k := kk) c).symm, fun c => hH.compat c⟩
  exact @isAmbientField_realHahnSeries kk _ g κ _ _ _ _ p _ _ hinf inst' hE

theorem exists_isHahnEmbedding_of_charP {kk : Type u} [Field kk] (g : ValuedGround kk) (p : ℕ) [Fact p.Prime] [CharP kk p] :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra kk κ) (_ : IsAlgClosed κ) (_ : Algebra g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)),
      ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ ∧ IsHahnEmbedding g κ := by
  have : IsAlgClosed kk := isAlgClosed_of_valuedGround g
  exact exists_isHahnEmbedding p g

end Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding
