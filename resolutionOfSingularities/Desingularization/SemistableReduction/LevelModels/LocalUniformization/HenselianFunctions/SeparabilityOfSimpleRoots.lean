import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LawAtPoint
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace StandardEtaleLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {D : ℕ}

theorem isSeparable_of_derivative_eval_ne_zero (tt : Fin D → Ω) (θ : Ω) (G : Polynomial (MvPolynomial (Fin D) k)) (hG : G.Monic)
    (hroot : (G.map (MvPolynomial.aeval tt).toRingHom).eval θ = 0)
    (hder : (Polynomial.derivative (G.map (MvPolynomial.aeval tt).toRingHom)).eval θ ≠ 0) :
    IsSeparable (IntermediateField.adjoin k (Set.range tt)) θ := by
  set F := IntermediateField.adjoin k (Set.range tt) with hF
  let ttF : Fin D → F := fun i => ⟨tt i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  set QF : Polynomial F := G.map (MvPolynomial.aeval ttF).toRingHom with hQF
  have hcomp : (algebraMap F Ω).comp (MvPolynomial.aeval ttF).toRingHom =
      (MvPolynomial.aeval (R := k) tt).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.aeval_C]
    · intro i; simp [ttF]
  have hmap : QF.map (algebraMap F Ω) = G.map (MvPolynomial.aeval tt).toRingHom := by
    rw [hQF, Polynomial.map_map, hcomp]
  have hmon : QF.Monic := hG.map _
  have hae : Polynomial.aeval θ QF = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, hroot]
  have hint : IsIntegral F θ := ⟨QF, hmon, by rw [← Polynomial.aeval_def]; exact hae⟩
  obtain ⟨h, hh⟩ := minpoly.dvd F θ hae
  have hd : Polynomial.aeval θ (Polynomial.derivative QF) ≠ 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hmap]; exact hder
  have hd' : Polynomial.aeval θ (Polynomial.derivative (minpoly F θ)) ≠ 0 := by
    intro h0; apply hd
    rw [hh, Polynomial.derivative_mul, map_add, map_mul, map_mul, h0, minpoly.aeval]; ring
  show (minpoly F θ).Separable
  rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro h0; apply hd'; rw [h0, map_zero]

theorem isSeparable_of_mem_fractionField (tt : Fin D → Ω) (θ : Ω) (hθ : IsSeparable (IntermediateField.adjoin k (Set.range tt)) θ)
    {x : Ω} (hx : x ∈ fractionField (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert θ (Set.range tt)))) :
    IsSeparable (IntermediateField.adjoin k (Set.range tt)) x := by
  set F := IntermediateField.adjoin k (Set.range tt)
  let S : IntermediateField k Ω := (separableClosure F Ω).restrictScalars k
  have hY : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert θ (Set.range tt)) ≤
      S.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | ⟨i, rfl⟩)
    · show y ∈ S
      rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]; exact hθ
    · show tt i ∈ S
      rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
      exact isSeparable_of_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  obtain ⟨g, hg, h, hh, rfl⟩ := hx
  have : g / h ∈ S := div_mem (hY hg) (hY hh)
  rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff] at this
  exact this

end StandardEtaleLaw
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
