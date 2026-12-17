import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.RationalRankResidueTrdeg
open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
universe u

variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F]

theorem isSeparable_map (g : F ≃ₐ[k] F) (L : IntermediateField k F) {z : F} (hz : IsSeparable L z) :
    IsSeparable (L.map (g : F →ₐ[k] F)) (g z) := by
  let φ := L.equivMap (g : F →ₐ[k] F)
  have e : (algebraMap (L.map (g : F →ₐ[k] F)) F).comp (φ : L →+* L.map (g : F →ₐ[k] F)) =
      (g : F →+* F).comp (algebraMap L F) := by ext x; rfl
  have h0 : Polynomial.aeval (g z) ((minpoly L z).map (φ : L →+* L.map (g : F →ₐ[k] F))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, e,
      show g z = (g : F →+* F) z from rfl, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
      minpoly.aeval, map_zero]
  exact (Polynomial.Separable.map hz).of_dvd (minpoly.dvd _ _ h0)

theorem mem_henselization_map (g : F ≃ₐ[k] F) (hg : ∀ z, ‖g z‖ = ‖z‖) (L : IntermediateField k F) :
    ∀ z ∈ henselization (normValuation F) L, g z ∈ henselization (normValuation F) (L.map (g : F →ₐ[k] F)) := by
  rintro z ⟨hs, ha⟩
  refine ⟨isSeparable_map g L hs, fun ε hε => ?_⟩
  obtain ⟨c, hc, hzc⟩ := ha ε hε
  refine ⟨g c, (IntermediateField.mem_map _).2 ⟨c, hc, rfl⟩, ?_⟩
  rw [normValuation_apply] at hzc ⊢
  rw [← map_sub]
  have e : ‖g (z - c)‖₊ = ‖z - c‖₊ := NNReal.eq (hg (z - c))
  rwa [e]

theorem image_henselization_eq_of_map_eq (g : F ≃ₐ[k] F) (hg : ∀ z, ‖g z‖ = ‖z‖) (X : IntermediateField k F)
    (hX : X.map (g : F →ₐ[k] F) = X) : g '' henselization (normValuation F) X = henselization (normValuation F) X := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have := mem_henselization_map g hg X z hz
    rwa [hX] at this
  · intro z hz
    refine ⟨g.symm z, ?_, by simp⟩
    have hX' : X.map (g.symm : F →ₐ[k] F) = X := by
      ext y
      rw [IntermediateField.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hX] at hx
        obtain ⟨x', hx', rfl⟩ := (IntermediateField.mem_map _).1 hx
        simpa using hx'
      · intro hy
        refine ⟨g y, ?_, by simp⟩
        rw [← hX]; exact (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
    have hg' : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by
      rw [← hg (g.symm z)]; simp
    have := mem_henselization_map g.symm hg' X z hz
    rwa [hX'] at this

section
open Cardinal

theorem trdeg_sup_adjoin_finset_finite (l : IntermediateField k F) (hl : Algebra.trdeg k l < ℵ₀) (s : Finset F) :
    Algebra.trdeg k (l ⊔ adjoin k (s : Set F) : IntermediateField k F) < ℵ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, IntermediateField.adjoin_empty, sup_bot_eq]; exact hl
  | insert a s ha ih =>
    have e : l ⊔ adjoin k ((insert a s : Finset F) : Set F) = (l ⊔ adjoin k (s : Set F)) ⊔ k⟮a⟯ := by
      rw [Finset.coe_insert, Set.insert_eq, adjoin_union, sup_comm (adjoin k {a}), ← sup_assoc]
    rw [e]
    exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RankTranscendenceBounds.trdeg_sup_adjoin_le _ a).trans_lt (add_lt_aleph0 ih one_lt_aleph0)

theorem trdeg_sup_adjoin_range_finite (l : IntermediateField k F) (hl : Algebra.trdeg k l < ℵ₀) {n : ℕ}
    (x : Fin n → F) : Algebra.trdeg k (l ⊔ adjoin k (range x) : IntermediateField k F) < ℵ₀ := by
  classical
  have : range x = ((Finset.univ.image x : Finset F) : Set F) := by simp
  rw [this]; exact trdeg_sup_adjoin_finset_finite l hl _

theorem isIntegral_of_le {l₁ l₂ : IntermediateField k F} (h : l₁ ≤ l₂) {z : F}
    (hz : IsIntegral l₁ z) : IsIntegral l₂ z := by
  obtain ⟨p, hm, hp⟩ := hz
  refine ⟨p.map ((IntermediateField.inclusion h : l₁ →ₐ[k] l₂) : l₁ →+* l₂), hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem isIntegral_of_mem_sup_adjoin (l E : IntermediateField k F) {m : ℕ} (b : Fin m → F) (hb : ∀ i, b i ∈ l)
    (hE : ∀ z ∈ E, IsIntegral l z) : ∀ z ∈ E ⊔ adjoin k (range b), IsIntegral l z := by
  have hle : E ⊔ adjoin k (range b) ≤ (algebraicClosure l F).restrictScalars k := by
    refine sup_le (fun z hz => ?_) (adjoin_le_iff.2 ?_)
    · exact mem_algebraicClosure_iff.2 (hE z hz).isAlgebraic
    · rintro _ ⟨i, rfl⟩
      exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨b i, hb i⟩ : l))
  intro z hz
  exact (mem_algebraicClosure_iff.1 (hle hz)).isIntegral

theorem trdeg_finite_of_isIntegral {l M : IntermediateField k F} (hle : l ≤ M) (h : ∀ z ∈ M, IsIntegral l z)
    (hl : Algebra.trdeg k l < ℵ₀) : Algebra.trdeg k M < ℵ₀ := by
  rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.trdeg_eq_of_isIntegral hle h]; exact hl

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
