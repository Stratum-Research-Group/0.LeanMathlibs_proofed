import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.LogResolution.PurelyInseparableApproximation.TateAlgebraPolynomialValues
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.TateFractionField

section
variable {P H : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField H] [IsUltrametricDist H] [CompleteSpace H]

lemma memTateAlgebra_zero (K' : Subfield P) {m : ℕ} (w : Fin m → P) : MemTateAlgebra K' w 1 (0 : P) :=
  ⟨0, fun ε hε => by simp [(not_le.2 hε)],
    fun I => by simp [zero_mem], by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]⟩

lemma memTateAlgebra_of_map_isometry (KK : Subfield P) (hKK : IsClosed (KK : Set P)) (K' : Subfield P)
    {m : ℕ} (w : Fin m → P) (hwKK : ∀ i, w i ∈ KK) (hw1 : ∀ i, ‖w i‖ ≤ 1)
    (φ : KK →+* H) (hφ : ∀ x, ‖φ x‖ = ‖(x : P)‖)
    (K'H : Subfield H) (hK'H : ∀ z, z ∈ K'H ↔ ∃ c : KK, (c : P) ∈ K' ∧ φ c = z)
    (wH : Fin m → H) (hwH : ∀ i, wH i = φ ⟨w i, hwKK i⟩)
    (x : KK) (hx : MemTateAlgebra K'H wH 1 (φ x)) : MemTateAlgebra K' w 1 (x : P) := by
  obtain ⟨c, hcr, hc, hce⟩ := hx
  have ha : ∀ I, ∃ b : KK, (b : P) ∈ K' ∧ φ b = coeff I c := fun I => (hK'H _).1 (hc I).1
  choose a ha1 ha2 using ha
  let s : MvPowerSeries (Fin m) P := fun I => ((a I : KK) : P)
  have hs : ∀ I, coeff I s = ((a I : KK) : P) := fun I => rfl
  have hsn : ∀ I, ‖coeff I s‖ = ‖coeff I c‖ := fun I => by rw [hs, ← hφ, ha2]
  have hsr : Desingularization.NonarchimedeanAnalysis.IsRestricted s := fun ε hε => (hcr ε hε).subset fun I hI => by
    simp only [Set.mem_ofPred_eq] at hI ⊢; rwa [hsn] at hI
  refine ⟨s, hsr, fun I => ⟨by rw [hs]; exact ha1 I, by rw [hsn]; exact (hc I).2⟩, ?_⟩
  have hsum := (summable_coeff_mul_monomialEval_of_isRestricted hw1 hsr).hasSum
  set S := ∑' I, coeff I s * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I with hSdef
  let w' : Fin m → KK := fun i => ⟨w i, hwKK i⟩
  let t : (Fin m →₀ ℕ) → KK := fun I => a I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w' I
  have ht : ∀ I, ((t I : KK) : P) = coeff I s * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I := fun I => by
    show KK.subtype (a I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w' I) = _
    rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, map_finsuppProd]
    simp [w', hs]
  have hSK : S ∈ KK := hKK.mem_of_tendsto hsum (Eventually.of_forall fun F => by
    simp only [← ht]; exact sum_mem fun I _ => (t I).2)
  have hsumK : HasSum t ⟨S, hSK⟩ := by
    have hI : Topology.IsInducing (KK.subtype : KK → P) := Topology.IsInducing.subtypeVal
    refine (hI.hasSum_iff t ⟨S, hSK⟩).1 ?_
    simpa [Function.comp_def, ht] using hsum
  have hcont : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hφ).continuous
  have hsumH := hsumK.map φ hcont
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum wH c = φ ⟨S, hSK⟩ := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hsumH.tsum_eq]
    congr 1; funext I
    simp only [Function.comp_apply, t, map_mul, ha2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, map_finsuppProd, map_pow, hwH]
    rfl
  have := (RingHom.injective φ) (hev.symm.trans hce)
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hSdef]; exact congrArg Subtype.val this

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
