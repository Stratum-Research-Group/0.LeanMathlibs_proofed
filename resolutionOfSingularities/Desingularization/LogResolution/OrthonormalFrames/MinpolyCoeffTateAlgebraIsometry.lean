import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.LogResolution.PurelyInseparableApproximation.TateAlgebraPolynomialValues
import Desingularization.LogResolution.OrthonormalFrames.TateAlgebraMapIsometry
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem minpoly_coeff_memTateAlgebra_of_isometry {P H : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (KK : Subfield P) (hKK : IsClosed (KK : Set P)) (K' : Subfield P) (hK'KK : K' ≤ KK)
    {m : ℕ} (w : Fin m → P) (hwKK : ∀ i, w i ∈ KK) (hw1 : ∀ i, ‖w i‖ ≤ 1)
    (φ : KK →+* H) (hφ : ∀ x, ‖φ x‖ = ‖(x : P)‖)
    (Kc : Subfield P) (hKc : (Kc : Set P) = closure (adjoinVariables K' w : Set P))
    (K'H : Subfield H) (hK'H : ∀ z, z ∈ K'H ↔ ∃ c : KK, (c : P) ∈ K' ∧ φ c = z)
    (wH : Fin m → H) (hwH : ∀ i, wH i = φ ⟨w i, hwKK i⟩)
    (KcH : Subfield H) (hKcH : (KcH : Set H) = closure (adjoinVariables K'H wH : Set H))
    (y : KK) (hy : ∀ i, MemTateAlgebra K'H wH 1 ((minpoly KcH (φ y)).coeff i : KcH)) :
    ∀ i, MemTateAlgebra K' w 1 ((minpoly Kc (y : P)).coeff i : Kc) := by
  classical
  have hRK : adjoinVariables K' w ≤ KK :=
    sup_le hK'KK (Subfield.closure_le.2 (Set.range_subset_iff.2 hwKK))
  have hKcKK : Kc ≤ KK := fun x hx => by
    rw [← SetLike.mem_coe, hKc] at hx
    exact hKK.closure_subset_iff.2 (fun z hz => hRK hz) hx
  have hR1 : adjoinVariables K' w ≤ Subfield.map KK.subtype ((adjoinVariables K'H wH).comap φ) := by
    refine sup_le (fun c hc => ⟨⟨c, hK'KK hc⟩, ?_, rfl⟩) (Subfield.closure_le.2 ?_)
    · exact (le_sup_left : K'H ≤ adjoinVariables K'H wH) ((hK'H _).2 ⟨_, hc, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      refine ⟨⟨w i, hwKK i⟩, ?_, rfl⟩
      exact (le_sup_right : Subfield.closure (Set.range wH) ≤ adjoinVariables K'H wH)
        (Subfield.subset_closure ⟨i, hwH i⟩)
  have hR1' : ∀ x : KK, (x : P) ∈ adjoinVariables K' w → φ x ∈ adjoinVariables K'H wH := fun x hx => by
    obtain ⟨x', hx', hxx⟩ := hR1 hx
    have : x' = x := Subtype.ext hxx
    subst this; exact hx'
  have hR2 : adjoinVariables K'H wH ≤ Subfield.map φ ((adjoinVariables K' w).comap KK.subtype) := by
    refine sup_le (fun z hz => ?_) (Subfield.closure_le.2 ?_)
    · obtain ⟨c, hc, rfl⟩ := (hK'H z).1 hz
      exact ⟨c, (le_sup_left : K' ≤ adjoinVariables K' w) hc, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨w i, hwKK i⟩, (le_sup_right : Subfield.closure (Set.range w) ≤ adjoinVariables K' w)
        (Subfield.subset_closure ⟨i, rfl⟩), (hwH i).symm⟩
  have hiso : Isometry φ := AddMonoidHomClass.isometry_of_norm φ hφ
  have hinto : ∀ x : KK, (x : P) ∈ Kc → φ x ∈ KcH := fun x hx => by
    rw [← SetLike.mem_coe, hKc] at hx
    rw [← SetLike.mem_coe, hKcH]
    have hx' : x ∈ closure {z : KK | (z : P) ∈ adjoinVariables K' w} := by
      rw [closure_subtype]
      have hsub : (adjoinVariables K' w : Set P) ⊆ Subtype.val '' {z : KK | (z : P) ∈ adjoinVariables K' w} :=
        fun z hz => ⟨⟨z, hRK hz⟩, hz, rfl⟩
      exact closure_mono hsub hx
    exact map_mem_closure hiso.continuous hx' fun z hz => hR1' z hz
  have hA : IsClosed (φ '' {z : KK | (z : P) ∈ Kc}) := by
    have : CompleteSpace KK := hKK.completeSpace_coe
    have hcl : IsClosed {z : KK | (z : P) ∈ Kc} := by
      have : IsClosed (Kc : Set P) := by rw [hKc]; exact isClosed_closure
      exact this.preimage continuous_subtype_val
    exact ((hiso.isUniformInducing.isComplete_iff).2 hcl.isComplete).isClosed
  have hsurj : ∀ z ∈ KcH, ∃ x : KK, (x : P) ∈ Kc ∧ φ x = z := fun z hz => by
    rw [← SetLike.mem_coe, hKcH] at hz
    refine hA.closure_subset_iff.2 (fun z hz => ?_) hz
    obtain ⟨x, hx, rfl⟩ := hR2 hz
    refine ⟨x, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← SetLike.mem_coe, hKc]; exact subset_closure hx
  let f : Kc →+* KcH := (φ.comp (Subfield.inclusion hKcKK)).codRestrict KcH
    (fun x => hinto _ x.2)
  have hf : ∀ x : Kc, ((f x : KcH) : H) = φ ⟨x, hKcKK x.2⟩ := fun x => rfl
  have hfs : Function.Surjective f := fun z => by
    obtain ⟨x, hx, hxz⟩ := hsurj z z.2
    exact ⟨⟨x, hx⟩, Subtype.ext (by rw [hf, ← hxz])⟩
  let e : Kc ≃+* KcH := RingEquiv.ofBijective f ⟨f.injective, hfs⟩
  intro i
  by_cases hint : IsIntegral Kc (y : P)
  swap
  · rw [minpoly.eq_zero hint]; simpa using memTateAlgebra_zero K' w
  set p := minpoly Kc (y : P) with hp
  have hev : Polynomial.eval₂ (Subfield.inclusion hKcKK) y p = 0 := by
    apply Subtype.val_injective
    change KK.subtype _ = _
    rw [Polynomial.hom_eval₂]
    exact minpoly.aeval Kc (y : P)
  have key : p.map f = minpoly KcH (φ y) := by
    refine minpoly.eq_of_irreducible_of_monic ?_ ?_ ((minpoly.monic hint).map f)
    · have : p.map f = Polynomial.mapEquiv e p := rfl
      rw [this, MulEquiv.irreducible_iff]
      exact minpoly.irreducible hint
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have : (algebraMap KcH H).comp f = φ.comp (Subfield.inclusion hKcKK) :=
        RingHom.ext fun _ => rfl
      rw [this, ← Polynomial.hom_eval₂, hev, map_zero]
  have := hy i
  rw [← key, Polynomial.coeff_map, hf] at this
  exact memTateAlgebra_of_map_isometry KK hKK K' w hwKK hw1 φ hφ K'H hK'H wH hwH _ this

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
