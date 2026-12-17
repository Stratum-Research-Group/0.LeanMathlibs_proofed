import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoidContraction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
universe u

theorem extendByClosureMonomial_of_modelProperties (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k)
    (hm0 : MonomialIdealIntersectColonPrime k) (hm1 : MonomialExpansionMinimalExponents k) : ExtendByClosureMonomial k := by
  intro K _ _ _ j F W V V₀ m hW hVW hV₀ _hne hsnc _hmI hmono R hR
  obtain ⟨C, hs⟩ := hsnc R hR
  have hWv : IsNormalVariety W := (hM.var hW).1
  have hπW : IsCoherentIdeal W (pullback F.X F.π) := (hM.var hW).2.2.2.1.1
  have hpt : ∀ {R}, R ∈ V → IsChartPoint R := fun hR => by
    obtain ⟨A, hA, hRA, -⟩ := hVW.2 _ hR
    exact ⟨A, hA, hRA⟩
  have h1R : MemSpanMinimalExponents R C.boundaryEquation := fun f hf hf0 => (hm1 K (pullback F.X F.π) R C (hpt hR) hs f hf hf0).2.1
  let Nf : {R' : Subalgebra k K // R' ∈ V₀ ∧ R ≤ R'} → Set K := fun i => {f | f ∈ R ∧ f ∈ m i.1}
  have hN : ∀ i, Nf i = spanIn R (Nf i ∩ boundaryMonoid (pullback F.X F.π) R) := by
    rintro ⟨R', hR'₀, hle⟩
    have hR'V : R' ∈ V := hV₀.1 hR'₀
    obtain ⟨C', hs'⟩ := hsnc R' hR'V
    have hRW := hVW.1 hR
    have hR'W := hVW.1 hR'V
    have hsp : R' ∈ spec R := (hV.gen hWv hRW).2 ⟨hR'W, hle⟩
    obtain ⟨hloc', hlocOf⟩ := hB.spec_iff.1 hsp
    have m0R := hm0 K (pullback F.X F.π) R C (hpt hR) hs
    have m0R' := hm0 K (pullback F.X F.π) R' C' (hpt hR'V) hs'
    exact contraction_eq_spanIn_boundaryMonoid C C' hs hs' (pullback_boundaryIdeal_subset F R) (pullback_boundaryIdeal_subset F R') (hI.gen hWv hπW hRW hR'W hle) hle hlocOf.2
      (fun hz => (hB.span_loc hlocOf).1 hz)
      (fun T hT => (spanIn_mono hT).trans (hB.nonU_add hloc').subset)
      (fun i => m0R.2.2 {i}) (fun j => m0R'.2.2 {j}) m0R.2.1 (fun S => (m0R.2.2 S).2)
      (fun f hf hf0 => hm1 K (pullback F.X F.π) R C (hpt hR) hs f hf hf0) (hmono R' hR'₀)
  have key := inter_eq_spanIn_inter_boundaryMonoid C hs (pullback_boundaryIdeal_subset F R) h1R Nf hN
  have e : extendByClosure V₀ m R = {f | f ∈ R ∧ ∀ i, f ∈ Nf i} := by
    ext f
    constructor
    · rintro ⟨hfR, hf⟩
      exact ⟨hfR, fun i => ⟨hfR, hf i.1 i.2.1 i.2.2⟩⟩
    · rintro ⟨hfR, hf⟩
      exact ⟨hfR, fun R' hR' hle => (hf ⟨R', hR', hle⟩).2⟩
  unfold IsMonomialIdealAt
  rw [e]
  exact key

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
