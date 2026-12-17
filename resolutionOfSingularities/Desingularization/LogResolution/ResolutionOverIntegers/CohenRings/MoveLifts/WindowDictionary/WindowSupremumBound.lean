import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowDictionary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace IdealNormMonotonicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self_of_isNormalSeparatedVariety {X : BirationalSpace k K} (h : IsNormalSeparatedVariety X) : IsOpenIn X X := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := h
  refine ⟨le_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨B, hB, hRB⟩ := hR'
  refine ⟨B, hch B hB, hRB, ?_⟩
  rw [hX]
  exact Set.subset_biUnion_of_mem hB

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun _ hx => hS hx) R.zero_mem
    (fun x y _ _ hx hy => R.add_mem hx hy) (fun a _ _ hx => ?_) hx
  rw [Algebra.smul_def]
  exact R.mul_mem a.2 hx

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem apply_subset_of_isCoherentIdeal {W : BirationalSpace k K} {J : IdealSheaf k K} (hWo : IsOpenIn W W) (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hsub⟩ := hWo.2 R hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hsub
  obtain ⟨p, hp, rfl⟩ := hRA
  rw [hJS _ ⟨p, hp, rfl⟩]
  exact spanIn_subset (fun x hx => le_localizationAt A p (hSA hx))

theorem idealNorm_mono {W : BirationalSpace k K} {J J' : IdealSheaf k K} (hWo : IsOpenIn W W) (hJ' : IsCoherentIdeal W J')
    (hsub : ∀ R ∈ W, J R ⊆ J' R) (w : SeminormPoint k K) : idealNorm W J w ≤ idealNorm W J' w := by
  unfold idealNorm
  by_cases hS : {t | ∃ R ∈ W, w.HasCenterOn R ∧ ∃ f ∈ J R, t = w.v f}.Nonempty
  · have hb : BddAbove {t | ∃ R ∈ W, w.HasCenterOn R ∧ ∃ f ∈ J' R, t = w.v f} := by
      refine ⟨1, ?_⟩
      rintro t ⟨R, hR, hc, f, hf, rfl⟩
      exact (hc.2 f (apply_subset_of_isCoherentIdeal hWo hJ' hR hf)).1
    refine csSup_le hS ?_
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    exact le_csSup hb ⟨R, hR, hc, f, hsub R hR hf, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [hS, Real.sSup_empty]
    apply Real.sSup_nonneg
    rintro t ⟨R, -, -, f, -, rfl⟩
    exact w.nonneg f

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity in
theorem untiltIdealNorm_nonneg (W : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (J : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K') (P : UntiltPoint V k K' t) : 0 ≤ untiltIdealNorm W J P := by
  unfold untiltIdealNorm
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  unfold UntiltPoint.seminorm
  split_ifs <;> simp
end

end IdealNormMonotonicity

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
