import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionInvertibility
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace IdealNormMonotonicity

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem spanIn_subset_radicalIn {R : Subalgebra Λ K} {S X : Set K} (h : X ⊆ radicalIn R S) : spanIn R X ⊆ radicalIn R S := by
  let I : Ideal R := (Submodule.span R S).comap (Algebra.linearMap R K)
  let N : Submodule R K := Submodule.map (Algebra.linearMap R K) (I.radical : Submodule R R)
  have hXN : X ⊆ N := by
    intro f hf
    obtain ⟨hfR, n, hn⟩ := h hf
    refine ⟨⟨f, hfR⟩, ⟨n, ?_⟩, rfl⟩
    show Algebra.linearMap R K (⟨f, hfR⟩ ^ n) ∈ Submodule.span R S
    simpa [spanIn] using hn
  have hNr : (N : Set K) ⊆ radicalIn R S := by
    rintro _ ⟨x, ⟨n, hn⟩, rfl⟩
    have hn' : Algebra.linearMap R K (x ^ n) ∈ Submodule.span R S := hn
    refine ⟨by simp, n, ?_⟩
    simpa [spanIn] using hn'
  exact fun y hy => hNr (Submodule.span_le.2 hXN hy)

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra Λ K} (h : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  have := TorusFrameDescent.subset_spanIn R' (spanIn R S) hx
  rwa [TorusFrameDescent.spanIn_spanIn_of_le h] at this

theorem idealNorm_mono {W : PointSpace Λ K} {J J' : IdealSheaf Λ K} (hWo : IsOpenSubspace W W) (hJ' : IsCoherentIdeal W J')
    (hsub : ∀ R ∈ W, J R ⊆ J' R) (w : LocalSeminorm Λ K) : idealNorm W J w ≤ idealNorm W J' w := by
  have idl_sub : ∀ {R : Subalgebra Λ K}, R ∈ W → J' R ⊆ R := by
    intro R hR
    obtain ⟨A, hA, hRA, hsA⟩ := hWo.2 R hR
    obtain ⟨S, -, hSA, -, hJS⟩ := hJ' A hA hsA
    rw [hJS R hRA]
    obtain ⟨q, hq, rfl⟩ := hRA
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ localizationAt A q)
      (fun _ hx => Algebra.subset_adjoin (Set.mem_union_left _ (hSA hx))) (Subalgebra.zero_mem _)
      (fun x y _ _ hx hy => Subalgebra.add_mem _ hx hy) (fun a _ _ hx => ?_) hx
    rw [Algebra.smul_def]; exact Subalgebra.mul_mem _ a.2 hx
  unfold idealNorm
  by_cases hS : {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ J R, t = w.v f}.Nonempty
  · have hb : BddAbove {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ J' R, t = w.v f} := by
      refine ⟨1, ?_⟩
      rintro t ⟨R, hR, hc, f, hf, rfl⟩
      exact (hc.2 f (idl_sub hR hf)).1
    refine csSup_le hS ?_
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    exact le_csSup hb ⟨R, hR, hc, f, hsub R hR hf, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [hS, Real.sSup_empty]
    apply Real.sSup_nonneg
    rintro t ⟨R, -, -, f, -, rfl⟩
    exact w.nonneg f

end
end IdealNormMonotonicity

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
