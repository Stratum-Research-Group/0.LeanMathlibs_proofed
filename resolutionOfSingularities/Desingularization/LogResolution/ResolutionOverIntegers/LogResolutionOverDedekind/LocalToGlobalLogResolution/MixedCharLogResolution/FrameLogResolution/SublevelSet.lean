import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalIdealOperations
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTailProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SeparatingAdmissibleIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogBlowupInModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelTubeNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelIdealPrincipalization

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem boundaryIdealWithDivisors_subset_pullback (X : PointSpace k K) (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K))
    (R : Subalgebra k K) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) D R ⊆ pullback X π R := by
  show ((Submodule.span R _ : Submodule R K) : Set K) ⊆ ((Submodule.span R _ : Submodule R K) : Set K)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have e : a * b = (⟨b, hb.1⟩ : R) • a := by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
  rw [e]
  exact Submodule.smul_mem _ _ ha

theorem isMonomialIdealAt_idealAdd {B I J : IdealSheaf k K} {R : Subalgebra k K} (hI : IsMonomialIdealAt B I R) (hJ : IsMonomialIdealAt B J R) :
    IsMonomialIdealAt B (idealAdd I J) R := by
  unfold IsMonomialIdealAt at *
  have hsub : ∀ {T : Set K}, T ⊆ idealAdd I J R → T ∩ boundaryMonoid B R ⊆ idealAdd I J R ∩ boundaryMonoid B R :=
    fun h x hx => ⟨h hx.1, hx.2⟩
  have hIs : I R ⊆ idealAdd I J R := fun x hx => Submodule.subset_span (Or.inl hx)
  have hJs : J R ⊆ idealAdd I J R := fun x hx => Submodule.subset_span (Or.inr hx)
  apply Set.Subset.antisymm
  · show ((Submodule.span R (I R ∪ J R) : Submodule R K) : Set K) ⊆ _
    refine Submodule.span_le.2 ?_
    rintro x (hx | hx)
    · rw [hI] at hx
      exact Submodule.span_mono (hsub hIs) hx
    · rw [hJ] at hx
      exact Submodule.span_mono (hsub hJs) hx
  · show ((Submodule.span R _ : Submodule R K) : Set K) ⊆ ((Submodule.span R (I R ∪ J R) : Submodule R K) : Set K)
    exact Submodule.span_le.2 (fun x hx => hx.1)

theorem sublevelSet_mono {j : ℕ} (F : EquivariantBoundaryVariety k K j) (a b : IdealSheaf k K) {x y : ℝ} (h : x ≤ y) :
    sublevelSet F a b x ⊆ sublevelSet F a b y := by
  rintro w ⟨hL, hw⟩
  refine ⟨hL, hw.trans (mul_le_mul_of_nonneg_right h ?_)⟩
  unfold idealNorm
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  exact w.nonneg f

theorem isTubeNeighborhood_of_subset {j : ℕ} (F : EquivariantBoundaryVariety k K j) {V : PointSpace k K} {C C' : Set (LocalSeminorm k K)} (h : C' ⊆ C)
    (hN : IsTubeNeighborhood F V C) : IsTubeNeighborhood F V C' := by
  obtain ⟨hL, O, hO, hCO, hOt⟩ := hN
  exact ⟨h.trans hL, O, hO, h.trans hCO, hOt⟩

theorem level_le_of_le {r n n' : ℕ} (hr : 0 < r) (h : n ≤ n') : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.level r n' ≤ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.level r n := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.level
  apply Real.exp_le_exp.2
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

theorem level_eq (r n : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.level r n = Real.exp (-((((n : ℚ) / r : ℚ)) : ℝ)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.level
  push_cast
  rfl

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isPrincipalAt_pullback_of_dominates_liesOver (hI : IdealSheafProperties k) {X Wa : PointSpace k K} (hX : IsNormalVariety X) (hWa : IsNormalVariety Wa) (hOv : LiesOver Wa X)
    {A : IdealSheaf k K} {R0 S : Subalgebra k K} (hR0 : R0 ∈ Wa) (hloc : IsLocalSubalgebra S) (hd : Dominates S R0)
    (hP : IsPrincipalAt (pullback X A) R0) : IsPrincipalAt (pullback X A) S := by
  obtain ⟨g, hg⟩ := hP
  refine ⟨g, ?_⟩
  rw [← hI.pull_pull hX hWa hOv hloc ⟨R0, hR0, hd⟩, hI.pull_at hWa hR0 hloc hd, hg,
    ComponentHypersurface.spanIn_spanIn_of_le hd.1]

theorem isPrincipalAt_pullback_of_dominates (hI : IdealSheafProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {A : IdealSheaf k K} (hA : IsCoherentIdeal X A)
    {R0 S : Subalgebra k K} (hR0 : R0 ∈ X) (hloc : IsLocalSubalgebra S) (hd : Dominates S R0) (hP : IsPrincipalAt A R0) :
    IsPrincipalAt (pullback X A) S := by
  have hOv : LiesOver X X := fun R hR => ⟨R, hR, le_rfl, le_rfl⟩
  exact isPrincipalAt_pullback_of_dominates_liesOver hI hX hX hOv hR0 hloc hd
    (PrincipalityTransfer.isPrincipalAt_congr (hI.pull_self hX hA hR0).symm hP)

theorem isMonomialIdealAt_of_isPrincipalAt (hI : IdealSheafProperties k) {V : PointSpace k K} (hVV : IsOpenSubspace V V) {B J : IdealSheaf k K} (hJ : IsCoherentIdeal V J)
    {R : Subalgebra k K} (hR : R ∈ V) (hP : IsPrincipalAt J R) (hB : B R ⊆ radicalIn R (J R)) : IsMonomialIdealAt B J R := by
  obtain ⟨hsubR, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hVV hJ hR
  obtain ⟨g, hg⟩ := hP
  have hfJ : f ∈ J R := by
    rw [hT]
    exact Submodule.subset_span hfT
  have hgJ : g ∈ J R := by
    rw [hg]
    exact Submodule.subset_span (Set.mem_singleton g)
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg] at hfJ
    have : f ∈ (Submodule.span R ({0} : Set K)) := hfJ
    rw [Submodule.span_singleton_eq_bot.2 rfl] at this
    exact hf0 ((Submodule.mem_bot R).1 this)
  have hgM : g ∈ boundaryMonoid B R := by
    refine ⟨hsubR hgJ, hg0, fun x hx => ?_⟩
    obtain ⟨hxR, n, hn⟩ := hB hx
    refine ⟨hxR, n, ?_⟩
    rw [hg, DivisorReindexing.spanIn_spanIn] at hn
    exact hn
  unfold IsMonomialIdealAt
  rw [hg]
  apply Set.Subset.antisymm
  · show ((Submodule.span R {g} : Submodule R K) : Set K) ⊆ ((Submodule.span R _ : Submodule R K) : Set K)
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2
      (Submodule.subset_span ⟨Submodule.subset_span (Set.mem_singleton g), hgM⟩))
  · show ((Submodule.span R _ : Submodule R K) : Set K) ⊆ ((Submodule.span R {g} : Submodule R K) : Set K)
    exact Submodule.span_le.2 (fun x hx => hx.1)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelIdealPrincipalization
