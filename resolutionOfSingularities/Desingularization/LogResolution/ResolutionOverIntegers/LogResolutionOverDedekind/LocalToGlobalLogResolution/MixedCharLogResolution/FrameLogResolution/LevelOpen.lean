import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ListProdIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialBlowupCenter

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentHypersurface

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  apply Set.Subset.antisymm
  · intro z hz
    refine Submodule.span_induction (p := fun z _ => z ∈ spanIn R' S) ?_
      (zero_mem (Submodule.span R' S))
      (fun x y _ _ hx hy => add_mem hx hy) (fun s x _ hx => Submodule.smul_mem _ s hx) hz
    intro x hx
    refine Submodule.span_induction (p := fun z _ => z ∈ spanIn R' S)
      (fun y hy => Submodule.subset_span hy)
      (zero_mem (Submodule.span R' S)) (fun x y _ _ hx hy => add_mem hx hy)
      (fun s x _ hx => ?_) hx
    have e : s • x = (⟨(s : K), h s.2⟩ : R') • x := by
      simp only [Subalgebra.smul_def, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem isLocalSubalgebra_of_mem_normalizedBlowup [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {S : Subalgebra k K}
    (h : S ∈ normalizedBlowup W J) : IsLocalSubalgebra S := by
  obtain ⟨R, -, j, -, -, A, -, ⟨P, hP, rfl⟩, -⟩ := h
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP

theorem isPrincipalAt_of_dominates (hI : IdealSheafProperties k) [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) {Wa : PointSpace k K}
    (hWa : IsNormalVariety Wa)
    (hOv : LiesOver Wa F.X) {R0 S : Subalgebra k K} (hR0 : R0 ∈ Wa) (hloc : IsLocalSubalgebra S)
    (hd : Dominates S R0)
    (hP : IsPrincipalAt (pullback F.X F.π) R0) : IsPrincipalAt (pullback F.X F.π) S := by
  obtain ⟨g, hg⟩ := hP
  refine ⟨g, ?_⟩
  rw [← hI.pull_pull F.var hWa hOv hloc ⟨R0, hR0, hd⟩, hI.pull_at hWa hR0 hloc hd, hg,
    spanIn_spanIn_of_le hd.1]

theorem isMonomialAt_powAddDivisorIdeal_of_eq_unit {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin m → Set (Subalgebra k K))
    (JJ : IdealSheaf k K)
    (Ds : Set (Subalgebra k K)) (e : ℕ) (R : Subalgebra k K) (hA : JJ R = (R : Set K)) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback F.X F.π) D (idealMul JJ (powAddDivisorIdeal JJ Ds e)) R ∧
      pullback F.X F.π R ⊆ radicalIn R (idealMul JJ (powAddDivisorIdeal JJ Ds e) R) := by
  have h1 : (1 : K) ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := one_mem_boundaryMonoid (boundaryIdealWithDivisors_subset F D R)
  have hKK := idealMul_powAddDivisorIdeal_eq JJ Ds e R
  have hone : Submodule.span R (R : Set K) = 1 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (fun x hx => Submodule.mem_one.2 ⟨⟨x, hx⟩, rfl⟩)
    · rw [Submodule.one_eq_span]
      exact Submodule.span_mono (by simp)
  have hIDle : Submodule.span R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds R) ≤ 1 :=
    Submodule.span_le.2 (fun x hx => Submodule.mem_one.2 ⟨⟨x, hx.1⟩, rfl⟩)
  have hM : idealMul JJ (powAddDivisorIdeal JJ Ds e) R = ((1 : Submodule R K) : Set K) := by
    rw [hKK, hA, hone, one_pow, sup_eq_left.2 hIDle, one_mul]
  refine ⟨isMonomialIdealAt_of_isMonomiallyGenerated (IsMonomiallyGenerated.one h1) hM, fun f hf => ⟨pullback_boundaryIdeal_subset F R hf, 1, ?_⟩⟩
  rw [pow_one, hM]
  exact Submodule.subset_span (Submodule.mem_one.2 ⟨⟨f, pullback_boundaryIdeal_subset F R hf⟩, rfl⟩)

end

section
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem isOpenSubspace_levelOpen {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {a b : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (ha : F.IsAdmissibleIdeal F.X a) (hb : F.IsAdmissibleIdeal F.X b)
    {W V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W)
    (r n : ℕ) :
    IsOpenSubspace (levelOpen F V a b r n) V := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p
  have hpa := (hI.ops ha.1 ha.1).2.2.1 r
  have hpb := (hI.ops hb.1 hb.1).2.2.1 r
  have hpπ := (hI.ops F.idl F.idl).2.2.1 n
  have hm := (hI.ops hpb hpπ).1
  have hl := (hI.ops hpa hm).2.1
  have hOv : LiesOver V F.X := fun R hR => MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM hW (hVW.1 hR)
  have hVV := isOpenSubspace_self_of_isOpenSubspace hVW
  have hpI := (hI.pull_idl F.var hVV hOv hl).1
  have hpJ := (hI.pull_idl F.var hVV hOv hm).1
  have hle := (hI.le_open hVV hpI hpJ).1
  have e : levelOpen F V a b r n =
      {R ∈ V | pullback F.X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow F.π n))) R ⊆
        pullback F.X (idealMul (idealPow b r) (idealPow F.π n)) R} := by
    ext R
    constructor
    · rintro ⟨hR, he⟩
      exact ⟨hR, he.le⟩
    · rintro ⟨hR, hs⟩
      exact ⟨hR, Set.Subset.antisymm hs
        (IdealNormLevelNeighborhood.pullback_mono (fun R' => IdealNormLevelNeighborhood.subset_idealAdd_right _ _ R') R)⟩
  rw [e]
  exact hle

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentHypersurface
