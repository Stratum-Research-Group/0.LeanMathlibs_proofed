import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ComapDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SurjectiveOverWithBoundaryPullback
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']

def IsSurjectiveOverWithBoundaryPullback {j j' : ℕ} (ι : K →ₐ[Λ] K') (F : EquivariantBoundaryVariety Λ K j) (F' : EquivariantBoundaryVariety Λ K' j') : Prop :=
  (∀ R' ∈ F'.X, ∃ R ∈ F.X, Dominates (R'.comap ι) R) ∧ (∀ R ∈ F.X, ∃ R' ∈ F'.X, Dominates (R'.comap ι) R) ∧
  (∀ R' ∈ F'.X, ∀ R ∈ F.X, Dominates (R'.comap ι) R → pullback F'.X F'.π R' = spanIn R' (ι '' pullback F.X F.π R))

theorem exists_one_notMem_pullback_of_isSurjectiveOver {j j' : ℕ} {ι : K →ₐ[Λ] K'} {F : EquivariantBoundaryVariety Λ K j} {F' : EquivariantBoundaryVariety Λ K' j'} [FaithfulSMul Λ K]
    [FaithfulSMul Λ K']
    (hO : IsSurjectiveOverWithBoundaryPullback ι F F') (h : ∃ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R) : ∃ R' ∈ F'.X, (1 : K') ∉ pullback F'.X F'.π R' := by
  obtain ⟨R, hR, h1⟩ := h
  obtain ⟨R', hR', hd⟩ := hO.2.1 R hR
  refine ⟨R', hR', ?_⟩
  have hPsub : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => ideal_subset_of_isCoherentIdeal F.var F.idl hR
  have hn := pullback_subset_nonUnitsIn hPsub h1
  have hsub : ι '' pullback F.X F.π R ⊆ nonUnitsIn R' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((dominates_comap_iff ι).1 hd).2 x (hn hx)
  rw [hO.2.2 R' hR' R hR hd]
  intro h1'
  have h2 : (1 : K') ∈ spanIn R' (nonUnitsIn R') := Submodule.span_mono hsub h1'
  rw [NormalAffineChart.spanIn_nonUnitsIn_eq (isLocalSubalgebra_of_mem F'.var hR')] at h2
  exact h2.2 ⟨one_mem _, one_ne_zero, by simp⟩

theorem isSurjectiveOverWithBoundaryPullback_id {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) [FaithfulSMul Λ K] : IsSurjectiveOverWithBoundaryPullback (AlgHom.id Λ K) F F := by
  have hd : ∀ R : Subalgebra Λ K, Dominates (R.comap (AlgHom.id Λ K)) R :=
    fun R => (dominates_comap_iff _).2 ⟨fun x hx => hx, fun x hx => hx⟩
  refine ⟨fun R' hR' => ⟨R', hR', hd R'⟩, fun R hR => ⟨R, hR, hd R⟩, ?_⟩
  intro R' hR' R hR h
  have e : R = R' := eq_of_dominates F.var hR hR' (isLocalSubalgebra_comap _ (isLocalSubalgebra_of_mem F.var hR')) h (hd R')
  subst e
  rw [AlgHom.coe_id, Set.image_id]
  exact (congrArg (fun s : Submodule R K => (s : Set K)) (Submodule.span_eq (Submodule.span R _))).symm
end

section
variable {Λ K' K'' : Type u} [CommRing Λ] [Field K'] [Field K''] [Algebra Λ K'] [Algebra K' K''] [Algebra Λ K'']
  [IsScalarTower Λ K' K'']

theorem comapBase_eq_comap (R'' : Subalgebra Λ K'') : comapBase (K := K') R'' = R''.comap (IsScalarTower.toAlgHom Λ K' K'') := rfl

theorem pullToExtension_eq_spanIn_image [FaithfulSMul Λ K'] [FaithfulSMul Λ K''] {X : PointSpace Λ K'} (hX : IsNormalVariety X) {J : IdealSheaf Λ K'} {R'' : Subalgebra Λ K''}
    (hR'' : IsLocalSubalgebra R'') {R' : Subalgebra Λ K'} (hR' : R' ∈ X) (hd : Dominates (comapBase R'') R') :
    pullToExtension X J R'' = spanIn R'' (IsScalarTower.toAlgHom Λ K' K'' '' J R') := by
  unfold pullToExtension
  have hS : {f | ∃ R ∈ X, Dominates (comapBase R'') R ∧ f ∈ J R} = J R' := by
    ext f
    constructor
    · rintro ⟨R1, hR1, hd1, hf⟩
      have e : R1 = R' := eq_of_dominates hX hR1 hR' (isLocalSubalgebra_comapBase hR'') hd1 hd
      subst e
      exact hf
    · intro hf
      exact ⟨R', hR', hd, hf⟩
  rw [hS, IsScalarTower.coe_toAlgHom']

theorem pullback_eq_spanIn_of_pullToExtension_principal [FaithfulSMul Λ K'] [FaithfulSMul Λ K''] {j' j'' : ℕ} {F' : EquivariantBoundaryVariety Λ K' j'} {F'' : EquivariantBoundaryVariety Λ K'' j''}
    (hon : IsSurjectiveOnLocalRings F'.X F''.X) (hπ : ∀ R'' ∈ F''.X, pullback F''.X F''.π R'' = pullToExtension F'.X (pullback F'.X F'.π) R'')
    {g : K'} (hg : ∀ R' ∈ F'.X, pullback F'.X F'.π R' = spanIn R' {g}) :
    ∀ R'' ∈ F''.X, pullback F''.X F''.π R'' = spanIn R'' {algebraMap K' K'' g} := by
  intro R'' hR''
  obtain ⟨R', hR', hd⟩ := hon.1 R'' hR''
  rw [hπ R'' hR'', pullToExtension_eq_spanIn_image F'.var (isLocalSubalgebra_of_mem F''.var hR'') hR' hd, hg R' hR',
    spanIn_image_spanIn (IsScalarTower.toAlgHom Λ K' K'') (R := R') (R' := R'') (fun x hx => hd.1 hx),
    Set.image_singleton, IsScalarTower.coe_toAlgHom']
end

section
variable {Λ K K' K'' : Type u} [CommRing Λ] [Field K] [Field K'] [Field K''] [Algebra Λ K] [Algebra Λ K']
  [Algebra K' K''] [Algebra Λ K''] [IsScalarTower Λ K' K'']

theorem isSurjectiveOverWithBoundaryPullback_comp [FaithfulSMul Λ K] [FaithfulSMul Λ K'] [FaithfulSMul Λ K''] {j j' j'' : ℕ} {ι : K →ₐ[Λ] K'} {F : EquivariantBoundaryVariety Λ K j}
    {F' : EquivariantBoundaryVariety Λ K' j'} {F'' : EquivariantBoundaryVariety Λ K'' j''} (hO : IsSurjectiveOverWithBoundaryPullback ι F F') (hon : IsSurjectiveOnLocalRings F'.X F''.X)
    (hπ : ∀ R'' ∈ F''.X, pullback F''.X F''.π R'' = pullToExtension F'.X (pullback F'.X F'.π) R'') :
    IsSurjectiveOverWithBoundaryPullback ((IsScalarTower.toAlgHom Λ K' K'').comp ι) F F'' := by
  refine ⟨?_, ?_, ?_⟩
  · intro R'' hR''
    obtain ⟨R', hR', hd'⟩ := hon.1 R'' hR''
    obtain ⟨R, hR, hd⟩ := hO.1 R' hR'
    exact ⟨R, hR, dominates_comap_comp hd' hd⟩
  · intro R hR
    obtain ⟨R', hR', hd⟩ := hO.2.1 R hR
    obtain ⟨R'', hR'', hd'⟩ := hon.2 R' hR'
    exact ⟨R'', hR'', dominates_comap_comp hd' hd⟩
  · intro R'' hR'' R hR hdR
    obtain ⟨R', hR', hd'⟩ := hon.1 R'' hR''
    obtain ⟨R0, hR0, hd0⟩ := hO.1 R' hR'
    have e : R0 = R := eq_of_dominates F.var hR0 hR (isLocalSubalgebra_comap _ (isLocalSubalgebra_of_mem F''.var hR'')) (dominates_comap_comp hd' hd0) hdR
    subst e
    rw [hπ R'' hR'', pullToExtension_eq_spanIn_image F'.var (isLocalSubalgebra_of_mem F''.var hR'') hR' hd', hO.2.2 R' hR' R0 hR0 hd0,
      spanIn_image_spanIn (IsScalarTower.toAlgHom Λ K' K'') (R := R') (R' := R'') (fun x hx => hd'.1 hx),
      Set.image_image]
    rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SurjectiveOverWithBoundaryPullback
