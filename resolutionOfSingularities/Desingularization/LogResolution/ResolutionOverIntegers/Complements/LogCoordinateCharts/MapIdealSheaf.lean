import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormalizedStrictTransformOpen
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapLocalSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
universe u

variable {Λ : Type u} [CommRing Λ]

section
variable {K : Type u} [Field K] [Algebra Λ K]

theorem isOpenIn_self {W : PointSpace Λ K} (hW : IsNormalVariety W) : IsOpenSubspace W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  refine ⟨A, hch A hA, hRA, ?_⟩
  rw [hWs]; exact Set.subset_biUnion_of_mem hA

end

section
variable {K KY : Type u} [Field K] [Algebra Λ K] [Field KY] [Algebra Λ KY]

theorem exists_spanIn_image_eq_singleton {η R : Subalgebra Λ KY} {S : Subalgebra Λ K} (ρ : η →ₐ[Λ] K) (hRη : R ≤ η)
    (hRS : (R.comap η.val).map ρ ≤ S) {g : KY} (hg : g ∈ R) :
    ∃ g', spanIn S (ρ '' {x : η | (x : KY) ∈ spanIn R {g}}) = spanIn S {g'} := by
  have hgη : g ∈ η := hRη hg
  refine ⟨ρ ⟨g, hgη⟩, Set.Subset.antisymm ?_ ?_⟩
  · unfold spanIn
    apply Submodule.span_le.2
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (show (x : KY) ∈ Submodule.span R {g} from hx)
    have haη : (a : KY) ∈ η := hRη a.2
    have hx' : x = ⟨a, haη⟩ * ⟨g, hgη⟩ := by
      apply Subtype.ext; rw [← ha]; rfl
    have hmem : ρ ⟨a, haη⟩ ∈ S := by
      apply hRS
      exact Subalgebra.mem_map.2 ⟨⟨a, haη⟩, (Subalgebra.mem_comap _ _ _).2 a.2, rfl⟩
    rw [hx', map_mul]
    exact Submodule.mem_span_singleton.2 ⟨⟨_, hmem⟩, rfl⟩
  · unfold spanIn
    apply Submodule.span_mono
    rintro _ rfl
    exact ⟨⟨g, hgη⟩, Submodule.subset_span rfl, rfl⟩

end

section
variable {K K0 : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  [Field K0] [Algebra Λ K0] [FaithfulSMul Λ K0]

theorem mem_spec_mapSubalgebra_iff (hB : ChartAxioms Λ) (φ : K ≃ₐ[Λ] K0) {D : Subalgebra Λ K} {S0 : Subalgebra Λ K0} :
    S0 ∈ spec (mapSubalgebra φ D) ↔ mapSubalgebra φ.symm S0 ∈ spec D := by
  conv_lhs => rw [← mapSubalgebra_mapSubalgebra_symm φ S0]
  exact mapSubalgebra_mem_spec_mapSubalgebra_iff φ hB

end

section
variable {K K0 : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K0] [Algebra Λ K0] [FaithfulSMul Λ K0]

theorem comap_eq_mapSubalgebra_symm (ψ : K ≃ₐ[Λ] K0) (R : Subalgebra Λ K0) : R.comap ψ.toAlgHom = mapSubalgebra ψ.symm R := by
  conv_lhs => rw [← mapSubalgebra_mapSubalgebra_symm ψ R]
  exact comap_mapSubalgebra ψ _

theorem isAdmissibleIdeal_mapIdealSheaf (hB : ChartAxioms Λ) (hI : IdealSheafProperties Λ) (φ : K ≃ₐ[Λ] K0) (F0 : EquivariantBoundaryVariety Λ K0 0) {X1 : PointSpace Λ K}
    {P J1 : IdealSheaf Λ K} (hX : ∀ R : Subalgebra Λ K0, R ∈ F0.X ↔ R.comap φ.toAlgHom ∈ X1)
    (hπ : ∀ R ∈ F0.X, F0.π R = (fun f => φ f) '' P (R.comap φ.toAlgHom))
    (hJ : IsCoherentIdeal X1 J1) (hc : IsCosupportedIn X1 J1 P) : F0.IsAdmissibleIdeal F0.X (mapIdealSheaf φ J1) := by
  have hX' : ∀ R : Subalgebra Λ K0, R ∈ F0.X ↔ mapSubalgebra φ.symm R ∈ X1 := fun R => by
    rw [hX, comap_eq_mapSubalgebra_symm]
  have hidl : IsCoherentIdeal F0.X (mapIdealSheaf φ J1) := by
    intro A hA hAsub
    have hA' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (mapSubalgebra φ.symm A) := isNormalAffineChart_mapSubalgebra φ.symm hB hA
    have hsub' : spec (mapSubalgebra φ.symm A) ⊆ X1 := by
      intro R' hR'
      have h1 : mapSubalgebra φ R' ∈ spec A := by
        have := (mapSubalgebra_mem_spec_mapSubalgebra_iff φ hB).2 hR'
        rwa [mapSubalgebra_mapSubalgebra_symm] at this
      have := (hX' _).1 (hAsub h1)
      rwa [mapSubalgebra_symm_mapSubalgebra] at this
    obtain ⟨T, hTf, hTA, ⟨f, hfT, hf0⟩, hT⟩ := hJ _ hA' hsub'
    refine ⟨(φ : K → K0) '' T, hTf.image _, ?_, ⟨_, ⟨f, hfT, rfl⟩, (map_ne_zero _).2 hf0⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      have := (apply_mem_mapSubalgebra_iff φ (R := mapSubalgebra φ.symm A)).2 (hTA ht)
      rwa [mapSubalgebra_mapSubalgebra_symm] at this
    · intro R hR
      have hR' : mapSubalgebra φ.symm R ∈ spec (mapSubalgebra φ.symm A) := by
        rw [← mapSubalgebra_mapSubalgebra_symm φ A, mem_spec_mapSubalgebra_iff hB φ] at hR
        exact hR
      show (φ : K → K0) '' J1 (mapSubalgebra φ.symm R) = _
      rw [hT _ hR', ← spanIn_mapSubalgebra_image, mapSubalgebra_mapSubalgebra_symm]
  refine ⟨hidl, idealSheaf_inv_of_grading_zero _ hidl, ?_⟩
  intro R hR
  rw [hI.pull_self F0.var F0.idl hR, hπ R hR, comap_eq_mapSubalgebra_symm]
  have hc' := hc _ ((hX' R).1 hR)
  have := Set.image_mono (f := (φ : K → K0)) hc'
  rw [← radicalIn_mapSubalgebra_image, mapSubalgebra_mapSubalgebra_symm] at this
  exact this

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.OpenSubspaceTransport
