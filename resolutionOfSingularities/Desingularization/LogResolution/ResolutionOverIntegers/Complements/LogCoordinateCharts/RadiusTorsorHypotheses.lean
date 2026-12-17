import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorChartHomogeneity
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem algebraMap_mem_spanIn_image {R₀ : Subalgebra k K} {R' : Subalgebra k K'} (h : R₀ ≤ comapBase (K := K) R') {X : Set K} {x : K}
    (hx : x ∈ spanIn R₀ X) : algebraMap K K' x ∈ spanIn R' (algebraMap K K' '' X) := by
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have ha : algebraMap K K' (a : K) ∈ R' := h a.2
    have he : algebraMap K K' (a • y) = (⟨_, ha⟩ : R') • algebraMap K K' y := by
      show algebraMap K K' ((a : K) * y) = algebraMap K K' (a : K) * algebraMap K K' y
      rw [map_mul]
    rw [he]; exact Submodule.smul_mem _ _ hy

def idealOfSpan (R : Subalgebra k K') (I : Set K') : Ideal R :=
  (Submodule.span R I).comap (Algebra.linearMap R K')

theorem mem_radical_of_mem_ideal_radical {R : Subalgebra k K'} {I : Set K'} {x : K'} (hx : x ∈ R)
    (h : (⟨x, hx⟩ : R) ∈ (idealOfSpan R I).radical) : x ∈ radicalIn R I := by
  obtain ⟨n, hn⟩ := h
  refine ⟨hx, n, ?_⟩
  have : ((⟨x, hx⟩ ^ n : R) : K') ∈ Submodule.span R I := hn
  unfold spanIn; simpa using this

theorem dominates_comapBase {R R1 : Subalgebra k K'} (h : Dominates R R1) : Dominates (comapBase (K := K) R) (comapBase R1) := by
  refine ⟨fun x hx => h.1 hx, ?_⟩
  rintro x ⟨hx, hnu⟩
  have hx' : algebraMap K K' x ∈ R1 := by simpa [comapBase] using hx
  have hnu' : ¬ IsUnitIn R1 (algebraMap K K' x) := by
    rintro ⟨-, h0, hi⟩
    apply hnu
    refine ⟨hx, fun h0' => h0 (by rw [h0', map_zero]), ?_⟩
    simpa [comapBase, map_inv₀] using hi
  obtain ⟨hxR, hnuR⟩ := h.2 ⟨hx', hnu'⟩
  refine ⟨by simpa [comapBase] using hxR, ?_⟩
  rintro ⟨-, h0, hi⟩
  apply hnuR
  refine ⟨hxR, fun h0' => h0 ((map_eq_zero_iff _ (algebraMap K K').injective).1 h0'), ?_⟩
  have : x⁻¹ ∈ comapBase (K := K) R := hi
  simpa [comapBase, map_inv₀] using this

theorem spanIn_subset_radical_of_subset {R' : Subalgebra k K'} {G P : Set K'} (hG : G ⊆ radicalIn R' P) : spanIn R' G ⊆ radicalIn R' P := by
  intro x hx
  have key : ∀ y ∈ Submodule.span R' G, ∃ hy : y ∈ R', (⟨y, hy⟩ : R') ∈ (idealOfSpan R' P).radical := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨hyR, n, hn⟩ := hG hy
      exact ⟨hyR, n, by
        show ((⟨y, hyR⟩ ^ n : R') : K') ∈ Submodule.span R' P
        simpa [spanIn] using hn⟩
    | zero => exact ⟨R'.zero_mem, (idealOfSpan R' P).radical.zero_mem⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1, hz2⟩ := hz
      exact ⟨R'.add_mem hy1 hz1, Ideal.add_mem _ hy2 hz2⟩
    | smul a y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      exact ⟨R'.mul_mem a.2 hy1, Ideal.mul_mem_left _ a hy2⟩
  obtain ⟨hx1, hx2⟩ := key x hx
  exact mem_radical_of_mem_ideal_radical hx1 hx2

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem ne_zero_of_boundaryIdeal_eq_spanIn (hv : VarietyProperties Λ) (hI : IdealSheafProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) :
    ∀ R₀ ∈ F.X, ∀ g, F.π R₀ = spanIn R₀ {g} → g ≠ 0 := by
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ hR => hv.pt F.var hR⟩
  intro R₀ hR₀ g hg hg0
  obtain ⟨-, -, T', -, ⟨f, hfT, hf0⟩, hT'⟩ := hI.at_pt hXX F.idl hR₀
  have hf : f ∈ F.π R₀ := by rw [hT']; exact Submodule.subset_span hfT
  rw [hg, hg0] at hf
  have hf' : f ∈ Submodule.span R₀ ({0} : Set K) := hf
  rw [Submodule.span_zero_singleton] at hf'
  exact hf0 ((Submodule.mem_bot _).1 hf')

theorem radiusTorsorHypotheses_space (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hI : IdealSheafProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {r₀ : ℕ} (hr : 0 < r₀)
    (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F F.X F.X F.π unitIdeal r₀ := by
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ hR => hv.pt F.var hR⟩
  have hπR : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => (hI.at_pt hXX F.idl hR).1
  refine RadiusTorsorGenerator.radiusTorsorHypotheses_of_generator hI F (hm.self F).1 hXX ⟨⊤, hv.top F.var⟩ F.inv hr F.idl F.πinv (fun R hR => ?_)
  obtain ⟨g, hg⟩ := hPr R hR
  have hp := hI.pull_self F.var F.idl hR
  have hgm : g ∈ F.π R := by rw [hg]; exact Submodule.subset_span rfl
  exact ⟨hπR R hR, hp ▸ hπR R hR, g, ne_zero_of_boundaryIdeal_eq_spanIn hv hI F R hR g hg, hπR R hR hgm, hg, by rw [hp, hg]⟩

theorem radiusTorsorHypotheses_normalizedBlowup_of_isOpenSubspace (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
    {J : IdealSheaf Λ K} {V : PointSpace Λ K} {r₀ : ℕ} (hr : 0 < r₀) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) (hJ : F.IsAdmissibleIdeal F.X J)
    (hVo : IsOpenSubspace V (normalizedBlowup F.X J)) (hVne : V.Nonempty) (hVinv : F.G.IsCoveredByHomogeneousCharts V) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r₀ := by
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ hR => hv.pt F.var hR⟩
  obtain ⟨hJi, hJinv, -⟩ := id hJ
  obtain ⟨hW₁var, hW₁mod, -, hW₁inv⟩ := hN.var F.var hJi
  have hW₁W₁ : IsOpenSubspace (normalizedBlowup F.X J) (normalizedBlowup F.X J) := ⟨subset_rfl, fun _ hR => hv.pt hW₁var hR⟩
  have hπR : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => (hI.at_pt hXX F.idl hR).1
  have hWmod : F.IsBlowupModel (normalizedBlowup F.X J) := hm.isModel_blowup (hm.self F).1 hJ
  have hpI := hI.pull_idl F.var hW₁W₁ hW₁mod.1 F.idl
  have hpIdl : IsCoherentIdeal (normalizedBlowup F.X J) (frameBoundaryIdeal F) := hpI.1
  have hpInv : F.G.IsHomogeneousIdeal (normalizedBlowup F.X J) (frameBoundaryIdeal F) := hpI.2.2 F.G F.inv (hW₁inv F.G F.inv hJinv) F.πinv
  have hPW : ∀ R ∈ normalizedBlowup F.X J, frameBoundaryIdeal F R ⊆ R ∧ pullback F.X F.π R ⊆ R ∧ ∃ g, g ≠ 0 ∧ g ∈ R ∧
      frameBoundaryIdeal F R = spanIn R {g} ∧ pullback F.X F.π R ⊆ spanIn R {g} := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hW₁mod.1 R hR
    obtain ⟨g, hg⟩ := hPr R₀ hR₀
    obtain ⟨A, -, hRA, -⟩ := hv.pt hW₁var hR
    have hloc : IsLocalSubalgebra R := (hb.spec_iff.1 hRA).1
    have heq : pullback F.X F.π R = spanIn R {g} := by
      rw [hI.pull_at F.var hR₀ hloc hd, hg, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd.1]
    have hle : pullback F.X F.π R ⊆ R := RadiusTorsor.pullback_subset_of_forall hπR R
    have hgm : g ∈ pullback F.X F.π R := by rw [heq]; exact Submodule.subset_span rfl
    exact ⟨hle, hle, g, ne_zero_of_boundaryIdeal_eq_spanIn hv hI F R₀ hR₀ g hg, hle hgm, heq, heq.le⟩
  exact RadiusTorsorGenerator.radiusTorsorHypotheses_of_generator hI F hWmod hVo hVne hVinv hr (RadiusTorsorGenerator.isCoherentIdeal_mono hVo.1 hpIdl)
    (RadiusTorsorGenerator.isHomogeneousIdeal_mono hVo.1 hpInv) (fun R hR => hPW R (hVo.1 hR))

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
