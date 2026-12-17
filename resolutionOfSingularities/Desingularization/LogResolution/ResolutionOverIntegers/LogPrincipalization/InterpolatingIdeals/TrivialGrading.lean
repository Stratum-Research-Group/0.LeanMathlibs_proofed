import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def trivialGrading : TorusGrading k K 0 where
  pc := fun _ => ⊤
  one := Submodule.mem_top
  mul := fun _ _ _ _ _ _ => Submodule.mem_top
  inv := fun _ _ _ => Submodule.mem_top
  indep := iSupIndep_subsingleton _
  frac := fun x => ⟨x, Submodule.mem_iSup_of_mem 0 Submodule.mem_top, 1,
    Submodule.mem_iSup_of_mem 0 Submodule.mem_top, one_ne_zero, by rw [div_one]⟩

theorem trivialGrading_inv (A : Subalgebra k K) : (trivialGrading : TorusGrading k K 0).IsHomogeneous A := fun x hx =>
  Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨Submodule.mem_top, hx⟩)

theorem trivialGrading_hom (f : K) : IsHomogeneous (trivialGrading : TorusGrading k K 0) f := ⟨0, Submodule.mem_top⟩

theorem trivialGrading_invIdeal {W : PointSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal W J) : (trivialGrading : TorusGrading k K 0).IsHomogeneousIdeal W J := by
  intro A hA _ hAW
  obtain ⟨S, -, hSA, -, hS⟩ := h A hA hAW
  exact ⟨S, hSA, fun f _ => trivialGrading_hom f, hS⟩

theorem trivialGrading_invSpace {j : ℕ} {G : TorusGrading k K j} {W : PointSpace k K} (h : G.IsCoveredByHomogeneousCharts W) :
    (trivialGrading : TorusGrading k K 0).IsCoveredByHomogeneousCharts W := by
  intro R hR
  obtain ⟨A, hA, -, hRA, hAW⟩ := h R hR
  exact ⟨A, hA, trivialGrading_inv A, hRA, hAW⟩

def forgetTorus {j : ℕ} (F : EquivariantBoundaryVariety k K j) : EquivariantBoundaryVariety k K 0 where
  X := F.X
  G := trivialGrading
  π := F.π
  var := F.var
  inv := trivialGrading_invSpace F.inv
  idl := F.idl
  πinv := trivialGrading_invIdeal F.idl
  reg := F.reg
  p := F.p
  p_prime := F.p_prime
  p_nonunit := F.p_nonunit
  pπ := F.pπ
  πdeg0 := by
    intro R hR
    obtain ⟨A, hA, -, hRA, hAX, S, hSA, -, hS⟩ := F.πdeg0 R hR
    exact ⟨A, hA, trivialGrading_inv A, hRA, hAX, S, hSA, fun _ _ => Submodule.mem_top, hS⟩

theorem radiusTorsorHypotheses_forgetGrading {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} {N D : IdealSheaf k K} {r : ℕ} (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V N D r) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses (forgetTorus F) W V N D r := by
  obtain ⟨⟨J, ⟨hJi, -, hJc⟩, hW⟩, hVW, hne, hinv, hr, hN, hD, -, -, hND, hM⟩ := hH
  exact ⟨⟨J, ⟨hJi, trivialGrading_invIdeal hJi, hJc⟩, hW⟩, hVW, hne, trivialGrading_invSpace hinv, hr, hN, hD, trivialGrading_invIdeal hN,
    trivialGrading_invIdeal hD, hND, hM⟩

theorem torsorData_trivialGrading {j : ℕ} {G : TorusGrading k K j} {V : PointSpace k K} {N D : IdealSheaf k K} {A : Subalgebra k K} {m₁ m₂ : K}
    (hD : IsRadiusTorsorChartData G V N D A m₁ m₂) : IsRadiusTorsorChartData (trivialGrading : TorusGrading k K 0) V N D A m₁ m₂ :=
  ⟨hD.1, trivialGrading_inv A, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, ⟨0, Submodule.mem_top⟩, ⟨0, Submodule.mem_top⟩,
    hD.2.2.2.2.2.2.2⟩

theorem spanIn_sdiff_zero (R : Subalgebra k K) (S : Set K) : spanIn R (S \ {0}) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_sdiff_singleton_zero]

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem radiusTorsorHypotheses_normalizedBlowup (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
    (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R) {J : IdealSheaf Λ K} (hJ : F.IsAdmissibleIdeal F.X J) {V : PointSpace Λ K}
    (hVo : IsOpenSubspace V (normalizedBlowup F.X J)) (hne : V.Nonempty) (hVinv : F.G.IsCoveredByHomogeneousCharts V) {r : ℕ} (hr : 0 < r) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r := by
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ hR => hv.pt F.var hR⟩
  obtain ⟨hJi, hJinv, -⟩ := id hJ
  obtain ⟨hW₁var, hW₁mod, -, hW₁inv⟩ := hN.var F.var hJi
  have hW₁W₁ : IsOpenSubspace (normalizedBlowup F.X J) (normalizedBlowup F.X J) := ⟨subset_rfl, fun _ hR => hv.pt hW₁var hR⟩
  have hπR : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => (hI.at_pt hXX F.idl hR).1
  have hgen : ∀ R₀ ∈ F.X, ∀ g, F.π R₀ = spanIn R₀ {g} → g ≠ 0 := by
    intro R₀ hR₀ g hg hg0
    obtain ⟨-, -, T', -, ⟨f, hfT, hf0⟩, hT'⟩ := hI.at_pt hXX F.idl hR₀
    have hf : f ∈ F.π R₀ := by rw [hT']; exact Submodule.subset_span hfT
    rw [hg, hg0] at hf
    have hf' : f ∈ Submodule.span R₀ ({0} : Set K) := hf
    rw [Submodule.span_zero_singleton] at hf'
    exact hf0 ((Submodule.mem_bot _).1 hf')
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
    exact ⟨hle, hle, g, hgen R₀ hR₀ g hg, hle hgm, heq, heq.le⟩
  exact TorsorLogResolution.RadiusTorsorGenerator.radiusTorsorHypotheses_of_generator hI F hWmod hVo hne hVinv hr (TorsorLogResolution.RadiusTorsorGenerator.isCoherentIdeal_mono hVo.1 hpIdl)
    (TorsorLogResolution.RadiusTorsorGenerator.isHomogeneousIdeal_mono hVo.1 hpInv) (fun R hR => hPW R (hVo.1 hR))

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading
