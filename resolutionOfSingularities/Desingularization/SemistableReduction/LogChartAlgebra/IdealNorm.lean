import Desingularization.SemistableReduction.LogChartAlgebra.ValuationCenter
namespace Desingularization.SemistableReduction.BirationalAlgebra.SeminormPointProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem idealNorm_eq_sSup_image {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hR : R ∈ W)
    (c : w.HasCenter R) : Desingularization.LogRegularModels.idealNorm W J w = sSup (w.v '' J R) := by
  unfold Desingularization.LogRegularModels.idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    obtain rfl := eq_of_hasCenter_of_isNormalVariety hW hR' hR c' c
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, c, f, hf, rfl⟩

theorem idealNorm_eq_v_of_forall_le {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hR : R ∈ W)
    (c : w.HasCenter R) {g : K} (hg : g ∈ J R) (hb : ∀ f ∈ J R, w.v f ≤ w.v g) : Desingularization.LogRegularModels.idealNorm W J w = w.v g := by
  rw [idealNorm_eq_sSup_image hW hR c]
  refine IsGreatest.csSup_eq ⟨⟨g, hg, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hb f hf

theorem exists_finite_spanIn_eq {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hR : R ∈ W) :
    ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ J R = Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  have sub : Desingularization.LogRegularModels.spec A ⊆ W := by rw [hWs]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA
  obtain ⟨S, hS, hSA, hne, hJS⟩ := hJ A (hs A hA) sub
  obtain ⟨p, hp, rfl⟩ := hRA
  exact ⟨S, hS, hSA.trans (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p), hne, hJS _ ⟨p, hp, rfl⟩⟩

theorem exists_mem_forall_v_le_of_spanIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenter R) {S : Set K} (hS : S.Finite) (hne : S.Nonempty)
    (hSR : S ⊆ R) : ∃ g ∈ S, ∀ f ∈ Desingularization.LogRegularModels.spanIn R S, f ∈ R ∧ w.v f ≤ w.v g := by
  obtain ⟨g, hg, hmax⟩ := Set.exists_max_image S w.v hS hne
  exact ⟨g, hg, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.toFun_le_of_mem_span c hSR (w.nonneg g) hmax⟩

theorem exists_mem_idealNorm_eq_toFun {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    (hR : R ∈ W) (c : w.HasCenter R) : ∃ g ∈ J R, ∃ S : Set K, J R = Desingularization.LogRegularModels.spanIn R S ∧
      (∀ f ∈ J R, f ∈ R ∧ w.v f ≤ w.v g) ∧ Desingularization.LogRegularModels.idealNorm W J w = w.v g := by
  obtain ⟨S, hS, hSR, ⟨f0, hf0, -⟩, hJS⟩ := exists_finite_spanIn_eq hW hJ hR
  obtain ⟨g, hg, hb⟩ := exists_mem_forall_v_le_of_spanIn c hS ⟨f0, hf0⟩ hSR
  have hgJ : g ∈ J R := by rw [hJS]; exact Submodule.subset_span hg
  have hb' : ∀ f ∈ J R, f ∈ R ∧ w.v f ≤ w.v g := fun f hf => hb f (hJS ▸ hf)
  exact ⟨g, hgJ, S, hJS, hb', idealNorm_eq_v_of_forall_le hW hR c hgJ fun f hf => (hb' f hf).2⟩

theorem idealNorm_attained_on_finite_gens {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} {T : Set K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    (hR : R ∈ W) (c : w.HasCenter R) (hT : T.Finite) (hne : T.Nonempty) (hTR : T ⊆ R) (hJ : J R = Desingularization.LogRegularModels.spanIn R T) :
    (∃ g ∈ T, Desingularization.LogRegularModels.idealNorm W J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ Desingularization.LogRegularModels.idealNorm W J w := by
  obtain ⟨g, hg, hb⟩ := exists_mem_forall_v_le_of_spanIn c hT hne hTR
  have hgJ : g ∈ J R := by rw [hJ]; exact Submodule.subset_span hg
  have e := idealNorm_eq_v_of_forall_le hW hR c hgJ fun f hf => (hb f (hJ ▸ hf)).2
  exact ⟨⟨g, hg, e⟩, fun f hf => e ▸ (hb f (hJ ▸ hf)).2⟩

theorem idealNorm_eq_of_subset {V W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVW : V ⊆ W)
    (h : ∃ R ∈ V, w.HasCenter R) : Desingularization.LogRegularModels.idealNorm V J w = Desingularization.LogRegularModels.idealNorm W J w := by
  obtain ⟨R, hR, c⟩ := h
  unfold Desingularization.LogRegularModels.idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    exact ⟨R', hVW hR', c', f, hf, rfl⟩
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    obtain rfl := eq_of_hasCenter_of_isNormalVariety hW hR' (hVW hR) c' c
    exact ⟨R', hR, c', f, hf, rfl⟩

theorem idealNorm_pull_of_liesOver {W W' : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hW' : Desingularization.LogRegularModels.IsNormalVariety W')
    (hO : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver W' W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (h : ∃ R ∈ W', w.HasCenter R) : Desingularization.LogRegularModels.idealNorm W' (Desingularization.LogRegularModels.pullback W J) w = Desingularization.LogRegularModels.idealNorm W J w := by
  obtain ⟨R', hR', c'⟩ := h
  obtain ⟨R, hR, hd⟩ := hO R' hR'
  have c := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.hasCenter_of_dominates c' hd
  obtain ⟨g, hg, S, -, hb, e⟩ := exists_mem_idealNorm_eq_toFun hW hJ hR c
  rw [e]
  have hX : {f | ∃ R₀ ∈ W, Desingularization.LogRegularModels.Dominates R' R₀ ∧ f ∈ J R₀} ⊆ J R := by
    rintro f ⟨R₀, hR₀, hd₀, hf⟩
    obtain rfl := eq_of_hasCenter_of_isNormalVariety hW hR₀ hR (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.hasCenter_of_dominates c' hd₀) c
    exact hf
  refine idealNorm_eq_v_of_forall_le hW' hR' c' (Submodule.subset_span ⟨R, hR, hd, hg⟩) fun f hf => ?_
  exact (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.toFun_le_of_mem_span c' (fun x hx => hd.1 (hb x (hX hx)).1) (w.nonneg g)
    (fun x hx => (hb x (hX hx)).2) f hf).2

end Desingularization.SemistableReduction.BirationalAlgebra.SeminormPointProperties
