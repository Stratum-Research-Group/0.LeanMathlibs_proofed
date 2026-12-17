import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.PointCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem idealNorm_eq_sSup {W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hW : IsSeparatedVariety W) (hR : R ∈ W)
    (c : w.HasCenter R) : idealNorm W J w = sSup (w.v '' J R) := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    obtain rfl := eq_of_hasCenter_of_hasCenter hW hR' hR c' c
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, c, f, hf, rfl⟩

theorem idealNorm_eq_of_forall_le {W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hW : IsSeparatedVariety W) (hR : R ∈ W)
    (c : w.HasCenter R) {g : K} (hg : g ∈ J R) (hb : ∀ f ∈ J R, w.v f ≤ w.v g) : idealNorm W J w = w.v g := by
  rw [idealNorm_eq_sSup hW hR c]
  refine IsGreatest.csSup_eq ⟨⟨g, hg, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hb f hf

theorem exists_finite_generators {W : ModelSpace vk K} {J : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) (hR : R ∈ W) :
    ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ J R = span R S := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  have sub : spec A ⊆ W := by rw [hWs]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, hS, hSA, hne, hJS⟩ := hJ A (hs A hA) sub
  obtain ⟨p, hp, rfl⟩ := hRA
  exact ⟨S, hS, hSA.trans (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.le_localizationAt A p), hne, hJS _ ⟨p, hp, rfl⟩⟩

theorem exists_mem_forall_toFun_le_of_mem_span {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (c : w.HasCenter R) {S : Set K} (hS : S.Finite) (hne : S.Nonempty)
    (hSR : S ⊆ R) : ∃ g ∈ S, ∀ f ∈ span R S, f ∈ R ∧ w.v f ≤ w.v g := by
  obtain ⟨g, hg, hmax⟩ := Set.exists_max_image S w.v hS hne
  exact ⟨g, hg, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.toFun_le_of_mem_span c hSR (w.nonneg g) hmax⟩

theorem exists_mem_idealNorm_eq_toFun {W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J)
    (hR : R ∈ W) (c : w.HasCenter R) : ∃ g ∈ J R, ∃ S : Set K, J R = span R S ∧
      (∀ f ∈ J R, f ∈ R ∧ w.v f ≤ w.v g) ∧ idealNorm W J w = w.v g := by
  obtain ⟨S, hS, hSR, ⟨f0, hf0, -⟩, hJS⟩ := exists_finite_generators hW hJ hR
  obtain ⟨g, hg, hb⟩ := exists_mem_forall_toFun_le_of_mem_span c hS ⟨f0, hf0⟩ hSR
  have hgJ : g ∈ J R := by rw [hJS]; exact Submodule.subset_span hg
  have hb' : ∀ f ∈ J R, f ∈ R ∧ w.v f ≤ w.v g := fun f hf => hb f (hJS ▸ hf)
  exact ⟨g, hgJ, S, hJS, hb', idealNorm_eq_of_forall_le hW hR c hgJ fun f hf => (hb' f hf).2⟩

theorem exists_eq_idealNorm_and_le_of_span_eq {W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} {T : Set K} (hW : IsSeparatedVariety W)
    (hR : R ∈ W) (c : w.HasCenter R) (hT : T.Finite) (hne : T.Nonempty) (hTR : T ⊆ R) (hJ : J R = span R T) :
    (∃ g ∈ T, idealNorm W J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm W J w := by
  obtain ⟨g, hg, hb⟩ := exists_mem_forall_toFun_le_of_mem_span c hT hne hTR
  have hgJ : g ∈ J R := by rw [hJ]; exact Submodule.subset_span hg
  have e := idealNorm_eq_of_forall_le hW hR c hgJ fun f hf => (hb f (hJ ▸ hf)).2
  exact ⟨⟨g, hg, e⟩, fun f hf => e ▸ (hb f (hJ ▸ hf)).2⟩

theorem idealNorm_eq_of_subset {V W : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} (hW : IsSeparatedVariety W) (hVW : V ⊆ W)
    (h : ∃ R ∈ V, w.HasCenter R) : idealNorm V J w = idealNorm W J w := by
  obtain ⟨R, hR, c⟩ := h
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    exact ⟨R', hVW hR', c', f, hf, rfl⟩
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    obtain rfl := eq_of_hasCenter_of_hasCenter hW hR' (hVW hR) c' c
    exact ⟨R', hR, c', f, hf, rfl⟩

theorem idealNorm_pullback_of_isOver {W W' : ModelSpace vk K} {J : IdealSheaf vk K} {w : SeminormPoint vk K} (hW : IsSeparatedVariety W) (hW' : IsSeparatedVariety W')
    (hO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver W' W) (hJ : IsCoherentIdealSheaf W J) (h : ∃ R ∈ W', w.HasCenter R) : idealNorm W' (pullback W J) w = idealNorm W J w := by
  obtain ⟨R', hR', c'⟩ := h
  obtain ⟨R, hR, hd⟩ := hO R' hR'
  have c := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.hasCenter_of_dominates c' hd
  obtain ⟨g, hg, S, -, hb, e⟩ := exists_mem_idealNorm_eq_toFun hW hJ hR c
  rw [e]
  have hX : {f | ∃ R₀ ∈ W, Dominates R' R₀ ∧ f ∈ J R₀} ⊆ J R := by
    rintro f ⟨R₀, hR₀, hd₀, hf⟩
    obtain rfl := eq_of_hasCenter_of_hasCenter hW hR₀ hR (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.hasCenter_of_dominates c' hd₀) c
    exact hf
  refine idealNorm_eq_of_forall_le hW' hR' c' (Submodule.subset_span ⟨R, hR, hd, hg⟩) fun f hf => ?_
  exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.toFun_le_of_mem_span c' (fun x hx => hd.1 (hb x (hX hx)).1) (w.nonneg g)
    (fun x hx => (hb x (hX hx)).2) f hf).2

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties
