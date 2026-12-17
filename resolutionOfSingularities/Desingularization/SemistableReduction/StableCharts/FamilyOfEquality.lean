import Desingularization.SemistableReduction.StableCharts.CoordinateFamilyTransport
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselization
import Desingularization.SemistableReduction.StableCharts.ProductChartHenselization
import Desingularization.SemistableReduction.StableCharts.GaussTupleRestriction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem range_append {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    Set.range (Fin.append T u) = Set.range T ∪ Set.range u := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr ⟨i, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd m i, by simp⟩
    · exact ⟨Fin.natAdd j i, by simp⟩

theorem adjoinTuple_adjoinTuple (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinTuple (adjoinTuple K₀ T) u = adjoinTuple K₀ (Fin.append T u) := by
  simp only [adjoinTuple]
  rw [sup_assoc, ← IntermediateField.adjoin_union, range_append]

theorem adjoinTuple_single (L : IntermediateField k Ω) (u : Ω) : adjoinTuple L ![u] = L ⊔ k⟮u⟯ := by
  simp only [adjoinTuple]
  congr 2
  ext x
  simp [eq_comm]

theorem hasPosCorank_of_corank_pos (K : IntermediateField k Ω) (h : 0 < corank K) : HasPosCorank (normValuation Ω) K := by
  unfold corank at h
  unfold HasPosCorank
  have hfin : Algebra.trdeg k K < Cardinal.aleph0 := by
    by_contra hc
    push Not at hc
    rw [Cardinal.toNat_apply_of_aleph0_le hc] at h
    simp at h
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
  rw [hm] at h ⊢
  simp only [Cardinal.toNat_natCast] at h
  exact_mod_cast (by omega : _root_.Desingularization.rationalRank (_root_.Desingularization.restrict (_root_.Desingularization.SemistableReduction.FormalFlows.normValuation Ω) K) + _root_.Desingularization.residueTrdeg k (_root_.Desingularization.restrict (_root_.Desingularization.SemistableReduction.FormalFlows.normValuation Ω) K) < m)

theorem trdeg_finite_of_corank_pos (K : IntermediateField k Ω) (h : 0 < corank K) :
    Algebra.trdeg k K < Cardinal.aleph0 := by
  unfold corank at h
  by_contra hc
  push Not at hc
  rw [Cardinal.toNat_apply_of_aleph0_le hc] at h
  simp at h

theorem hasLocalMonomialization_of_atAllEmbeddings {K₀ : IntermediateField k Ω} (h : HasLocalMonomializationAtAllEmbeddings (normValuation Ω) K₀) : HasLocalMonomialization (normValuation Ω) K₀ := by
  have := h K₀.val
  rwa [IntermediateField.fieldRange_val] at this

theorem mem_henselization_of_mem {F : IntermediateField k Ω} {f : Ω} (hf : f ∈ F) : f ∈ Desingularization.henselization (normValuation Ω) F := by
  refine ⟨?_, fun ε hε => ⟨f, hf, by simpa using hε⟩⟩
  have : IsSeparable F (algebraMap F Ω ⟨f, hf⟩) := isSeparable_algebraMap _
  simpa using this

def familyOfEq {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : IsometricFamily K a) :
    IsometricFamily K' a where
  g := Φ.g
  iso := Φ.iso
  apply_param := Φ.apply_param
  hens_eq := by subst h; exact Φ.hens_eq

@[simp] theorem familyOfEq_toAlgEquiv {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω}
    (Φ : IsometricFamily K a) : (familyOfEq h Φ).g = Φ.g := rfl

theorem familyOfEq_isGroupLaw {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω}
    (Φ : IsometricFamily K a) (hΦ : Φ.IsGroupLaw) : (familyOfEq h Φ).IsGroupLaw := by
  subst h
  exact hΦ

end FlowStabilizationCorankSucc

namespace FlowStabilizationCorankSucc
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem nonempty_additiveActionData_of_fieldEq {K K' : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (h : K = K') {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (Φ : IsometricFamily K a) {j₀ : Fin N} (sd : EquivariantActions.AdditiveActionData Φ j₀) : Nonempty (EquivariantActions.AdditiveActionData (familyOfEq h Φ) j₀) := by
  subst h
  exact ⟨sd⟩

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
