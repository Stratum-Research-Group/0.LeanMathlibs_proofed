import Desingularization.SemistableReduction.LevelSubgroups.SupNormTruncation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

structure CoeffFieldCombination where
  r : ℕ
  c : Fin r → P
  h : Fin r → M
  hc : ∀ s, c s ∈ S.K'

variable {S}

noncomputable def CoeffFieldCombination.value (ρ : S.CoeffFieldCombination) : P := ∑ s, ρ.c s * η (ρ.h s)

noncomputable def CoeffFieldCombination.expansion (ρ : S.CoeffFieldCombination) : MvPowerSeries (Fin m) P := ∑ s, ρ.c s • S.ex (ρ.h s)

lemma CoeffFieldCombination.value_mem_actionRing (ρ : S.CoeffFieldCombination) : ρ.value ∈ S.AA :=
  S.AA.sum_mem fun s _ => S.AA.mul_mem (S.K'_AA _ (ρ.hc s)) (S.hL _)

lemma CoeffFieldCombination.isRestr_expansion (ρ : S.CoeffFieldCombination) : Desingularization.NonarchimedeanAnalysis.IsRestricted ρ.expansion := S.isRestricted_sum_smul_expansion _ _

variable (S) in
def CoeffFieldCombination.one : S.CoeffFieldCombination := ⟨1, fun _ => 1, fun _ => 1, fun _ => S.K'.one_mem⟩

lemma CoeffFieldCombination.one_value : (CoeffFieldCombination.one S).value = 1 := by
  show ∑ _s : Fin 1, (1 : P) * η ((1 : M) : K) = 1
  simp

lemma CoeffFieldCombination.one_expansion : (CoeffFieldCombination.one S).expansion = 1 := by
  show ∑ _s : Fin 1, (1 : P) • S.ex (1 : M) = 1
  simp

noncomputable def CoeffFieldCombination.mul (ρ σ : S.CoeffFieldCombination) : S.CoeffFieldCombination :=
  ⟨ρ.r * σ.r, fun i => ρ.c (finProdFinEquiv.symm i).1 * σ.c (finProdFinEquiv.symm i).2,
    fun i => ρ.h (finProdFinEquiv.symm i).1 * σ.h (finProdFinEquiv.symm i).2,
    fun i => S.K'.mul_mem (ρ.hc _) (σ.hc _)⟩

lemma CoeffFieldCombination.mul_value (ρ σ : S.CoeffFieldCombination) : (ρ.mul σ).value = ρ.value * σ.value := by
  show ∑ i : Fin (ρ.r * σ.r), ρ.c (finProdFinEquiv.symm i).1 * σ.c (finProdFinEquiv.symm i).2 *
    η ((ρ.h (finProdFinEquiv.symm i).1 * σ.h (finProdFinEquiv.symm i).2 : M)) = _
  simp only [CoeffFieldCombination.value, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MulMemClass.coe_mul, map_mul]
  ring

lemma CoeffFieldCombination.mul_expansion (ρ σ : S.CoeffFieldCombination) : (ρ.mul σ).expansion = ρ.expansion * σ.expansion := by
  show ∑ i : Fin (ρ.r * σ.r), (ρ.c (finProdFinEquiv.symm i).1 * σ.c (finProdFinEquiv.symm i).2) •
    S.ex (ρ.h (finProdFinEquiv.symm i).1 * σ.h (finProdFinEquiv.symm i).2) = _
  simp only [CoeffFieldCombination.expansion, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, smul_mul_smul_comm]

def CoeffFieldCombination.sub (ρ σ : S.CoeffFieldCombination) : S.CoeffFieldCombination :=
  ⟨ρ.r + σ.r, Fin.append ρ.c fun s => -σ.c s, Fin.append ρ.h σ.h, fun i => by
    refine Fin.addCases (fun s => ?_) (fun s => ?_) i
    · rw [Fin.append_left]; exact ρ.hc s
    · rw [Fin.append_right]; exact S.K'.neg_mem (σ.hc s)⟩

lemma CoeffFieldCombination.sub_value (ρ σ : S.CoeffFieldCombination) : (ρ.sub σ).value = ρ.value - σ.value := by
  show ∑ s : Fin (ρ.r + σ.r), Fin.append ρ.c (fun s => -σ.c s) s * η ((Fin.append ρ.h σ.h s : M) : K) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

lemma CoeffFieldCombination.sub_expansion (ρ σ : S.CoeffFieldCombination) : (ρ.sub σ).expansion = ρ.expansion - σ.expansion := by
  show ∑ s : Fin (ρ.r + σ.r), Fin.append ρ.c (fun s => -σ.c s) s • S.ex (Fin.append ρ.h σ.h s : M) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

noncomputable def CoeffFieldCombination.linearCombination {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (ρ : Fin d → S.CoeffFieldCombination) : S.CoeffFieldCombination :=
  ⟨∑ i, (ρ i).r, fun j => x (finSigmaFinEquiv.symm j).1 * (ρ _).c (finSigmaFinEquiv.symm j).2,
    fun j => (ρ _).h (finSigmaFinEquiv.symm j).2,
    fun j => S.K'.mul_mem (hx _) ((ρ _).hc _)⟩

lemma CoeffFieldCombination.linearCombination_value {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (ρ : Fin d → S.CoeffFieldCombination) :
    (CoeffFieldCombination.linearCombination x hx ρ).value = ∑ i, x i * (ρ i).value := by
  show ∑ j : Fin (∑ i, (ρ i).r), x (finSigmaFinEquiv.symm j).1 * (ρ _).c (finSigmaFinEquiv.symm j).2 *
    η ((ρ _).h (finSigmaFinEquiv.symm j).2) = _
  refine (Fintype.sum_equiv finSigmaFinEquiv.symm _
    (fun p : (Σ i, Fin (ρ i).r) => x p.1 * (ρ p.1).c p.2 * η ((ρ p.1).h p.2)) (fun j => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (ρ i).value = ∑ s, (ρ i).c s * η ((ρ i).h s) from rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma CoeffFieldCombination.linearCombination_expansion {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (ρ : Fin d → S.CoeffFieldCombination) :
    (CoeffFieldCombination.linearCombination x hx ρ).expansion = ∑ i, x i • (ρ i).expansion := by
  show ∑ j : Fin (∑ i, (ρ i).r), (x (finSigmaFinEquiv.symm j).1 * (ρ _).c (finSigmaFinEquiv.symm j).2) •
    S.ex ((ρ _).h (finSigmaFinEquiv.symm j).2) = _
  refine (Fintype.sum_equiv finSigmaFinEquiv.symm _
    (fun p : (Σ i, Fin (ρ i).r) => (x p.1 * (ρ p.1).c p.2) • S.ex ((ρ p.1).h p.2)) (fun j => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (ρ i).expansion = ∑ s, (ρ i).c s • S.ex ((ρ i).h s) from rfl, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [smul_smul]

noncomputable def applyOrZero (δ : S.AA ≃+* S.AA) (x : P) : P := by
  classical exact if hx : x ∈ S.AA then (δ ⟨x, hx⟩ : P) else 0

lemma applyOrZero_coe {δ : S.AA ≃+* S.AA} (c : S.AA) : applyOrZero δ (c : P) = (δ c : P) := by
  rw [applyOrZero, dif_pos c.2]

noncomputable def CoeffFieldCombination.mapCoeffs {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) (ρ : S.CoeffFieldCombination) : S.CoeffFieldCombination :=
  ⟨ρ.r, fun s => applyOrZero δ (ρ.c s), ρ.h, fun s => by
    have := S.base δ hδ ⟨ρ.c s, S.K'_AA _ (ρ.hc s)⟩ (ρ.hc s)
    rw [applyOrZero, dif_pos (S.K'_AA _ (ρ.hc s))]; exact this⟩

lemma norm_applyOrZero {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {x : P} (hx : x ∈ S.AA) : ‖applyOrZero δ x‖ = ‖x‖ := by
  rw [applyOrZero, dif_pos hx, S.iso δ hδ]

variable [CompleteSpace P]

lemma CoeffFieldCombination.mapCoeffs_value {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) (ρ : S.CoeffFieldCombination) : (ρ.mapCoeffs hδ).value = applyOrZero δ ρ.value := by
  have hy : (∑ s : Fin ρ.r, ρ.c s * η (ρ.h s)) ∈ S.AA := ρ.value_mem_actionRing
  show ∑ s : Fin ρ.r, applyOrZero δ (ρ.c s) * η (ρ.h s) = applyOrZero δ (∑ s : Fin ρ.r, ρ.c s * η (ρ.h s))
  conv_rhs => rw [applyOrZero, dif_pos hy]
  have e : (⟨∑ s, ρ.c s * η (ρ.h s), hy⟩ : S.AA) =
      ∑ s, (⟨ρ.c s, S.K'_AA _ (ρ.hc s)⟩ : S.AA) * ⟨η (ρ.h s), S.hL _⟩ :=
    Subtype.ext (by push_cast; rfl)
  rw [e, ← S.sum_automorphism_mul_eq hδ (fun s => ⟨ρ.c s, S.K'_AA _ (ρ.hc s)⟩) ρ.h]
  exact Finset.sum_congr rfl fun s _ => by rw [applyOrZero, dif_pos (S.K'_AA _ (ρ.hc s))]

lemma CoeffFieldCombination.supN_expansion {A : Subfield P} (hA : S.IsSmallSubfield A) (ρ : S.CoeffFieldCombination) : Desingularization.NonarchimedeanAnalysis.supNorm ρ.expansion = ‖ρ.value‖ :=
  S.supNorm_sum_smul_expansion_eq hA.K'A hA.exA hA.small _ ρ.hc _

lemma CoeffFieldCombination.isIntegralSeries_expansion {A : Subfield P} (hA : S.IsSmallSubfield A) (ρ : S.CoeffFieldCombination) (h1 : ‖ρ.value‖ ≤ 1) : IsIntegralSeries ρ.expansion :=
  (isIntegralSeries_iff_supNorm_le_one (isBounded_of_isRestricted ρ.isRestr_expansion)).2 (by rw [ρ.supN_expansion hA]; exact h1)

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
