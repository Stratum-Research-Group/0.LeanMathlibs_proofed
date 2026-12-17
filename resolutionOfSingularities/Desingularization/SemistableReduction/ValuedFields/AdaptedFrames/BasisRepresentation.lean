import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FiniteSupportSums
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExtensionData k P η M m)

structure Representation where
  r : ℕ
  c : Fin r → P
  h : Fin r → M
  hc : ∀ s, c s ∈ S.K'

variable {S}

noncomputable def Representation.coordinate (ρ : S.Representation) : P := ∑ s, ρ.c s * η (ρ.h s)

noncomputable def Representation.basisElement (ρ : S.Representation) : MvPowerSeries (Fin m) P := ∑ s, ρ.c s • S.ex (ρ.h s)

lemma Representation.y_mem (ρ : S.Representation) : ρ.coordinate ∈ S.AA :=
  S.AA.sum_mem fun s _ => S.AA.mul_mem (S.K'_AA _ (ρ.hc s)) (S.hL _)

lemma Representation.restrict (ρ : S.Representation) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted ρ.basisElement := S.isRestricted_linear _ _

variable (S) in
def Representation.one : S.Representation := ⟨1, fun _ => 1, fun _ => 1, fun _ => S.K'.one_mem⟩

lemma Representation.one_y : (Representation.one S).coordinate = 1 := by
  show ∑ _s : Fin 1, (1 : P) * η ((1 : M) : K) = 1
  simp

lemma Representation.one_e : (Representation.one S).basisElement = 1 := by
  show ∑ _s : Fin 1, (1 : P) • S.ex (1 : M) = 1
  simp

noncomputable def Representation.mul (ρ σ : S.Representation) : S.Representation :=
  ⟨ρ.r * σ.r, fun i => ρ.c (finProdFinEquiv.symm i).1 * σ.c (finProdFinEquiv.symm i).2,
    fun i => ρ.h (finProdFinEquiv.symm i).1 * σ.h (finProdFinEquiv.symm i).2,
    fun i => S.K'.mul_mem (ρ.hc _) (σ.hc _)⟩

lemma Representation.mul_y (ρ σ : S.Representation) : (ρ.mul σ).coordinate = ρ.coordinate * σ.coordinate := by
  show ∑ i : Fin (ρ.r * σ.r), ρ.c (finProdFinEquiv.symm i).1 * σ.c (finProdFinEquiv.symm i).2 *
    η ((ρ.h (finProdFinEquiv.symm i).1 * σ.h (finProdFinEquiv.symm i).2 : M)) = _
  simp only [Representation.coordinate, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MulMemClass.coe_mul, map_mul]
  ring

lemma Representation.mul_e (ρ σ : S.Representation) : (ρ.mul σ).basisElement = ρ.basisElement * σ.basisElement := by
  show ∑ i : Fin (ρ.r * σ.r), (ρ.c (finProdFinEquiv.symm i).1 * σ.c (finProdFinEquiv.symm i).2) •
    S.ex (ρ.h (finProdFinEquiv.symm i).1 * σ.h (finProdFinEquiv.symm i).2) = _
  simp only [Representation.basisElement, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, smul_mul_smul_comm]

def Representation.sub (ρ σ : S.Representation) : S.Representation :=
  ⟨ρ.r + σ.r, Fin.append ρ.c fun s => -σ.c s, Fin.append ρ.h σ.h, fun i => by
    refine Fin.addCases (fun s => ?_) (fun s => ?_) i
    · rw [Fin.append_left]; exact ρ.hc s
    · rw [Fin.append_right]; exact S.K'.neg_mem (σ.hc s)⟩

lemma Representation.sub_y (ρ σ : S.Representation) : (ρ.sub σ).coordinate = ρ.coordinate - σ.coordinate := by
  show ∑ s : Fin (ρ.r + σ.r), Fin.append ρ.c (fun s => -σ.c s) s * η ((Fin.append ρ.h σ.h s : M) : K) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

lemma Representation.sub_e (ρ σ : S.Representation) : (ρ.sub σ).basisElement = ρ.basisElement - σ.basisElement := by
  show ∑ s : Fin (ρ.r + σ.r), Fin.append ρ.c (fun s => -σ.c s) s • S.ex (Fin.append ρ.h σ.h s : M) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

noncomputable def Representation.linearMap {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (ρ : Fin d → S.Representation) : S.Representation :=
  ⟨∑ i, (ρ i).r, fun j => x (finSigmaFinEquiv.symm j).1 * (ρ _).c (finSigmaFinEquiv.symm j).2,
    fun j => (ρ _).h (finSigmaFinEquiv.symm j).2,
    fun j => S.K'.mul_mem (hx _) ((ρ _).hc _)⟩

lemma Representation.linear_y {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (ρ : Fin d → S.Representation) :
    (Representation.linearMap x hx ρ).coordinate = ∑ i, x i * (ρ i).coordinate := by
  show ∑ j : Fin (∑ i, (ρ i).r), x (finSigmaFinEquiv.symm j).1 * (ρ _).c (finSigmaFinEquiv.symm j).2 *
    η ((ρ _).h (finSigmaFinEquiv.symm j).2) = _
  refine (Fintype.sum_equiv finSigmaFinEquiv.symm _
    (fun p : (Σ i, Fin (ρ i).r) => x p.1 * (ρ p.1).c p.2 * η ((ρ p.1).h p.2)) (fun j => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (ρ i).coordinate = ∑ s, (ρ i).c s * η ((ρ i).h s) from rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma Representation.linear_e {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (ρ : Fin d → S.Representation) :
    (Representation.linearMap x hx ρ).basisElement = ∑ i, x i • (ρ i).basisElement := by
  show ∑ j : Fin (∑ i, (ρ i).r), (x (finSigmaFinEquiv.symm j).1 * (ρ _).c (finSigmaFinEquiv.symm j).2) •
    S.ex ((ρ _).h (finSigmaFinEquiv.symm j).2) = _
  refine (Fintype.sum_equiv finSigmaFinEquiv.symm _
    (fun p : (Σ i, Fin (ρ i).r) => (x p.1 * (ρ p.1).c p.2) • S.ex ((ρ p.1).h p.2)) (fun j => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (ρ i).basisElement = ∑ s, (ρ i).c s • S.ex ((ρ i).h s) from rfl, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [smul_smul]

noncomputable def differential (δ : S.AA ≃+* S.AA) (x : P) : P := by
  classical exact if hx : x ∈ S.AA then (δ ⟨x, hx⟩ : P) else 0

lemma distance_of {δ : S.AA ≃+* S.AA} (c : S.AA) : differential δ (c : P) = (δ c : P) := by
  rw [differential, dif_pos c.2]

noncomputable def Representation.map {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) (ρ : S.Representation) : S.Representation :=
  ⟨ρ.r, fun s => differential δ (ρ.c s), ρ.h, fun s => by
    have := S.base δ hδ ⟨ρ.c s, S.K'_AA _ (ρ.hc s)⟩ (ρ.hc s)
    rw [differential, dif_pos (S.K'_AA _ (ρ.hc s))]; exact this⟩

lemma norm_distance {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {x : P} (hx : x ∈ S.AA) : ‖differential δ x‖ = ‖x‖ := by
  rw [differential, dif_pos hx, S.iso δ hδ]

variable [CompleteSpace P]

lemma Representation.map_y {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) (ρ : S.Representation) : (ρ.map hδ).coordinate = differential δ ρ.coordinate := by
  have hy : (∑ s : Fin ρ.r, ρ.c s * η (ρ.h s)) ∈ S.AA := ρ.y_mem
  show ∑ s : Fin ρ.r, differential δ (ρ.c s) * η (ρ.h s) = differential δ (∑ s : Fin ρ.r, ρ.c s * η (ρ.h s))
  conv_rhs => rw [differential, dif_pos hy]
  have e : (⟨∑ s, ρ.c s * η (ρ.h s), hy⟩ : S.AA) =
      ∑ s, (⟨ρ.c s, S.K'_AA _ (ρ.hc s)⟩ : S.AA) * ⟨η (ρ.h s), S.hL _⟩ :=
    Subtype.ext (by push_cast; rfl)
  rw [e, ← S.sum_single hδ (fun s => ⟨ρ.c s, S.K'_AA _ (ρ.hc s)⟩) ρ.h]
  exact Finset.sum_congr rfl fun s _ => by rw [differential, dif_pos (S.K'_AA _ (ρ.hc s))]

lemma Representation.supNorm_e {A : Subfield P} (hA : S.Smallness A) (ρ : S.Representation) : supNorm ρ.basisElement = ‖ρ.coordinate‖ :=
  S.supNorm_linear_eq hA.K'A hA.exA hA.small _ ρ.hc _

lemma Representation.isIntegral {A : Subfield P} (hA : S.Smallness A) (ρ : S.Representation) (h1 : ‖ρ.coordinate‖ ≤ 1) : IsIntegralElement ρ.basisElement :=
  (isIntegral_iff_supNorm_le_one (hasBoundedCoeffs_of_isRestricted ρ.restrict)).2 (by rw [ρ.supNorm_e hA]; exact h1)

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
