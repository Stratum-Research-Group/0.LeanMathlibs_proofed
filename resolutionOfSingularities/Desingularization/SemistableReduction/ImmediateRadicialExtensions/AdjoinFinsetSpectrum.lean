import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AdjoinFinsetTensor
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open scoped ENNReal

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N]
  [IsUltrametricDist N'] [NormedAlgebra C N] [NormedAlgebra C N']

open Classical in
variable (C N') in
noncomputable def extendFromAdjoinFinset (s : Finset N) (p : (adjoinFinset C s ⊗[C] N' → ℝ) × (N ⊗[C] N' → ℝ≥0∞)) :
    N ⊗[C] N' → ℝ≥0∞ :=
  fun t => if h : ∃ u, adjoinFinsetTensorInclusion C N' s u = t then ENNReal.ofReal (p.1 h.choose) else p.2 t

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem continuous_extendFromAdjoinFinset (s : Finset N) : Continuous (extendFromAdjoinFinset C N' s) := by
  classical
  refine continuous_pi fun t => ?_
  by_cases h : ∃ u, adjoinFinsetTensorInclusion C N' s u = t
  · simp only [extendFromAdjoinFinset, dif_pos h]
    exact ENNReal.continuous_ofReal.comp ((continuous_apply _).comp continuous_fst)
  · simp only [extendFromAdjoinFinset, dif_neg h]
    exact (continuous_apply t).comp continuous_snd

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem extendFromAdjoinFinset_adjoinFinsetTensorInclusion (s : Finset N) (p : (adjoinFinset C s ⊗[C] N' → ℝ) × (N ⊗[C] N' → ℝ≥0∞)) (u : adjoinFinset C s ⊗[C] N') :
    extendFromAdjoinFinset C N' s p (adjoinFinsetTensorInclusion C N' s u) = ENNReal.ofReal (p.1 u) := by
  have h : ∃ u', adjoinFinsetTensorInclusion C N' s u' = adjoinFinsetTensorInclusion C N' s u := ⟨u, rfl⟩
  simp only [extendFromAdjoinFinset, dif_pos h]
  rw [adjoinFinsetTensorInclusion_injective s h.choose_spec]

variable (C N') in
noncomputable def adjoinFinsetSpectrumSet (s : Finset N) : Set (N ⊗[C] N' → ℝ≥0∞) :=
  extendFromAdjoinFinset C N' s '' (tensorSpectrum C (adjoinFinset C s) N' ×ˢ Set.univ)

theorem isConnected_adjoinFinsetSpectrumSet (s : Finset N) (h : IsConnected (tensorSpectrum C (adjoinFinset C s) N')) :
    IsConnected (adjoinFinsetSpectrumSet C N' s) := by
  refine (h.prod ⟨Set.univ_nonempty, ?_⟩).image _ (continuous_extendFromAdjoinFinset s).continuousOn
  rw [← Set.pi_univ]
  exact isPreconnected_univ_pi fun _ => isPreconnected_univ

theorem isCompact_adjoinFinsetSpectrumSet (s : Finset N) : IsCompact (adjoinFinsetSpectrumSet C N' s) :=
  (isCompact_tensorSpectrum.prod isCompact_univ).image (continuous_extendFromAdjoinFinset s)

theorem exists_tensorSpectrum_of_mem_adjoinFinsetSpectrumSet {s : Finset N} {z : N ⊗[C] N' → ℝ≥0∞} (hz : z ∈ adjoinFinsetSpectrumSet C N' s) :
    ∃ w ∈ tensorSpectrum C (adjoinFinset C s) N', ∀ u, z (adjoinFinsetTensorInclusion C N' s u) = ENNReal.ofReal (w u) := by
  obtain ⟨⟨w, z'⟩, ⟨hw, -⟩, rfl⟩ := hz
  exact ⟨w, hw, fun u => extendFromAdjoinFinset_adjoinFinsetTensorInclusion s _ u⟩

theorem ofReal_mem_adjoinFinsetSpectrumSet {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (s : Finset N) :
    (fun t => ENNReal.ofReal (x t)) ∈ adjoinFinsetSpectrumSet C N' s := by
  classical
  refine ⟨(fun u => x (adjoinFinsetTensorInclusion C N' s u), fun t => ENNReal.ofReal (x t)), ⟨comp_tensorMapLeft_mem_tensorSpectrum (adjoinFinset C s).val
    (fun a => rfl) hx, Set.mem_univ _⟩, ?_⟩
  funext t
  by_cases h : ∃ u, adjoinFinsetTensorInclusion C N' s u = t
  · simp only [extendFromAdjoinFinset, dif_pos h]
    rw [h.choose_spec]
  · simp only [extendFromAdjoinFinset, dif_neg h]

theorem adjoinFinsetSpectrumSet_subset_of_subset {s s' : Finset N} (hss : s ⊆ s') : adjoinFinsetSpectrumSet C N' s' ⊆ adjoinFinsetSpectrumSet C N' s := by
  classical
  intro z hz
  obtain ⟨w, hw, hzw⟩ := exists_tensorSpectrum_of_mem_adjoinFinsetSpectrumSet hz
  have hle : adjoinFinset C s ≤ adjoinFinset C s' := IntermediateField.adjoin.mono _ _ _ (by exact_mod_cast hss)
  let j := Algebra.TensorProduct.map (IntermediateField.inclusion hle) (AlgHom.id C N')
  have hj : ∀ u, adjoinFinsetTensorInclusion C N' s' (j u) = adjoinFinsetTensorInclusion C N' s u := by
    intro u
    have := funext_tmul_of_map_add (C := C) (f := fun u => adjoinFinsetTensorInclusion C N' s' (j u)) (g := fun u => adjoinFinsetTensorInclusion C N' s u)
      (fun a b => by simp) (fun a b => by simp) (fun a b => by simp [adjoinFinsetTensorInclusion, j])
    exact congrFun this u
  refine ⟨(fun u => w (j u), z), ⟨comp_tensorMapLeft_mem_tensorSpectrum (IntermediateField.inclusion hle) (fun a => rfl) hw,
    Set.mem_univ _⟩, ?_⟩
  funext t
  by_cases h : ∃ u, adjoinFinsetTensorInclusion C N' s u = t
  · simp only [extendFromAdjoinFinset, dif_pos h]
    have := hzw (j h.choose)
    rw [hj, h.choose_spec] at this
    exact this.symm
  · simp only [extendFromAdjoinFinset, dif_neg h]

theorem isConnected_tensorSpectrum_of_adjoinFinset (h : ∀ s : Finset N, IsConnectedTensorSpectrum C (adjoinFinset C s)) :
    ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C N N') := by
  intro N' _ _ _
  have hI : IsConnected (⋂ s : Finset N, adjoinFinsetSpectrumSet C N' s) := by
    refine isConnected_iInter_of_directed_of_isCompact ?_ (fun s => isCompact_adjoinFinsetSpectrumSet s) (fun s => isConnected_adjoinFinsetSpectrumSet s (h s N'))
    intro s s'
    classical
    exact ⟨s ∪ s', adjoinFinsetSpectrumSet_subset_of_subset Finset.subset_union_left, adjoinFinsetSpectrumSet_subset_of_subset Finset.subset_union_right⟩
  have hfin : ∀ z ∈ ⋂ s : Finset N, adjoinFinsetSpectrumSet C N' s, ∀ t, z t ≠ ∞ := by
    intro z hz t
    obtain ⟨s, u, rfl⟩ := exists_adjoinFinsetTensorInclusion_eq (C := C) (N' := N') t
    obtain ⟨w, -, hw⟩ := exists_tensorSpectrum_of_mem_adjoinFinsetSpectrumSet (Set.mem_iInter.1 hz s)
    rw [hw]; exact ENNReal.ofReal_ne_top
  have hX : tensorSpectrum C N N' = (fun z : N ⊗[C] N' → ℝ≥0∞ => fun t => (z t).toReal) ''
      ⋂ s : Finset N, adjoinFinsetSpectrumSet C N' s := by
    ext x
    constructor
    · intro hx
      refine ⟨fun t => ENNReal.ofReal (x t), Set.mem_iInter.2 fun s => ofReal_mem_adjoinFinsetSpectrumSet hx s, ?_⟩
      funext t
      exact ENNReal.toReal_ofReal (apply_nonneg_of_mem_tensorSpectrum hx t)
    · rintro ⟨z, hz, rfl⟩
      have key : ∀ (s : Finset N), ∃ w ∈ tensorSpectrum C (adjoinFinset C s) N', ∀ u,
          (z (adjoinFinsetTensorInclusion C N' s u)).toReal = w u := by
        intro s
        obtain ⟨w, hw, hzw⟩ := exists_tensorSpectrum_of_mem_adjoinFinsetSpectrumSet (Set.mem_iInter.1 hz s)
        exact ⟨w, hw, fun u => by rw [hzw, ENNReal.toReal_ofReal (apply_nonneg_of_mem_tensorSpectrum hw u)]⟩
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · obtain ⟨s, u, u', rfl, rfl⟩ := exists_adjoinFinsetTensorInclusion_eq_pair (C := C) (N' := N') a b
        obtain ⟨w, hw, hzw⟩ := key s
        simp only [← map_mul, hzw, map_mul_of_mem_tensorSpectrum hw]
      · obtain ⟨s, u, u', rfl, rfl⟩ := exists_adjoinFinsetTensorInclusion_eq_pair (C := C) (N' := N') a b
        obtain ⟨w, hw, hzw⟩ := key s
        simp only [← map_add, hzw]
        exact map_add_le_of_mem_tensorSpectrum hw u u'
      · classical
        obtain ⟨w, hw, hzw⟩ := key {a}
        have ha : a ∈ adjoinFinset C ({a} : Finset N) := IntermediateField.subset_adjoin _ _ (by simp)
        have e : a ⊗ₜ[C] b = adjoinFinsetTensorInclusion C N' {a} (⟨a, ha⟩ ⊗ₜ b) := by simp [adjoinFinsetTensorInclusion]
        simp only [e, hzw, apply_tmul_of_mem_tensorSpectrum hw]
        rfl
  rw [hX]
  refine hI.image _ (continuousOn_pi.2 fun t => ?_)
  exact ENNReal.continuousOn_toReal.comp (continuous_apply t).continuousOn
    (fun z hz => hfin z hz t)

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
