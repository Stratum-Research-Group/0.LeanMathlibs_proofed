import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FiberFamilies
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

open scoped ENNReal

section
variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [IsUltrametricDist N]
  [IsUltrametricDist N'] [NormedAlgebra C N] [NormedAlgebra C N']

open Classical in
variable (C N') in
noncomputable def fiberMorphism (s : Finset N) (p : (fiberFamily C s ⊗[C] N' → ℝ) × (N ⊗[C] N' → ℝ≥0∞)) :
    N ⊗[C] N' → ℝ≥0∞ :=
  fun t => if h : ∃ u, fiberInclusion C N' s u = t then ENNReal.ofReal (p.1 h.choose) else p.2 t

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem continuous_pointSection (s : Finset N) : Continuous (fiberMorphism C N' s) := by
  classical
  refine continuous_pi fun t => ?_
  by_cases h : ∃ u, fiberInclusion C N' s u = t
  · simp only [fiberMorphism, dif_pos h]
    exact ENNReal.continuous_ofReal.comp ((continuous_apply _).comp continuous_fst)
  · simp only [fiberMorphism, dif_neg h]
    exact (continuous_apply t).comp continuous_snd

omit [IsUltrametricDist N] [IsUltrametricDist N'] in
theorem pointSection_apply (s : Finset N) (p : (fiberFamily C s ⊗[C] N' → ℝ) × (N ⊗[C] N' → ℝ≥0∞)) (u : fiberFamily C s ⊗[C] N') :
    fiberMorphism C N' s p (fiberInclusion C N' s u) = ENNReal.ofReal (p.1 u) := by
  have h : ∃ u', fiberInclusion C N' s u' = fiberInclusion C N' s u := ⟨u, rfl⟩
  simp only [fiberMorphism, dif_pos h]
  rw [inclusions_injective s h.choose_spec]

variable (C N') in
noncomputable def zeroLocusFamily (s : Finset N) : Set (N ⊗[C] N' → ℝ≥0∞) :=
  fiberMorphism C N' s '' (specPair C (fiberFamily C s) N' ×ˢ Set.univ)

theorem isConnected_approxSets (s : Finset N) (h : _root_.IsConnected (specPair C (fiberFamily C s) N')) :
    _root_.IsConnected (zeroLocusFamily C N' s) := by
  refine (h.prod ⟨Set.univ_nonempty, ?_⟩).image _ (continuous_pointSection s).continuousOn
  rw [← Set.pi_univ]
  exact isPreconnected_univ_pi fun _ => isPreconnected_univ

theorem isCompact_approxSets (s : Finset N) : IsCompact (zeroLocusFamily C N' s) :=
  (isCompact_spectralNorm.prod isCompact_univ).image (continuous_pointSection s)

theorem approxSets_eq {s : Finset N} {z : N ⊗[C] N' → ℝ≥0∞} (hz : z ∈ zeroLocusFamily C N' s) :
    ∃ w ∈ specPair C (fiberFamily C s) N', ∀ u, z (fiberInclusion C N' s u) = ENNReal.ofReal (w u) := by
  obtain ⟨⟨w, z'⟩, ⟨hw, -⟩, rfl⟩ := hz
  exact ⟨w, hw, fun u => pointSection_apply s _ u⟩

theorem mem_approxSets {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') (s : Finset N) :
    (fun t => ENNReal.ofReal (x t)) ∈ zeroLocusFamily C N' s := by
  classical
  refine ⟨(fun u => x (fiberInclusion C N' s u), fun t => ENNReal.ofReal (x t)), ⟨restrict_mem (fiberFamily C s).val
    (fun a => rfl) hx, Set.mem_univ _⟩, ?_⟩
  funext t
  by_cases h : ∃ u, fiberInclusion C N' s u = t
  · simp only [fiberMorphism, dif_pos h]
    rw [h.choose_spec]
  · simp only [fiberMorphism, dif_neg h]

theorem approxSets_antitone {s s' : Finset N} (hss : s ⊆ s') : zeroLocusFamily C N' s' ⊆ zeroLocusFamily C N' s := by
  classical
  intro z hz
  obtain ⟨w, hw, hzw⟩ := approxSets_eq hz
  have hle : fiberFamily C s ≤ fiberFamily C s' := IntermediateField.adjoin.mono _ _ _ (by exact_mod_cast hss)
  let j := Algebra.TensorProduct.map (IntermediateField.inclusion hle) (AlgHom.id C N')
  have hj : ∀ u, fiberInclusion C N' s' (j u) = fiberInclusion C N' s u := by
    intro u
    have := tensorProduct_funext (C := C) (f := fun u => fiberInclusion C N' s' (j u)) (g := fun u => fiberInclusion C N' s u)
      (fun a b => by simp) (fun a b => by simp) (fun a b => by simp [fiberInclusion, j])
    exact congrFun this u
  refine ⟨(fun u => w (j u), z), ⟨restrict_mem (IntermediateField.inclusion hle) (fun a => rfl) hw,
    Set.mem_univ _⟩, ?_⟩
  funext t
  by_cases h : ∃ u, fiberInclusion C N' s u = t
  · simp only [fiberMorphism, dif_pos h]
    have := hzw (j h.choose)
    rw [hj, h.choose_spec] at this
    exact this.symm
  · simp only [fiberMorphism, dif_neg h]

theorem isConnectedAt_of_fg (h : ∀ s : Finset N, IsConnectedAt C (fiberFamily C s)) :
    ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      _root_.IsConnected (specPair C N N') := by
  intro N' _ _ _
  have hI : _root_.IsConnected (⋂ s : Finset N, zeroLocusFamily C N' s) := by
    refine isConnected_iInter_directed ?_ (fun s => isCompact_approxSets s) (fun s => isConnected_approxSets s (h s N'))
    intro s s'
    classical
    exact ⟨s ∪ s', approxSets_antitone Finset.subset_union_left, approxSets_antitone Finset.subset_union_right⟩
  have hfin : ∀ z ∈ ⋂ s : Finset N, zeroLocusFamily C N' s, ∀ t, z t ≠ ∞ := by
    intro z hz t
    obtain ⟨s, u, rfl⟩ := iUnion_range_inclusion (C := C) (N' := N') t
    obtain ⟨w, -, hw⟩ := approxSets_eq (Set.mem_iInter.1 hz s)
    rw [hw]; exact ENNReal.ofReal_ne_top
  have hX : specPair C N N' = (fun z : N ⊗[C] N' → ℝ≥0∞ => fun t => (z t).toReal) ''
      ⋂ s : Finset N, zeroLocusFamily C N' s := by
    ext x
    constructor
    · intro hx
      refine ⟨fun t => ENNReal.ofReal (x t), Set.mem_iInter.2 fun s => mem_approxSets hx s, ?_⟩
      funext t
      exact ENNReal.toReal_ofReal (spectralNorm_nonneg hx t)
    · rintro ⟨z, hz, rfl⟩
      have key : ∀ (s : Finset N), ∃ w ∈ specPair C (fiberFamily C s) N', ∀ u,
          (z (fiberInclusion C N' s u)).toReal = w u := by
        intro s
        obtain ⟨w, hw, hzw⟩ := approxSets_eq (Set.mem_iInter.1 hz s)
        exact ⟨w, hw, fun u => by rw [hzw, ENNReal.toReal_ofReal (spectralNorm_nonneg hw u)]⟩
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · obtain ⟨s, u, u', rfl, rfl⟩ := exists_inclusion_mem (C := C) (N' := N') a b
        obtain ⟨w, hw, hzw⟩ := key s
        simp only [← map_mul, hzw, spectralNorm_mul hw]
      · obtain ⟨s, u, u', rfl, rfl⟩ := exists_inclusion_mem (C := C) (N' := N') a b
        obtain ⟨w, hw, hzw⟩ := key s
        simp only [← map_add, hzw]
        exact spectralNorm_add hw u u'
      · classical
        obtain ⟨w, hw, hzw⟩ := key {a}
        have ha : a ∈ fiberFamily C ({a} : Finset N) := IntermediateField.subset_adjoin _ _ (by simp)
        have e : a ⊗ₜ[C] b = fiberInclusion C N' {a} (⟨a, ha⟩ ⊗ₜ b) := by simp [fiberInclusion]
        simp only [e, hzw, spectralNorm_tmul hw]
        rfl
  rw [hX]
  refine hI.image _ (continuousOn_pi.2 fun t => ?_)
  exact ENNReal.continuousOn_toReal.comp (continuous_apply t).continuousOn
    (fun z hz => hfin z hz t)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
