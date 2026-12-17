import Desingularization.CompleteValuedFields.AlgClosedClosure

open Polynomial
open scoped NNReal

universe u
namespace Desingularization.NonarchimedeanAnalysis.Amalgamation

theorem isUltrametricDist_completion (N : Type*) [NormedField N] [IsUltrametricDist N] :
    IsUltrametricDist (UniformSpace.Completion N) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b

@[reducible] noncomputable def nontriviallyNormedFieldOfNormNeOne (N : Type*) [NormedField N] (h : ∃ x : N, x ≠ 0 ∧ ‖x‖ ≠ 1) :
    NontriviallyNormedField N :=
  NontriviallyNormedField.ofNormNeOne h

theorem exists_isometric_algClosed_extension (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : ∃ (L : Type u) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L)
      (_ : IsAlgClosed L) (f : K →+* L), ∀ x, ‖f x‖ = ‖x‖ := by
  letI := spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)
  refine ⟨AlgebraicClosure K, inferInstance, ?_, inferInstance, algebraMap _ _,
    fun x => spectralNorm_extends x⟩
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    isNonarchimedean_spectralNorm x y

theorem isAlgClosed_completion (L : Type u) [NontriviallyNormedField L] [IsUltrametricDist L]
    [IsAlgClosed L] : IsAlgClosed (UniformSpace.Completion L) := by
  classical
  set S := UniformSpace.Completion L
  haveI : IsUltrametricDist S := isUltrametricDist_completion L
  obtain ⟨x₀, hx₀⟩ := NontriviallyNormedField.non_trivial (α := L)
  letI : NontriviallyNormedField S := nontriviallyNormedFieldOfNormNeOne S ⟨(x₀ : S), by
    intro h; rw [← UniformSpace.Completion.norm_coe, h, norm_zero] at hx₀; linarith, by
    rw [UniformSpace.Completion.norm_coe]; exact hx₀.ne'⟩
  letI : NormedField (AlgebraicClosure S) := spectralNorm.normedField S (AlgebraicClosure S)
  haveI : IsUltrametricDist (AlgebraicClosure S) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
      isNonarchimedean_spectralNorm x y
  set ι : S →+* AlgebraicClosure S := algebraMap _ _ with hι
  have hιn : ∀ s, ‖ι s‖ = ‖s‖ := fun s => spectralNorm_extends s
  have hιd : ∀ s t, dist (ι s) (ι t) = dist s t := fun s t => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hιn]
  have hiso : Isometry ι := Isometry.of_dist_eq hιd
  set j : L →+* AlgebraicClosure S := ι.comp UniformSpace.Completion.coeRingHom with hj
  set C : Subfield (AlgebraicClosure S) := j.fieldRange
  haveI : IsAlgClosed C := IsAlgClosed.of_ringEquiv L C j.rangeRestrictFieldEquiv
  have hdense : ∀ s : S, ι s ∈ closure (C : Set (AlgebraicClosure S)) := by
    intro s
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨l, hl⟩ := (UniformSpace.Completion.denseRange_coe (α := L)).exists_dist_lt s hε
    exact ⟨j l, ⟨l, rfl⟩, by rw [hj, RingHom.comp_apply, hιd]; exact hl⟩
  have hclosed : IsClosed (Set.range ι) := hiso.antilipschitz.isClosed_range hiso.uniformContinuous
  have hsub : closure (C : Set (AlgebraicClosure S)) ⊆ Set.range ι := by
    refine closure_minimal ?_ hclosed
    rintro _ ⟨l, rfl⟩
    exact ⟨(l : S), rfl⟩
  refine IsAlgClosed.of_exists_root S fun f hmon hirr => ?_
  set f' := f.map ι with hf'
  have hdeg : f'.degree ≠ 0 := by rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f' hdeg
  have ha' := root_mem_closure_of_monic C f' (hmon.map ι) (fun i => by rw [coeff_map]; exact hdense _) a ha
  obtain ⟨s, rfl⟩ := hsub ha'
  refine ⟨s, ι.injective ?_⟩
  have h0 := ha.eq_zero
  rw [hf', eval_map, eval₂_at_apply] at h0
  rw [h0, map_zero]

theorem exists_isometric_complete_algClosed_of_trivial_norm (N : Type u) [NormedField N] (htriv : ∀ x : N, x ≠ 0 → ‖x‖ = 1) :
    ∃ (S : Type u) (_ : NormedField S) (_ : IsUltrametricDist S) (_ : CompleteSpace S)
      (_ : IsAlgClosed S) (f : N →+* S), ∀ x, ‖f x‖ = ‖x‖ := by
  classical
  set K := AlgebraicClosure N
  set w : AbsoluteValue K ℝ := AbsoluteValue.trivial
  have hw : ∀ x : WithAbs w, ‖x‖ = if x = 0 then 0 else 1 := fun x => by
    rw [WithAbs.norm_eq_apply_ofAbs]
    by_cases hx : x = 0
    · simp [hx]
    · rw [if_neg hx, AbsoluteValue.trivial_apply]; simpa using hx
  have hult : IsUltrametricDist (WithAbs w) := by
    refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
    rw [hw, hw, hw]
    split_ifs <;> simp_all
  have hcomp : CompleteSpace (WithAbs w) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff'.1 hu (1 / 2) (by norm_num)
    refine ⟨u n₀, tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn => ?_⟩
    have h := hn₀ n hn
    rw [dist_eq_norm, hw] at h
    split_ifs at h with h'
    · exact sub_eq_zero.1 h'
    · norm_num at h
  refine ⟨WithAbs w, inferInstance, hult, hcomp,
    IsAlgClosed.of_ringEquiv K (WithAbs w) (WithAbs.equiv w).symm,
    (WithAbs.equiv w).symm.toRingHom.comp (algebraMap N K), fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · rw [htriv x hx, hw, if_neg]
    simpa using hx

theorem existsIsometricCompleteAlgClosed : ExistsIsometricCompleteAlgClosed.{u} := by
  intro N _ _
  by_cases h : ∃ x : N, x ≠ 0 ∧ ‖x‖ ≠ 1
  · set K := UniformSpace.Completion N
    haveI : IsUltrametricDist K := isUltrametricDist_completion N
    obtain ⟨x, hx0, hx1⟩ := h
    letI : NontriviallyNormedField K := nontriviallyNormedFieldOfNormNeOne K ⟨(x : K), by
      intro h; rw [← norm_eq_zero, UniformSpace.Completion.norm_coe, norm_eq_zero] at h; exact hx0 h,
      by rw [UniformSpace.Completion.norm_coe]; exact hx1⟩
    obtain ⟨L, _, _, _, f, hf⟩ := exists_isometric_algClosed_extension K
    haveI : IsUltrametricDist (UniformSpace.Completion L) := isUltrametricDist_completion L
    haveI := isAlgClosed_completion L
    refine ⟨UniformSpace.Completion L, inferInstance, inferInstance, inferInstance, inferInstance,
      (UniformSpace.Completion.coeRingHom.comp f).comp UniformSpace.Completion.coeRingHom,
      fun y => ?_⟩
    simp only [RingHom.comp_apply]
    erw [UniformSpace.Completion.norm_coe, hf, UniformSpace.Completion.norm_coe]
  · push Not at h
    exact exists_isometric_complete_algClosed_of_trivial_norm N h

end Desingularization.NonarchimedeanAnalysis.Amalgamation
