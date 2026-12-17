import Foliation.AllRanks.Local.Slicing.SliceExtensionFreeAtCompletion
import Foliation.AllRanks.Local.Slicing.MeromorphicContinuousFields
import Foliation.AllRanks.Local.Slicing.DerivationExtensionToPowerSeries

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P) {n ρ : ℕ}

omit [CharZero k] in
theorem finset_sum_derivation_apply {R M : Type*} [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] {m : ℕ}
    (f : Fin m → Derivation k R M) (x : R) : (∑ j, f j) x = ∑ j, f j x := by
  classical
  suffices h : ∀ t : Finset (Fin m), (∑ j ∈ t, f j) x = ∑ j ∈ t, f j x from h _
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem span_insert_sub_smul_eq {L M : Type*} [Field L] [AddCommGroup M] [Module L M] {m : ℕ} (u : M) (thu t : Fin m → M) (c : Fin m → L)
    (G : Set M) (ht : ∀ j, t j ∈ G) (h : ∀ j, thu j = t j + (-c j) • u) (hG : ∀ g ∈ G, ∃ a : Fin m → L, g = ∑ j, a j • t j) :
    Submodule.span L (insert u (Set.range thu)) = Submodule.span L (insert u G) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ (rfl | ⟨j, rfl⟩)
    · exact Submodule.subset_span (Or.inl rfl)
    · rw [h]
      exact add_mem (Submodule.subset_span (Or.inr (ht j))) (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
  · rintro g (rfl | hg)
    · exact Submodule.subset_span (Or.inl rfl)
    obtain ⟨a, rfl⟩ := hG g hg
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [show t j = thu j + c j • u by rw [h, neg_smul, neg_add_cancel_right]]
    exact add_mem (Submodule.subset_span (Or.inr ⟨j, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem span_newChartExtensions_eq_adjoinedVar_sup_sliceExtensions (hQ : Q.IsAdmissible n ρ) {A : Subalgebra k E} {ι : A →ₐ[k] SliceCompletionWithVariable Q.sliceChart}
    (dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)) (hdU : Q.IsSliceVariableDerivative dU)
    (hC : ∀ (m : ℕ) (th : Fin m → Derivation k Q.sliceChart.R Q.sliceChart.R),
      (∀ j, th j ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary) →
      (∀ δ ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, ∃ c : Fin m → Q.sliceChart.R, δ = ∑ j, c j • th j) →
      ∀ thu : Fin m → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, (∀ j, Q.IsMeromorphicContinuous (thu j) ∧ thu j (Q.βb Q.completedSliceElement) = 0 ∧
        ∀ z : Q.sliceChart.R, thu j (Q.completionInclusion (Q.sliceCompletionMap z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (th j z)))) →
      Submodule.span Q.ExtendedFractionField {θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField | Q.IsMeromorphicContinuous θb ∧
          ∃ θ ∈ P.chartFoliationLogDerivations, ∀ z : A, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))} =
        Submodule.span Q.ExtendedFractionField (insert ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) (Set.range thu))) :
    Submodule.span Q.ExtendedFractionField {θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField | Q.IsMeromorphicContinuous θb ∧
        ∃ θ ∈ P.chartFoliationLogDerivations, ∀ z : A, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))} =
      Submodule.span Q.ExtendedFractionField (insert ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU)
        ((fun T => (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer T) '' {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) |
          ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary,
            (∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z)) ∧ T (X none) = 0})) := by
  classical
  have hRat : Q.sliceChart.IsOfRationalType := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, -, hfin, -⟩ : Q.sliceChart.IsFreeStronglyGood := hQ.2.2.2.2.2.2.2.2.2.2.2.2.1
  haveI : Module.Finite Q.sliceChart.R (logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary) := hfin
  have hH := hRat.1.isHenselizationAtOrigin
  have hk := hH.1
  obtain ⟨-, -, -, -, -, -, -, hc, hincl, -, -, hβ⟩ := postHolds_components Q hQ
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := Q.sliceChart.R) (M := logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary)
  let th : Fin m → Derivation k Q.sliceChart.R Q.sliceChart.R := fun j => g j
  have hgen : ∀ δ ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, ∃ c : Fin m → Q.sliceChart.R, δ = ∑ j, c j • th j := by
    intro δ hδ
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Q.sliceChart.R).1 (show (⟨δ, hδ⟩ : logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary) ∈ Submodule.span Q.sliceChart.R (Set.range g) from hg ▸ Submodule.mem_top)
    exact ⟨c, by simpa using (congrArg Subtype.val hc').symm⟩
  let j0 := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  let F : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField :=
    fun T => (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer T
  have hF : ∀ T x, F T x = j0 (T x) := fun _ _ => rfl
  let me := Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))
  have hβ' : Q.βb Q.completedSliceElement = me * X none := hβ
  have hm0 : j0 me ≠ 0 := fun h => incl_sliceScaleMonomial_ne_zero Q hc hincl (IsFractionRing.injective _ Q.ExtendedFractionField (h.trans (map_zero _).symm))
  obtain ⟨Tj, hT1, hT2⟩ : ∃ Tj : Fin m → Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart),
      (∀ j z, Tj j (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th j z)) ∧ ∀ j, Tj j (X none) = 0 :=
    ⟨fun j => sliceDerivationExtend hk hH hc (th j), fun j => sliceDerivationExtend_map hk hH hc hincl _, fun j => sliceDerivationExtend_adjoinedVar hk hH hc _⟩
  let cj : Fin m → Q.ExtendedFractionField := fun j => j0 (X none * Tj j me) * (j0 me)⁻¹
  let thu : Fin m → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField := fun j => F (Tj j) + (-cj j) • F dU
  have hdU0 : ∀ w, dU (Q.completionInclusion w) = 0 := adjoinedVarDerivation_map_completion_eq_zero hincl dU hdU
  refine (hC m th (fun j => (g j).2) hgen thu fun j => ⟨?gb, ?gc, fun z => ?gd⟩).trans ?ga
  rotate_right
  · refine span_insert_sub_smul_eq _ thu (fun j => F (Tj j)) cj _ (fun j => ⟨Tj j, ⟨th j, (g j).2, hT1 j,
      hT2 j⟩, rfl⟩) (fun _ => rfl) fun g' hg' => ?_
    · obtain ⟨T, hTS, hTg⟩ := hg'
      have hTS' : ∃ δ ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary,
          (∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (δ z)) ∧ T (X none) = 0 := hTS
      refine hTS'.elim fun δ hh => (hgen δ hh.1).elim fun c hcδ => ?_
      have h1 := hh.2.1
      have h2 := hh.2.2
      have hT : T = ∑ j, sliceToCompletionHom Q (c j) • Tj j := by
        refine derivation_ext_on_slice_and_adjoinedVar hk hc hincl _ _ (fun z => ?_) ?_
        · refine (h1 z).trans ((congrArg (fun d : Derivation k Q.sliceChart.R Q.sliceChart.R => sliceToCompletionHom Q (d z)) hcδ).trans ?_)
          beta_reduce
          rw [finset_sum_derivation_apply, finset_sum_derivation_apply, map_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Derivation.smul_apply, Derivation.smul_apply, hT1, smul_eq_mul, smul_eq_mul,
              map_mul]
        · refine h2.trans ?_
          rw [finset_sum_derivation_apply]
          exact (Finset.sum_eq_zero fun j _ => by rw [Derivation.smul_apply, hT2, smul_zero]).symm
      refine ⟨fun j => j0 (sliceToCompletionHom Q (c j)), hTg.symm.trans (Derivation.ext fun x => ?_)⟩
      show j0 (T x) = _
      rw [hT, finset_sum_derivation_apply, finset_sum_derivation_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hF]
  · exact isMeromorphicContinuous_add Q ⟨1, one_ne_zero, Tj j, fun x => by rw [map_one, _root_.one_mul]; rfl,
      fun N => ⟨N + 1, fun x hx => derivation_apply_mem_pow_of_mem_pow_succ _ _ N x hx⟩⟩ (isMeromorphicContinuous_smul Q _ (isMeromorphicContinuous_dU Q hdU))
  · have e1 : Tj j (me * X none) = X none * Tj j me := by
      rw [Derivation.leibniz, hT2, smul_zero, zero_add, smul_eq_mul]
    have e2 : dU (me * X none) = me := by
      rw [Derivation.leibniz, hdU.1, show dU me = 0 from hdU0 _, smul_zero, add_zero, smul_eq_mul, _root_.mul_one]
    rw [hβ']
    show j0 (Tj j (me * X none)) + (-cj j) * j0 (dU (me * X none)) = 0
    rw [e1, e2, neg_mul, _root_.mul_assoc, inv_mul_cancel₀ hm0, _root_.mul_one, add_neg_cancel]
  · simp only [thu, Derivation.add_apply, Derivation.smul_apply, hF, hdU0, map_zero, smul_zero, add_zero]
    exact congrArg j0 (hT1 j z)

end Foliation.AllRanks.Local.Slicing
