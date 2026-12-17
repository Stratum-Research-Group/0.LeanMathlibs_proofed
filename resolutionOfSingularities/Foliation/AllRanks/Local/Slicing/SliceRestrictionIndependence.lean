import Foliation.AllRanks.Local.Slicing.GenericSaturation

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
variable {n m : ℕ}

noncomputable def frameDeterminant (f : Fin (m + 1) → E) (t : Fin m → Derivation k E E) : E :=
  (Matrix.of fun i j : Fin (m + 1) => (Fin.snoc (α := fun _ => Derivation k E E) t P.normalizedDerivation i) (f j)).det

omit [CharZero k] in
theorem sum_smul_mem_sliceTangentDerivations {ι : Type*} (s : Finset ι) (b : ι → E) (hb : ∀ i ∈ s, b i ∈ scaledBoundaryNormalization P.chart P.boundaryScale)
    (t : ι → Derivation k E E) (ht : ∀ i ∈ s, t i ∈ P.sliceTangentDerivations) : ∑ i ∈ s, b i • t i ∈ P.sliceTangentDerivations := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨Submodule.zero_mem _, fun s _ => by simpa using (scaledBoundaryNormalization P.chart P.boundaryScale).zero_mem,
      fun i => ⟨0, (scaledBoundaryNormalization P.chart P.boundaryScale).zero_mem, by simp⟩⟩, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := ht a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi)) (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    have hba := hb a (Finset.mem_insert_self a s)
    refine ⟨⟨Submodule.add_mem _ (Submodule.smul_mem _ _ h1.1.1) h2.1.1, ?_⟩, ?_⟩
    · have hl1 := isLogDerivation_smul hba h1.1.2
      refine ⟨fun s hs => ?_, fun i => ?_⟩
      · rw [Derivation.add_apply]; exact add_mem (hl1.1 s hs) (h2.1.2.1 s hs)
      · obtain ⟨w, hw, e⟩ := hl1.2 i
        obtain ⟨w', hw', e'⟩ := h2.1.2.2 i
        exact ⟨w + w', add_mem hw hw', by rw [Derivation.add_apply, e, e', mul_add]⟩
    · rw [Derivation.add_apply, Derivation.smul_apply, h1.2, h2.2, smul_zero, add_zero]

theorem inv_isSliceCoordinate_smul_mem_sliceTangentDerivations (hP : P.IsAdmissible n (m + 1)) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations)
    (h0 : ∀ o ∈ scaledBoundaryNormalization P.chart P.boundaryScale, P.sliceMapExtendByZero jH (θ o) = 0) : P.sliceElement⁻¹ • θ ∈ P.sliceTangentDerivations := by
  have hu0 : P.sliceElement ≠ 0 := ut_ne_zero P hP
  refine ⟨⟨Submodule.smul_mem _ _ hθ.1.1, fun s hs => ?_, fun b => ?_⟩, ?_⟩
  · obtain ⟨y, hy, e⟩ := (dvdSliceCoordPow_one_iff P jH hP hj (hθ.1.2.1 s hs)).2 (h0 s hs)
    rw [Derivation.smul_apply, smul_eq_mul, e, pow_one, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    exact hy
  · obtain ⟨w, hw, e⟩ := hθ.1.2.2 b
    have hzR := zs_mem_R P hP b
    have hwR := scaledBoundaryNormalization_le_R P hP hw
    have hjw : P.sliceMapExtendByZero jH w = 0 := by
      have := h0 _ (zs_mem_scaledBoundaryNormalization P hP b)
      rw [e, sliceMapExtendByZero_mul P jH hzR hwR] at this
      exact (mul_eq_zero.1 this).resolve_left (zb_ne_zero P jH hP hj b)
    obtain ⟨y, hy, ey⟩ := (dvdSliceCoordPow_one_iff P jH hP hj hw).2 hjw
    refine ⟨y, hy, ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul, e, ey, pow_one]
    field_simp
  · rw [Derivation.smul_apply, hθ.2, smul_zero]

theorem frameDeterminant_mem_scaledBoundaryNormalization (hP : P.IsAdmissible n (m + 1)) {f : Fin (m + 1) → E} (hfO : ∀ j, f j ∈ scaledBoundaryNormalization P.chart P.boundaryScale)
    {t : Fin m → Derivation k E E} (ht : ∀ i, t i ∈ P.sliceTangentDerivations) : frameDeterminant P f t ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
  have hg : ∀ i j, (Fin.snoc (α := fun _ => Derivation k E E) t P.normalizedDerivation i) (f j) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.2.2.2 _ (hfO j)
    · rw [Fin.snoc_castSucc]; exact (ht i).1.2.1 _ (hfO j)
  let O := scaledBoundaryNormalization P.chart P.boundaryScale
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) O := Matrix.of fun i j => ⟨_, hg i j⟩
  have : frameDeterminant P f t = O.val.toRingHom M.det := by
    rw [RingHom.map_det]; rfl
  rw [this]; exact (M.det).2

omit [CharZero k] in

theorem frameDeterminant_update_mul_isSliceCoordinate (f : Fin (m + 1) → E) (t : Fin m → Derivation k E E) (i0 : Fin m) (b : Fin m → E)
    (θ' : Derivation k E E) (hθ' : P.sliceElement • θ' = ∑ i, b i • t i) :
    frameDeterminant P f (Function.update t i0 θ') * P.sliceElement = b i0 * frameDeterminant P f t := by
  classical
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
    Matrix.of fun i j => (Fin.snoc (α := fun _ => Derivation k E E) t P.normalizedDerivation i) (f j) with hM
  have hrow : (Matrix.of fun i j : Fin (m + 1) =>
      (Fin.snoc (α := fun _ => Derivation k E E) (Function.update t i0 θ') P.normalizedDerivation i) (f j)) =
      M.updateRow (Fin.castSucc i0) (fun j => θ' (f j)) := by
    rw [Fin.snoc_update]
    ext i j
    rw [Matrix.updateRow_apply, Matrix.of_apply]
    by_cases h : i = Fin.castSucc i0
    · rw [if_pos h, h, Function.update_self]
    · rw [if_neg h, Function.update_of_ne h]; rfl
  let c : Fin (m + 1) → E := Fin.snoc (α := fun _ => E) b 0
  have hsum : P.sliceElement • (fun j => θ' (f j)) = ∑ k, c k • M k := by
    funext j
    have := congrArg (fun θ : Derivation k E E => θ (f j)) hθ'
    simp only [Derivation.smul_apply, smul_eq_mul, derivation_finset_sum_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, this]
    rw [Fin.sum_univ_castSucc]
    simp [c, hM]
  unfold frameDeterminant
  rw [hrow, mul_comm, ← Matrix.det_updateRow_smul, hsum, Matrix.det_updateRow_sum]
  simp [c, hM]

theorem exists_sliceTangentDerivations_family_frameDeterminant_ne_zero (hP : P.IsAdmissible n (m + 1)) (f : Fin (m + 1) → E)
    (hinj : ∀ Δ' ∈ extendedFoliation D.K D.F, (∀ j, Δ' (f j) = 0) → Δ' = 0) :
    ∃ t : Fin m → Derivation k E E, (∀ i, t i ∈ P.sliceTangentDerivations) ∧ frameDeterminant P f t ≠ 0 := by
  classical
  obtain ⟨θs, hθsFE, hθsK, hspan, f', -, Mi, -, hrec⟩ := exists_degreeZero_frame_extendedFoliation P hP
  have hθind : LinearIndependent E θs := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    rw [← hrec a i]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := congrArg (fun θ : Derivation k E E => θ (f' j)) ha
    simp only [derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply] at h
    rw [h, zero_mul]
  have hVFE : P.normalizedDerivation ∈ extendedFoliation D.K D.F := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).1
  have hVu : P.normalizedDerivation P.sliceElement = 1 := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.2.1
  obtain ⟨γ, hγ⟩ := hspan P.normalizedDerivation hVFE
  obtain ⟨l0, hl0⟩ : ∃ l, γ l ≠ 0 := by
    by_contra h
    push Not at h
    have : P.normalizedDerivation = 0 := by rw [hγ]; simp [h]
    rw [this, Derivation.zero_apply] at hVu
    exact zero_ne_one hVu
  have hex : ∀ i : Fin m, ∃ d ∈ scaledBoundaryNormalization P.chart P.boundaryScale, d ≠ 0 ∧
      d • θs (l0.succAbove i) - (d • θs (l0.succAbove i)) P.sliceElement • P.normalizedDerivation ∈ P.sliceTangentDerivations := fun i =>
    exists_smul_sub_smul_mem_sliceTangentDerivations P hP _ (hθsFE _) (hθsK _)
  choose d hd hd0 ht using hex
  set t : Fin m → Derivation k E E := fun i => d i • θs (l0.succAbove i) - (d i • θs (l0.succAbove i)) P.sliceElement • P.normalizedDerivation
    with htdef
  set g : Fin (m + 1) → Derivation k E E := Fin.snoc (α := fun _ => Derivation k E E) t P.normalizedDerivation with hgdef
  have hVspan : P.normalizedDerivation ∈ Submodule.span E (Set.range θs) := by
    rw [hγ]; exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hgV : P.normalizedDerivation ∈ Submodule.span E (Set.range g) :=
    Submodule.subset_span ⟨Fin.last m, by simp [hgdef]⟩
  have hgt : ∀ i, t i ∈ Submodule.span E (Set.range g) := fun i =>
    Submodule.subset_span ⟨Fin.castSucc i, by simp [hgdef]⟩
  have hθe : ∀ i, θs (l0.succAbove i) ∈ Submodule.span E (Set.range g) := by
    intro i
    have e : θs (l0.succAbove i) = (d i)⁻¹ • (t i + (d i • θs (l0.succAbove i)) P.sliceElement • P.normalizedDerivation) := by
      simp only [htdef, sub_add_cancel, smul_smul, inv_mul_cancel₀ (hd0 i), one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hgt i) (Submodule.smul_mem _ _ hgV))
  have hspan_eq : Submodule.span E (Set.range g) = Submodule.span E (Set.range θs) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k', rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) k'
      · simp only [hgdef, Fin.snoc_last]; exact hVspan
      · simp only [hgdef, Fin.snoc_castSucc, htdef]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
          (Submodule.smul_mem _ _ hVspan)
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      refine Fin.succAboveCases l0 ?_ (fun i => hθe i) l
      have hsum : P.normalizedDerivation = γ l0 • θs l0 + ∑ i, γ (l0.succAbove i) • θs (l0.succAbove i) := by
        rw [hγ, Fin.sum_univ_succAbove _ l0]
      have e : θs l0 = (γ l0)⁻¹ • (P.normalizedDerivation - ∑ i, γ (l0.succAbove i) • θs (l0.succAbove i)) := by
        rw [hsum, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hl0, one_smul]
      show θs l0 ∈ _
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hgV
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hθe i)))
  have hgind : LinearIndependent E g := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    show _ = Module.finrank E (Submodule.span E (Set.range g))
    rw [hspan_eq, finrank_span_eq_card hθind]
  refine ⟨t, ht, fun h0 => ?_⟩
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hgFE : ∀ k', g k' ∈ extendedFoliation D.K D.F := by
    intro k'
    refine Fin.lastCases ?_ (fun i => ?_) k'
    · simp only [hgdef, Fin.snoc_last]; exact hVFE
    · simp only [hgdef, Fin.snoc_castSucc]; exact (ht i).1.1
  have hz : ∑ k', w k' • g k' = 0 := by
    apply hinj _ (Submodule.sum_mem _ fun k' _ => Submodule.smul_mem _ _ (hgFE k'))
    intro j
    have := congrFun hw j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [derivation_finset_sum_apply]
    simpa only [Derivation.smul_apply, smul_eq_mul, hgdef] using this
  exact hw0 (funext fun k' => (Fintype.linearIndependent_iff.mp hgind) w hz k')

theorem exists_sliceTangentDerivations_family_independent_mod_isSliceCoordinate (hP : P.IsAdmissible n (m + 1)) (hj : P.IsSliceMap jH) :
    ∃ t : Fin m → Derivation k E E, (∀ i, t i ∈ P.sliceTangentDerivations) ∧
      ∀ b : Fin m → E, (∀ i, b i ∈ scaledBoundaryNormalization P.chart P.boundaryScale) →
        (∀ o ∈ scaledBoundaryNormalization P.chart P.boundaryScale, P.sliceMapExtendByZero jH ((∑ i, b i • t i) o) = 0) → ∀ i, P.sliceMapExtendByZero jH (b i) = 0 := by
  classical
  obtain ⟨f, hfA, hinj⟩ := exists_frame_eval_injective_extendedFoliation P hP
  have hfO : ∀ j, f j ∈ scaledBoundaryNormalization P.chart P.boundaryScale := fun j => mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P (mem_chartIntersectBase_of_mem_A P hP (hfA j))
  have hex : ∃ N, ∃ t : Fin m → Derivation k E E, (∀ i, t i ∈ P.sliceTangentDerivations) ∧ frameDeterminant P f t ≠ 0 ∧ ¬ DvdSliceCoordPow P (N + 1) (frameDeterminant P f t) := by
    obtain ⟨t, ht, hΔ⟩ := exists_sliceTangentDerivations_family_frameDeterminant_ne_zero P hP f hinj
    obtain ⟨N, hN⟩ := exists_not_dvdSliceCoordPow_succ P jH hP hj (frameDeterminant_mem_scaledBoundaryNormalization P hP hfO ht) hΔ
    exact ⟨N, t, ht, hΔ, hN⟩
  obtain ⟨t0, ht0, hΔ0, hnd⟩ := Nat.find_spec hex
  refine ⟨t0, ht0, fun b hb hrel => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  have hθs : ∑ i, b i • t0 i ∈ P.sliceTangentDerivations := sum_smul_mem_sliceTangentDerivations P Finset.univ b (fun i _ => hb i) t0 (fun i _ => ht0 i)
  have hθ' : P.sliceElement⁻¹ • ∑ i, b i • t0 i ∈ P.sliceTangentDerivations := inv_isSliceCoordinate_smul_mem_sliceTangentDerivations P jH hP hj hθs hrel
  set t' := Function.update t0 i0 (P.sliceElement⁻¹ • ∑ i, b i • t0 i) with ht'def
  have ht' : ∀ i, t' i ∈ P.sliceTangentDerivations := by
    intro i
    by_cases h : i = i0
    · rw [h, ht'def, Function.update_self]; exact hθ'
    · rw [ht'def, Function.update_of_ne h]; exact ht0 i
  have hu0 : P.sliceElement ≠ 0 := ut_ne_zero P hP
  have hΔ' : frameDeterminant P f t' * P.sliceElement = b i0 * frameDeterminant P f t0 := frameDeterminant_update_mul_isSliceCoordinate P f t0 i0 b _
    (by rw [smul_smul, mul_inv_cancel₀ hu0, one_smul])
  have hb0 : b i0 ≠ 0 := fun h => hi0 (by rw [h, sliceMapExtendByZero_apply_of_mem_R P jH P.chart.R.zero_mem]; exact map_zero jH)
  have hΔ'0 : frameDeterminant P f t' ≠ 0 := fun h => by
    rw [h, zero_mul] at hΔ'
    exact mul_ne_zero hb0 hΔ0 hΔ'.symm
  have hnb : ¬ DvdSliceCoordPow P 1 (b i0) := fun h => hi0 ((dvdSliceCoordPow_one_iff P jH hP hj (hb i0)).1 h)
  set N0 := Nat.find hex with hN0
  have key : ¬ DvdSliceCoordPow P N0 (frameDeterminant P f t') := by
    rintro ⟨y, hy, e⟩
    have : DvdSliceCoordPow P (N0 + 1) (b i0 * frameDeterminant P f t0) := ⟨y, hy, by rw [← hΔ', e]; ring⟩
    exact hnd (dvdSliceCoordPow_of_mul_of_not_dvd P jH hP hj (hb i0) hnb (N0 + 1) (frameDeterminant_mem_scaledBoundaryNormalization P hP hfO ht0) this)
  rcases Nat.eq_zero_or_pos N0 with h0 | hpos
  · rw [h0] at key; exact key (dvdSliceCoordPow_zero P (frameDeterminant_mem_scaledBoundaryNormalization P hP hfO ht'))
  · exact Nat.find_min hex (show N0 - 1 < N0 by omega)
      ⟨t', ht', hΔ'0, by rwa [show N0 - 1 + 1 = N0 by omega]⟩

theorem exists_linearIndependent_restrictions_sliceTangentDerivations (hP : P.IsAdmissible n (m + 1)) (hj : P.IsSliceMap jH) :
    ∃ δ : Fin m → Derivation k EH EH, (∀ i, ∃ θ ∈ P.sliceTangentDerivations, P.RestrictsToSlice jH θ (δ i)) ∧ LinearIndependent EH δ := by
  classical
  obtain ⟨t, ht, hgood⟩ := exists_sliceTangentDerivations_family_independent_mod_isSliceCoordinate P jH hP hj
  have hexδ : ∀ i, ∃ δ : Derivation k EH EH, P.RestrictsToSlice jH (t i) δ := fun i => exists_restrictsToSlice_of_mem_sliceTangentDerivations P jH hP hj (ht i)
  choose δ hδ using hexδ
  refine ⟨δ, fun i => ⟨t i, ht i, hδ i⟩, ?_⟩
  let Lf := fractionIntermediateField (P.sliceScaledNormalization jH)
  have hOL : ∀ w ∈ P.sliceScaledNormalization jH, w ∈ Lf := fun w hw => ⟨w, hw, 1, (P.sliceScaledNormalization jH).one_mem, one_ne_zero, by simp⟩
  have hval : ∀ i (o : P.chart.R), (o : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale → δ i (jH o) = P.sliceMapExtendByZero jH (t i o) := by
    intro i o ho
    rw [← sliceMapExtendByZero_coe]
    exact hδ i _ ho o.2 (scaledBoundaryNormalization_le_R P hP ((ht i).1.2.1 _ ho))
  have hδO : ∀ i (x : P.sliceScaledNormalization jH), δ i (x : EH) ∈ P.sliceScaledNormalization jH := by
    intro i x
    obtain ⟨o, ho, hox⟩ := (mem_sliceScaledNormalization_iff P jH).1 x.2
    rw [← hox, hval i o ho]
    exact sliceMapExtendByZero_mem_sliceScaledNormalization_of_mem_scaledBoundaryNormalization P jH hP ((ht i).1.2.1 _ ho)
  let fL : Fin m → P.sliceScaledNormalization jH → Lf := fun i x => ⟨δ i x, hOL _ (hδO i x)⟩
  have hind : ∀ e : Fin m → Lf, (∀ x, ∑ j, e j * fL j x = 0) → e = 0 := by
    intro e he
    obtain ⟨s, hs, hs0, hse⟩ := exists_common_den (P.sliceScaledNormalization jH) (fun j => ((e j : Lf) : EH)) (fun j => (e j).2)
    have hlift : ∀ j, ∃ a : P.chart.R, (a : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale ∧ jH a = s * (e j : EH) :=
      fun j => (mem_sliceScaledNormalization_iff P jH).1 (hse j)
    choose a ha hae using hlift
    have hrel : ∀ o ∈ scaledBoundaryNormalization P.chart P.boundaryScale, P.sliceMapExtendByZero jH ((∑ j, (a j : E) • t j) o) = 0 := by
      intro o ho
      have hoR := scaledBoundaryNormalization_le_R P hP ho
      have htR : ∀ j, t j o ∈ P.chart.R := fun j => scaledBoundaryNormalization_le_R P hP ((ht j).1.2.1 _ ho)
      rw [derivation_finset_sum_apply]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [sliceMapExtendByZero_sum P jH Finset.univ _ (fun j _ => P.chart.R.mul_mem (a j).2 (htR j))]
      have hx := he ⟨jH ⟨o, hoR⟩, (mem_sliceScaledNormalization_iff P jH).2 ⟨⟨o, hoR⟩, ho, rfl⟩⟩
      have hx' := congrArg (fun z : Lf => (z : EH)) hx
      simp only [fL, IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at hx'
      have e2 : ∀ j, P.sliceMapExtendByZero jH ((a j : E) * t j o) = s * ((e j : EH) * δ j (jH ⟨o, hoR⟩)) := by
        intro j
        rw [sliceMapExtendByZero_mul P jH (a j).2 (htR j), sliceMapExtendByZero_coe, hae j, hval j ⟨o, hoR⟩ ho]; ring
      simp only [e2, ← Finset.mul_sum, hx', mul_zero]
    have h0 := hgood (fun j => (a j : E)) ha hrel
    funext j
    have h1 : s * (e j : EH) = 0 := by rw [← hae j, ← sliceMapExtendByZero_coe]; exact h0 j
    exact Subtype.ext ((mul_eq_zero.1 h1).resolve_left hs0)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have := eq_zero_of_sum_mul_algebraMap_eq_zero fL hind g (fun x => by
    have h := congrArg (fun θ : Derivation k EH EH => θ (x : EH)) hg
    simp only [derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply] at h
    exact h)
  exact fun i => congrFun this i

end

end Foliation.AllRanks.Local.Slicing
