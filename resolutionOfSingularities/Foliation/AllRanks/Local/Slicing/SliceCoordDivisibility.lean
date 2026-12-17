import Foliation.AllRanks.Local.Slicing.DerivationRestrictSlice
import Foliation.AllRanks.Local.Slicing.IndependenceOverFieldExtension
import Foliation.AllRanks.Local.Slicing.SliceSaturation

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
variable {n ρ : ℕ}

def DvdSliceCoordPow (N : ℕ) (x : E) : Prop := ∃ y ∈ scaledBoundaryNormalization P.chart P.boundaryScale, x = P.sliceElement ^ N * y

omit [CharZero k] in
theorem dvdSliceCoordPow_zero {x : E} (hx : x ∈ scaledBoundaryNormalization P.chart P.boundaryScale) : DvdSliceCoordPow P 0 x := ⟨x, hx, by simp⟩

theorem dvdSliceCoordPow_one_iff (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {x : E} (hx : x ∈ scaledBoundaryNormalization P.chart P.boundaryScale) :
    DvdSliceCoordPow P 1 x ↔ P.sliceMapExtendByZero jH x = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [pow_one, sliceMapExtendByZero_mul P jH (ut_mem_R P hP) (scaledBoundaryNormalization_le_R P hP hy), sliceMapExtendByZero_ut_eq_zero P jH hj hP, zero_mul]
  · intro h
    obtain ⟨w, hw, e⟩ := exists_eq_ut_mul_of_sliceMapExtendByZero_eq_zero P jH hP hj hx h
    exact ⟨w, hw, by rw [pow_one]; exact e⟩

theorem dvdSliceCoordPow_one_or_of_mul (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {a b : E} (ha : a ∈ scaledBoundaryNormalization P.chart P.boundaryScale)
    (hb : b ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (h : DvdSliceCoordPow P 1 (a * b)) : DvdSliceCoordPow P 1 a ∨ DvdSliceCoordPow P 1 b := by
  rw [dvdSliceCoordPow_one_iff P jH hP hj (mul_mem ha hb), sliceMapExtendByZero_mul P jH (scaledBoundaryNormalization_le_R P hP ha) (scaledBoundaryNormalization_le_R P hP hb)] at h
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl ((dvdSliceCoordPow_one_iff P jH hP hj ha).2 h)
  · exact Or.inr ((dvdSliceCoordPow_one_iff P jH hP hj hb).2 h)

theorem dvdSliceCoordPow_of_mul_of_not_dvd (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {a : E} (ha : a ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (hna : ¬ DvdSliceCoordPow P 1 a) :
    ∀ (N : ℕ) {x : E}, x ∈ scaledBoundaryNormalization P.chart P.boundaryScale → DvdSliceCoordPow P N (a * x) → DvdSliceCoordPow P N x
  | 0, _, hx, _ => dvdSliceCoordPow_zero P hx
  | N + 1, x, hx, ⟨y, hy, e⟩ => by
    have hu0 : P.sliceElement ≠ 0 := ut_ne_zero P hP
    have h1 : DvdSliceCoordPow P 1 (a * x) := ⟨P.sliceElement ^ N * y, mul_mem (pow_mem (ut_mem_scaledBoundaryNormalization P hP) N) hy, by rw [e]; ring⟩
    rcases dvdSliceCoordPow_one_or_of_mul P jH hP hj ha hx h1 with h | ⟨x', hx', rfl⟩
    · exact absurd h hna
    · have e2 : a * x' = P.sliceElement ^ N * y := by
        apply mul_left_cancel₀ hu0
        calc P.sliceElement * (a * x') = a * (P.sliceElement ^ 1 * x') := by ring
          _ = P.sliceElement ^ (N + 1) * y := e
          _ = P.sliceElement * (P.sliceElement ^ N * y) := by ring
      obtain ⟨y', hy', e3⟩ := dvdSliceCoordPow_of_mul_of_not_dvd hP hj ha hna N hx' ⟨y, hy, e2⟩
      exact ⟨y', hy', by rw [e3]; ring⟩

theorem eq_zero_of_forall_dvdSliceCoordPow (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {x : E} (hx : x ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (h : ∀ N, DvdSliceCoordPow P N x) :
    x = 0 := by
  obtain ⟨hreg, -⟩ := hP.2.2.1.2.2.2.2.2.2.2.1
  haveI := hreg
  let O := scaledBoundaryNormalization P.chart P.boundaryScale
  let uO : O := ⟨P.sliceElement, ut_mem_scaledBoundaryNormalization P hP⟩
  let I : Ideal O := Ideal.span {uO}
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : O) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h1
    have hd : DvdSliceCoordPow P 1 (1 : E) := ⟨w, w.2, by
      have := congrArg Subtype.val hw; simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at this
      rw [pow_one, ← this]; ring⟩
    rw [dvdSliceCoordPow_one_iff P jH hP hj O.one_mem] at hd
    rw [show P.sliceMapExtendByZero jH (1 : E) = 1 from by rw [sliceMapExtendByZero_apply_of_mem_R P jH P.chart.R.one_mem]; exact map_one jH] at hd
    exact one_ne_zero hd
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing I hI
  have hmem : (⟨x, hx⟩ : O) ∈ ⨅ i, I ^ i := by
    refine Submodule.mem_iInf _ |>.2 fun N => ?_
    obtain ⟨y, hy, e⟩ := h N
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    exact ⟨⟨y, hy⟩, Subtype.ext (by simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]; rw [e]; ring)⟩
  rw [hK, Ideal.mem_bot] at hmem
  exact congrArg Subtype.val hmem

theorem exists_not_dvdSliceCoordPow_succ (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {x : E} (hx : x ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (hx0 : x ≠ 0) :
    ∃ N, ¬ DvdSliceCoordPow P (N + 1) x := by
  by_contra h
  push Not at h
  exact hx0 (eq_zero_of_forall_dvdSliceCoordPow P jH hP hj hx fun N => match N with
    | 0 => dvdSliceCoordPow_zero P hx
    | N + 1 => h N)

theorem exists_sliceCoordPow_mul_primitive (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {ι : Type*} (b0 : ι → E)
    (hb0 : ∀ i, b0 i ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (hne : ∃ i, b0 i ≠ 0) :
    ∃ (N : ℕ) (b : ι → E), (∀ i, b i ∈ scaledBoundaryNormalization P.chart P.boundaryScale) ∧ (∃ i, P.sliceMapExtendByZero jH (b i) ≠ 0) ∧ ∀ i, b0 i = P.sliceElement ^ N * b i := by
  classical
  obtain ⟨i0, hi0⟩ := hne
  have hex : ∃ N, ∃ i, ¬ DvdSliceCoordPow P (N + 1) (b0 i) := by
    obtain ⟨N, hN⟩ := exists_not_dvdSliceCoordPow_succ P jH hP hj (hb0 i0) hi0
    exact ⟨N, i0, hN⟩
  set N := Nat.find hex with hNdef
  obtain ⟨i1, hi1⟩ := Nat.find_spec hex
  have hall : ∀ i, DvdSliceCoordPow P N (b0 i) := by
    intro i
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; exact dvdSliceCoordPow_zero P (hb0 i)
    · by_contra h
      have := Nat.find_min hex (show N - 1 < N by omega)
      exact this ⟨i, by rwa [show N - 1 + 1 = N by omega]⟩
  choose b hb hbe using hall
  refine ⟨N, b, hb, ⟨i1, fun h0 => ?_⟩, hbe⟩
  obtain ⟨y, hy, hye⟩ := (dvdSliceCoordPow_one_iff P jH hP hj (hb i1)).2 h0
  exact hi1 ⟨y, hy, by rw [hbe i1, hye]; ring⟩

theorem exists_primitive_relation_sliceTangentDerivations (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) (t : Fin ρ → Derivation k E E) (ht : ∀ i, t i ∈ P.sliceTangentDerivations) :
    ∃ b : Fin ρ → E, (∀ i, b i ∈ scaledBoundaryNormalization P.chart P.boundaryScale) ∧ (∃ i, P.sliceMapExtendByZero jH (b i) ≠ 0) ∧ ∑ i, b i • t i = 0 := by
  classical
  obtain ⟨f, hfA, hinj⟩ := exists_frame_eval_injective_extendedFoliation P hP
  have hfO : ∀ j, f j ∈ scaledBoundaryNormalization P.chart P.boundaryScale := fun j => mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P (mem_chartIntersectBase_of_mem_A P hP (hfA j))
  have htO : ∀ i j, t i (f j) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := fun i j => (ht i).1.2.1 _ (hfO j)
  let O := scaledBoundaryNormalization P.chart P.boundaryScale
  let M : Matrix (Fin ρ) (Fin ρ) O := Matrix.of fun i j => ⟨t i (f j), htO i j⟩
  have hFE : ∀ c : Fin ρ → E, ∑ i, c i • t i ∈ extendedFoliation D.K D.F := fun c =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ht i).1.1
  have hVFE : P.normalizedDerivation ∈ extendedFoliation D.K D.F := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).1
  have hVu : P.normalizedDerivation P.sliceElement = 1 := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.2.1
  have hdet : M.det = 0 := by
    by_contra hne
    let ME : Matrix (Fin ρ) (Fin ρ) E := O.val.toRingHom.mapMatrix M
    have hdetE : ME.det ≠ 0 := by
      rw [← RingHom.map_det]
      intro h0; exact hne (Subtype.ext h0)
    have hdu : IsUnit ME.det := isUnit_iff_ne_zero.mpr hdetE
    let w : Fin ρ → E := fun j => P.normalizedDerivation (f j)
    let c : Fin ρ → E := Matrix.vecMul w ME⁻¹
    have hc : Matrix.vecMul c ME = w := by
      simp only [c, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdu, Matrix.vecMul_one]
    have hΔ : P.normalizedDerivation - ∑ i, c i • t i = 0 := by
      apply hinj _ (Submodule.sub_mem _ hVFE (hFE c))
      intro j
      have hj' := congrFun hc j
      simp only [Matrix.vecMul, dotProduct, ME, RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply,
        w] at hj'
      rw [Derivation.sub_apply, derivation_finset_sum_apply]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [sub_eq_zero, ← hj']
      rfl
    have h1 := congrArg (fun θ : Derivation k E E => θ P.sliceElement) hΔ
    simp only [Derivation.sub_apply, derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, (ht _).2, mul_zero,
      Finset.sum_const_zero, sub_zero, hVu, Derivation.zero_apply] at h1
    exact one_ne_zero h1
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let b0 : Fin ρ → E := fun i => (v i : E)
  have hrel0 : ∑ i, b0 i • t i = 0 := by
    apply hinj _ (hFE b0)
    intro j
    have hj' := congrArg Subtype.val (congrFun hv j)
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply, ZeroMemClass.coe_zero] at hj'
    rw [derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    rw [← hj']
    push_cast
    rfl
  have hne : ∃ i, b0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext fun i => Subtype.ext (h i))
  obtain ⟨N, b, hb, hbn, hbe⟩ := exists_sliceCoordPow_mul_primitive P jH hP hj b0 (fun i => (v i).2) hne
  refine ⟨b, hb, hbn, ?_⟩
  have h2 : P.sliceElement ^ N • ∑ i, b i • t i = 0 := by
    rw [Finset.smul_sum]
    simp only [smul_smul]
    rw [← hrel0]
    exact Finset.sum_congr rfl fun i _ => by rw [hbe i]
  exact (smul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (ut_ne_zero P hP))

end

end Foliation.AllRanks.Local.Slicing
