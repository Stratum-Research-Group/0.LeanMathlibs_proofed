import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GermGluingLevels
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealGluing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels Set
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  {F : EquivariantBoundaryVariety Λ K 0} (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (h : NormSphereGermAxioms F)

noncomputable local instance instTopologicalSpaceLogSpaceLocal : TopologicalSpace (NormSphere F) := NormSphere.topology F

theorem exists_scaled_int_gap_of_lt {x y : ℝ} (hxy : x < y) : ∃ (N U U' : ℕ) (k : ℤ), 0 < N ∧ 0 < U ∧ 0 < U' ∧ (U' : ℤ) = U + k ∧
    (N : ℝ) * x ≤ k - 1 ∧ (k : ℝ) + 1 < N * y := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / (y - x))
  have hyx : 0 < y - x := by linarith
  have h3 : 3 < (N : ℝ) * (y - x) := by rwa [div_lt_iff₀ hyx] at hN
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp at h3; linarith
    · exact h0
  set k : ℤ := ⌈(N : ℝ) * x⌉ + 1 with hk
  have hk0 : -(k.natAbs : ℤ) ≤ k := by rw [Int.natCast_natAbs]; exact neg_abs_le k
  refine ⟨N, k.natAbs + 1, ((k.natAbs + 1 : ℕ) + k).toNat, k, hN0, by omega, by omega,
    Int.toNat_of_nonneg (by omega), ?_, ?_⟩
  · have := Int.le_ceil ((N : ℝ) * x)
    rw [hk]; push_cast; linarith
  · have := Int.ceil_lt_add_one ((N : ℝ) * x)
    rw [hk]; push_cast; nlinarith

theorem mem_interior_setOf_of_isOpen {P : NormSphere F → Prop} {w₀ : NormSphere F} (U : Set (NormSphere F)) (hU : IsOpen U) (hw : w₀ ∈ U)
    (hP' : ∀ w ∈ U, P w) : w₀ ∈ interior {w | P w} :=
  mem_interior.2 ⟨U, hP', hU, hw⟩

include hP hM h in
theorem exists_stableModel_isMutuallyBoundedAt_of_lt (H1 : ExistsModelsWithCommonPrincipalCenter F) (H2 : GluedSumIdealAgreesWithModels F) (K0 : Set (NormSphere F)) (a b : RationalIdeal F) (x y : ℝ) (s t : StableModel F)
    (hxy : x < y)
    (hs : ∀ w ∈ K0, logNorm a w - logNorm b w ≤ y → w ∈ principalLocusLevelZero s a ∩ principalLocusLevelZero s b)
    (ht : ∀ w ∈ K0, x ≤ logNorm a w - logNorm b w → w ∈ principalLocusLevelZero t a ∩ principalLocusLevelZero t b)
    (hst : ∀ w ∈ K0, logNorm a w - logNorm b w ≤ y → x ≤ logNorm a w - logNorm b w →
      w ∈ interior {w | IsMonomiallyBoundedAt s t.1 w} ∩ interior {w | IsMonomiallyBoundedAt t s.1 w}) :
    ∃ r : StableModel F, (∀ w ∈ K0, logNorm a w - logNorm b w ≤ y → w ∈ interior {w | IsMutuallyBoundedAt r s w}) ∧
      (∀ w ∈ K0, x ≤ logNorm a w - logNorm b w → w ∈ interior {w | IsMutuallyBoundedAt r t w}) := by
  have hφ : Continuous fun w => logNorm a w - logNorm b w := (h.2.2.1 a).sub (h.2.2.1 b)
  obtain ⟨N, U, U', k, hN, hU, hU', hk, hx, hy⟩ := exists_scaled_int_gap_of_lt hxy
  have nA : 0 < N * b.D := Nat.mul_pos hN (by have := b.hD; omega)
  have nB : 0 < N * a.D := Nat.mul_pos hN (by have := a.hD; omega)
  have mD : 0 < a.D * b.D := Nat.mul_pos (by have := a.hD; omega) (by have := b.hD; omega)
  set α := levelIdeal F a.J (N * b.D) (U' * (a.D * b.D)) with hαd
  set β := levelIdeal F b.J (N * a.D) (U * (a.D * b.D)) with hβd
  have hα : F.IsAdmissibleIdeal F.X α := idealCondition_level hM a.hJ _ _
  have hβ : F.IsAdmissibleIdeal F.X β := idealCondition_level hM b.hJ _ _
  have hJ := idealCondition_glue hM hα hβ
  obtain ⟨B₁, B₂, c1, c2, c3⟩ := H1 s t (gluingIdeal F α β) hJ
  obtain ⟨M, hr, d1, d2, d3⟩ := H2 B₁ B₂ α β hα hβ
  have psJ : ∀ (u : StableModel F) w, IsMonomiallyBoundedAt u a.J w → IsMonomiallyBoundedAt u b.J w → IsMonomiallyBoundedAt u (gluingIdeal F α β) w := fun u w pa pb =>
    sectionCondition_glue hP hM h hα hβ (sectionCondition_level hP hM h a.hJ nA (Nat.mul_pos hU' mD) pa)
      (sectionCondition_level hP hM h b.hJ nB (Nat.mul_pos hU mD) pb)
  have left : ∀ w, IsMonomiallyBoundedAt s a.J w → IsMonomiallyBoundedAt s b.J w → logNorm a w - logNorm b w < x → IsMutuallyBoundedAt ⟨_, hr⟩ s w := by
    intro w pa pb hw
    obtain ⟨e1, R, hR, hc, hp⟩ := c1 w (psJ s w pa pb)
    refine equivalent_trans h (d1 w R hR hc hp (idealNorm_level_lt_of_lt_sub_one hP hM a b w N U U' k hk ?_)) e1
    have := mul_lt_mul_of_pos_left hw (by exact_mod_cast hN : (0 : ℝ) < N)
    linarith
  have right : ∀ w, IsMonomiallyBoundedAt t a.J w → IsMonomiallyBoundedAt t b.J w → y < logNorm a w - logNorm b w → IsMutuallyBoundedAt ⟨_, hr⟩ t w := by
    intro w pa pb hw
    obtain ⟨e1, R, hR, hc, hp⟩ := c2 w (psJ t w pa pb)
    refine equivalent_trans h (d2 w R hR hc hp (idealNorm_level_lt_of_add_one_lt hP hM a b w N U U' k hk ?_)) e1
    have := mul_lt_mul_of_pos_left hw (by exact_mod_cast hN : (0 : ℝ) < N)
    linarith
  have mid : ∀ w, IsMonomiallyBoundedAt s a.J w → IsMonomiallyBoundedAt s b.J w → IsMonomiallyBoundedAt t a.J w → IsMonomiallyBoundedAt t b.J w → IsMonomiallyBoundedAt s t.1 w → IsMonomiallyBoundedAt t s.1 w →
      IsMutuallyBoundedAt ⟨_, hr⟩ s w ∧ IsMutuallyBoundedAt ⟨_, hr⟩ t w := by
    intro w sa sb ta tb e1 e2
    have js := psJ s w sa sb
    have jt := psJ t w ta tb
    obtain ⟨R, hR1, hR2, hc, hp⟩ := c3 w js jt ⟨e1, e2⟩
    obtain ⟨f1, f2⟩ := d3 w R hR1 hR2 hc hp
    exact ⟨equivalent_trans h f1 (c1 w js).1, equivalent_trans h f2 (c2 w jt).1⟩
  have oS := ((isOpen_seenLocus s a).inter (isOpen_seenLocus s b))
  have oT := ((isOpen_seenLocus t a).inter (isOpen_seenLocus t b))
  have oM := ((oS.inter oT).inter (isOpen_interior (s := {w | IsMonomiallyBoundedAt s t.1 w}))).inter
    (isOpen_interior (s := {w | IsMonomiallyBoundedAt t s.1 w}))
  have inMid : ∀ w ∈ K0, logNorm a w - logNorm b w ≤ y → x ≤ logNorm a w - logNorm b w →
      w ∈ ((principalLocusLevelZero s a ∩ principalLocusLevelZero s b) ∩ (principalLocusLevelZero t a ∩ principalLocusLevelZero t b) ∩ interior {w | IsMonomiallyBoundedAt s t.1 w}) ∩
        interior {w | IsMonomiallyBoundedAt t s.1 w} := fun w hK h1 h2 =>
    ⟨⟨⟨hs w hK h1, ht w hK h2⟩, (hst w hK h1 h2).1⟩, (hst w hK h1 h2).2⟩
  have mid' : ∀ w ∈ ((principalLocusLevelZero s a ∩ principalLocusLevelZero s b) ∩ (principalLocusLevelZero t a ∩ principalLocusLevelZero t b) ∩ interior {w | IsMonomiallyBoundedAt s t.1 w}) ∩
      interior {w | IsMonomiallyBoundedAt t s.1 w}, IsMutuallyBoundedAt ⟨_, hr⟩ s w ∧ IsMutuallyBoundedAt ⟨_, hr⟩ t w := fun w hw =>
    mid w (isMonomiallyBoundedAt_of_mem_seenLocus hw.1.1.1.1) (isMonomiallyBoundedAt_of_mem_seenLocus hw.1.1.1.2) (isMonomiallyBoundedAt_of_mem_seenLocus hw.1.1.2.1) (isMonomiallyBoundedAt_of_mem_seenLocus hw.1.1.2.2)
      (interior_subset (s := {w | IsMonomiallyBoundedAt s t.1 w}) hw.1.2) (interior_subset (s := {w | IsMonomiallyBoundedAt t s.1 w}) hw.2)
  refine ⟨⟨_, hr⟩, fun w₀ hK hy₀ => ?_, fun w₀ hK hx₀ => ?_⟩
  · rcases lt_or_ge (logNorm a w₀ - logNorm b w₀) x with hl | hl
    · exact mem_interior_setOf_of_isOpen _ (oS.inter (isOpen_lt hφ continuous_const)) ⟨hs w₀ hK hy₀, hl⟩ fun w hw =>
        left w (isMonomiallyBoundedAt_of_mem_seenLocus hw.1.1) (isMonomiallyBoundedAt_of_mem_seenLocus hw.1.2) hw.2
    · exact mem_interior_setOf_of_isOpen _ oM (inMid w₀ hK hy₀ hl) fun w hw => (mid' w hw).1
  · rcases lt_or_ge y (logNorm a w₀ - logNorm b w₀) with hl | hl
    · exact mem_interior_setOf_of_isOpen _ (oT.inter (isOpen_lt continuous_const hφ)) ⟨ht w₀ hK hx₀, hl⟩ fun w hw =>
        right w (isMonomiallyBoundedAt_of_mem_seenLocus hw.1.1) (isMonomiallyBoundedAt_of_mem_seenLocus hw.1.2) hw.2
    · exact mem_interior_setOf_of_isOpen _ oM (inMid w₀ hK hl hx₀) fun w hw => (mid' w hw).2

include hP hM h in
theorem canGlue_germOfNormSphere (H1 : ExistsModelsWithCommonPrincipalCenter F) (H2 : GluedSumIdealAgreesWithModels F) : (germOfNormSphere F h hP hM).CanGlue := by
  intro i
  cases i with
  | succ i =>
    intro K0 φ b c s t _ _ _ _ _
    exact ⟨s, fun w _ => (w : PEmpty).elim, fun w _ => (w : PEmpty).elim⟩
  | zero =>
    intro K0 φ b c s t _ hbc hs ht hst
    obtain ⟨r, h1, h2⟩ := exists_stableModel_isMutuallyBoundedAt_of_lt hP hM h H1 H2 (K0 : Set (NormSphere F)) φ.num φ.den b c s t hbc
      (fun w hw hc => hs ⟨hw, hc⟩) (fun w hw hb => ht ⟨hw, hb⟩) (fun w hw hc hb => hst ⟨⟨hw, hc⟩, hb⟩)
    refine ⟨r, fun w hw => ?_, fun w hw => ?_⟩
    · have e := h1 w hw.1 hw.2
      exact ⟨interior_mono (fun x (hx : x ∈ {x | IsMutuallyBoundedAt r s x}) => hx.1) e,
        interior_mono (fun x (hx : x ∈ {x | IsMutuallyBoundedAt r s x}) => hx.2) e⟩
    · have e := h2 w hw.1 hw.2
      exact ⟨interior_mono (fun x (hx : x ∈ {x | IsMutuallyBoundedAt r t x}) => hx.1) e,
        interior_mono (fun x (hx : x ∈ {x | IsMutuallyBoundedAt r t x}) => hx.2) e⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealGluing
