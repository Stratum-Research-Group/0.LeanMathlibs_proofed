import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RationalIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  {F : EquivariantBoundaryVariety Λ K 0} (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (h : NormSphereGermAxioms F)

noncomputable local instance instTopologicalSpaceNormSphere : TopologicalSpace (NormSphere F) := NormSphere.topology F

def rationalIdealOfModel (s : StableModel F) : RationalIdeal F := ⟨s.1, 1, s.2, le_rfl⟩

noncomputable def principalLocusLevelZero (s : StableModel F) (J : RationalIdeal F) : Set (NormSphere F) := interior {w | IsMonomiallyBoundedAt s J.J w}

theorem isOpen_seenLocus (s : StableModel F) (J : RationalIdeal F) : IsOpen (principalLocusLevelZero s J) := isOpen_interior

theorem isMonomiallyBoundedAt_of_mem_seenLocus {s : StableModel F} {J : RationalIdeal F} {w : NormSphere F} (hw : w ∈ principalLocusLevelZero s J) : IsMonomiallyBoundedAt s J.J w :=
  interior_subset (s := {w | IsMonomiallyBoundedAt s J.J w}) hw

include hP hM in
theorem isMonomiallyBoundedAt_unitIdeal {s : StableModel F} {J : IdealSheaf Λ K} {w : NormSphere F} (hw : IsMonomiallyBoundedAt s J w) : IsMonomiallyBoundedAt s unitIdeal w := by
  obtain ⟨R, hRg, hc, -⟩ := hw
  have hπ : ∀ R0 ∈ F.X, F.π R0 ⊆ R0 := fun R0 h0 => subset_of_isCoherentIdeal_of_isNormalVariety F.var F.idl h0
  have h1 : ∀ R0 ∈ F.X, (unitIdeal : IdealSheaf Λ K) R0 ⊆ R0 := fun _ _ => subset_rfl
  refine ⟨R, hRg, hc, {1}, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨R.one_mem, one_ne_zero, fun f hf => ⟨pullback_subset_self hπ R hf, 1, ?_⟩⟩
    rw [pow_one]; exact mem_spanIn_singleton_one (pullback_subset_self hπ R hf)
  · intro x hx
    rw [Finset.coe_singleton]; exact mem_spanIn_singleton_one (pullback_subset_self h1 R hx)
  · intro m hm
    rw [Finset.mem_singleton] at hm
    subst hm
    rw [w.1.one, idealNorm_unitIdeal hP hM]

include hP hM in
theorem seenLocus_subset_rationalIdealOne (s : StableModel F) (J : RationalIdeal F) : principalLocusLevelZero s J ⊆ principalLocusLevelZero s (rationalIdealOne hM) :=
  interior_mono fun _ hw => isMonomiallyBoundedAt_unitIdeal hP hM hw

include h in
theorem seenLocus_one_subset_rationalIdealOfModel (s : StableModel F) : principalLocusLevelZero s (rationalIdealOne hM) ⊆ principalLocusLevelZero s (rationalIdealOfModel s) :=
  interior_mono fun w hw => (h.2.2.2.1 s w hw).1

include h in
theorem seenLocus_one_subset_boundaryRationalIdeal (s : StableModel F) : principalLocusLevelZero s (rationalIdealOne hM) ⊆ principalLocusLevelZero s (boundaryRationalIdeal hM) :=
  interior_mono fun w hw => (h.2.2.2.1 s w hw).2

include h in
theorem seenLocus_trans (t s : StableModel F) (J : RationalIdeal F) : principalLocusLevelZero t (rationalIdealOfModel s) ∩ principalLocusLevelZero s J ⊆ principalLocusLevelZero t J := by
  unfold principalLocusLevelZero
  rw [← interior_inter]
  exact interior_mono fun w hw => h.2.2.2.2.1 s t J.J w J.hJ hw.1 hw.2

include h in
theorem isMonomiallyBoundedAt_idealPow_iff (s : StableModel F) (a : RationalIdeal F) (n : ℕ) (hn : 1 ≤ n) (w : NormSphere F) : IsMonomiallyBoundedAt s (idealPow a.J n) w ↔ IsMonomiallyBoundedAt s a.J w :=
  h.2.2.2.2.2.2.2.1 s a.J n w a.hJ (by omega)

include h in
theorem seenLocus_rationalIdealMul (s : StableModel F) (a b : RationalIdeal F) : principalLocusLevelZero s (rationalIdealMul hM a b) = principalLocusLevelZero s a ∩ principalLocusLevelZero s b := by
  unfold principalLocusLevelZero
  rw [← interior_inter]
  congr 1
  ext w
  show IsMonomiallyBoundedAt s (idealMul (idealPow a.J b.D) (idealPow b.J a.D)) w ↔ IsMonomiallyBoundedAt s a.J w ∧ IsMonomiallyBoundedAt s b.J w
  rw [h.2.2.2.2.2.1 s _ _ w ((isAdmissibleIdeal_mul_add_pow hM a.hJ a.hJ).2.2 b.D) ((isAdmissibleIdeal_mul_add_pow hM b.hJ b.hJ).2.2 a.D),
    isMonomiallyBoundedAt_idealPow_iff h s a b.D b.hD, isMonomiallyBoundedAt_idealPow_iff h s b a.D a.hD]

include h in
theorem inter_seenLocus_subset_rationalIdealSup (s : StableModel F) (a b : RationalIdeal F) : principalLocusLevelZero s a ∩ principalLocusLevelZero s b ⊆ principalLocusLevelZero s (rationalIdealSup hM a b) := by
  unfold principalLocusLevelZero
  rw [← interior_inter]
  refine interior_mono fun w hw => ?_
  exact h.2.2.2.2.2.2.1 s _ _ w ((isAdmissibleIdeal_mul_add_pow hM a.hJ a.hJ).2.2 b.D) ((isAdmissibleIdeal_mul_add_pow hM b.hJ b.hJ).2.2 a.D)
    ((isMonomiallyBoundedAt_idealPow_iff h s a b.D b.hD w).2 hw.1) ((isMonomiallyBoundedAt_idealPow_iff h s b a.D a.hD w).2 hw.2)

include h in
theorem seenLocus_rationalIdealPow (s : StableModel F) (a : RationalIdeal F) (q : {q : ℚ // 0 < q}) : principalLocusLevelZero s (rationalIdealPow hM a q) = principalLocusLevelZero s a := by
  unfold principalLocusLevelZero
  congr 1
  ext w
  have : 0 < q.1.num := Rat.num_pos.2 q.2
  exact isMonomiallyBoundedAt_idealPow_iff h s a q.1.num.toNat (by omega) w

include h in
theorem mem_seenLocus_of_logNorm_eq_near (s : StableModel F) (a b J J' : RationalIdeal F) (x y : ℝ) (w : NormSphere F) (ha : w ∈ principalLocusLevelZero s a) (hb : w ∈ principalLocusLevelZero s b)
    (hx : x < logNorm a w - logNorm b w) (hy : logNorm a w - logNorm b w < y)
    (hJJ : ∀ w', x < logNorm a w' - logNorm b w' → logNorm a w' - logNorm b w' < y → logNorm J w' = logNorm J' w')
    (hJ : w ∈ principalLocusLevelZero s J) : w ∈ principalLocusLevelZero s J' := by
  have hc : Continuous fun w' => logNorm a w' - logNorm b w' := (h.2.2.1 a).sub (h.2.2.1 b)
  have ho : IsOpen ((principalLocusLevelZero s a ∩ principalLocusLevelZero s b ∩ principalLocusLevelZero s J) ∩ (fun w' => logNorm a w' - logNorm b w') ⁻¹' Ioo x y) :=
    (((isOpen_seenLocus s a).inter (isOpen_seenLocus s b)).inter (isOpen_seenLocus s J)).inter (isOpen_Ioo.preimage hc)
  refine mem_interior.2 ⟨_, ?_, ho, ⟨⟨⟨ha, hb⟩, hJ⟩, hx, hy⟩⟩
  rintro u ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
  exact h.2.2.2.2.2.2.2.2 s a b J J' u (isMonomiallyBoundedAt_of_mem_seenLocus h1) (isMonomiallyBoundedAt_of_mem_seenLocus h2)
    (fun w' e => hJJ w' (by rw [e]; exact h4) (by rw [e]; exact h5)) (isMonomiallyBoundedAt_of_mem_seenLocus h3)

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels
