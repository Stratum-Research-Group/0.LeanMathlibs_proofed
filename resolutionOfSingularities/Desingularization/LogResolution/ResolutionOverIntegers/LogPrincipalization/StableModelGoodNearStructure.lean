import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereGermDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.EmptyNormSphere
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem mem_of_mem_spanIn {R : Subalgebra Λ K} {S : Set K} (hS : S ⊆ R) {x : K} (hx : x ∈ spanIn R S) : x ∈ R := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy

theorem mem_spanIn_singleton_one {R : Subalgebra Λ K} {x : K} (hx : x ∈ R) : x ∈ spanIn R {1} := by
  have := Submodule.smul_mem (Submodule.span R ({1} : Set K)) (⟨x, hx⟩ : R) (Submodule.subset_span rfl)
  rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
  exact this

theorem subset_of_isCoherentIdeal {X : PointSpace Λ K} {J : IdealSheaf Λ K} (hX : IsNormalVariety X) (hJ : IsCoherentIdeal X J) {R : Subalgebra Λ K}
    (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  have hR' := hR
  rw [hXs] at hR'
  simp only [mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hch A hA) (by rw [hXs]; exact subset_biUnion_of_mem hA)
  rw [hJS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  refine fun x hx => mem_of_mem_spanIn (fun y hy => ?_) hx
  exact Algebra.subset_adjoin (Or.inl (hSA hy))

theorem pullback_subset {X : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : ∀ R ∈ X, J R ⊆ R) (R : Subalgebra Λ K) :
    pullback X J R ⊆ R :=
  fun _ hx => mem_of_mem_spanIn (by rintro f ⟨R0, hR0, hdom, hf⟩; exact hdom.1 (hJ R0 hR0 hf)) hx

theorem bddAbove_toFun_of_subset {W : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : ∀ R ∈ W, J R ⊆ R) (w : LocalSeminorm Λ K) :
    BddAbove {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ J R, t = w.v f} := by
  refine ⟨1, ?_⟩
  rintro t ⟨R, hR, hc, f, hf, rfl⟩
  exact (hc.2 f (hJ R hR hf)).1

theorem toFun_le_idealNorm {W : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : ∀ R ∈ W, J R ⊆ R) {w : LocalSeminorm Λ K} {R : Subalgebra Λ K}
    (hR : R ∈ W) (hc : w.IsCentredAt R) {f : K} (hf : f ∈ J R) : w.v f ≤ idealNorm W J w :=
  le_csSup (bddAbove_toFun_of_subset hJ w) ⟨R, hR, hc, f, hf, rfl⟩

theorem idealNorm_nonneg (W : PointSpace Λ K) (J : IdealSheaf Λ K) (w : LocalSeminorm Λ K) : 0 ≤ idealNorm W J w := by
  unfold idealNorm
  exact Real.sSup_nonneg (by rintro t ⟨R', -, -, f, -, rfl⟩; exact w.nonneg f)

theorem isCentredAt_of_dominates {w : LocalSeminorm Λ K} {R R0 : Subalgebra Λ K} (hc : w.IsCentredAt R) (hd : Dominates R R0) :
    w.IsCentredAt R0 := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hnu hu; exact hnu ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hnu; exact (hd.2 ⟨hf, hnu⟩).2

theorem toFun_le_and_mem_of_mem_spanIn {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hc : w.IsCentredAt R) {S : Set K} (hS : S ⊆ R) {c : ℝ}
    (h0 : 0 ≤ c) (hb : ∀ f ∈ S, w.v f ≤ c) {x : K} (hx : x ∈ spanIn R S) : w.v x ≤ c ∧ x ∈ R := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨hb y hy, hS hy⟩
  | zero =>
    refine ⟨?_, R.zero_mem⟩
    have : w.v 0 = 0 := (w.supp 0 (hc.1 R.zero_mem)).2 (fun h => h.2.1 rfl)
    rw [this]; exact h0
  | add y z _ _ hy hz =>
    exact ⟨le_trans (w.add y (hc.1 hy.2) z (hc.1 hz.2)) (max_le hy.1 hz.1), R.add_mem hy.2 hz.2⟩
  | smul r y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨?_, R.mul_mem r.2 hy.2⟩
    rw [w.mul _ (hc.1 r.2) _ (hc.1 hy.2)]
    have h1 : w.v r ≤ 1 := (hc.2 r r.2).1
    have h2 : 0 ≤ w.v y := w.nonneg y
    nlinarith [w.nonneg r]

theorem toFun_le_idealNorm_of_mem_pullback {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {J : IdealSheaf Λ K} (hJX : ∀ R0 ∈ F.X, J R0 ⊆ R0) {w : LocalSeminorm Λ K}
    {R : Subalgebra Λ K} (hc : w.IsCentredAt R) {x : K} (hx : x ∈ pullback F.X J R) : w.v x ≤ idealNorm F.X J w := by
  have hS : {f | ∃ R0 ∈ F.X, Dominates R R0 ∧ f ∈ J R0} ⊆ (R : Set K) := by
    rintro f ⟨R0, hR0, hd, hf⟩; exact hd.1 (hJX R0 hR0 hf)
  refine (toFun_le_and_mem_of_mem_spanIn hc hS (idealNorm_nonneg _ _ _) ?_ hx).1
  rintro f ⟨R0, hR0, hd, hf⟩
  exact toFun_le_idealNorm hJX hR0 (isCentredAt_of_dominates hc hd) hf

theorem coe_subset_self {X : PointSpace Λ K} : ∀ R0 ∈ X, (fun R : Subalgebra Λ K => (R : Set K)) R0 ⊆ R0 :=
  fun _ _ _ hx => hx

theorem pullback_one_subset {X : PointSpace Λ K} (R : Subalgebra Λ K) : pullback X (fun R : Subalgebra Λ K => (R : Set K)) R ⊆ R :=
  pullback_subset coe_subset_self R

theorem isMonomiallyBoundedAt_one_iff (F : EquivariantBoundaryVariety Λ K 0) (s : StableModel F) (w : NormSphere F) :
    IsMonomiallyBoundedAt s (fun R => (R : Set K)) w ↔ ∃ R ∈ logRegularLocus F s.1, w.1.IsCentredAt R := by
  constructor
  · rintro ⟨R, hR, hc, -⟩; exact ⟨R, hR, hc⟩
  · rintro ⟨R, hR, hc⟩
    have hπ : ∀ R0 ∈ F.X, F.π R0 ⊆ R0 := fun R0 h => subset_of_isCoherentIdeal F.var F.idl h
    have hw := w.2.1
    simp only [EquivariantBoundaryVariety.tube, mem_ofPred_eq] at hw
    obtain ⟨-, -, R0, hR0, hc0⟩ := hw
    refine ⟨R, hR, hc, {1}, ?_, ?_, ?_⟩
    · intro m hm
      simp only [Finset.coe_singleton, mem_singleton_iff] at hm
      subst hm
      refine ⟨R.one_mem, one_ne_zero, fun f hf => ⟨pullback_subset hπ R hf, 1, ?_⟩⟩
      rw [pow_one]; exact mem_spanIn_singleton_one (pullback_subset hπ R hf)
    · intro f hf
      simp only [Finset.coe_singleton]
      exact mem_spanIn_singleton_one (pullback_one_subset R hf)
    · intro m hm
      rw [Finset.mem_singleton] at hm; subst hm
      have h1 : w.1.v 1 ≤ idealNorm F.X (fun R => (R : Set K)) w.1 := toFun_le_idealNorm coe_subset_self hR0 hc0 R0.one_mem
      exact h1

theorem isMonomiallyBoundedAt_of_pullback_eq_spanIn (F : EquivariantBoundaryVariety Λ K 0) (s : StableModel F) (J : IdealSheaf Λ K) (hJX : ∀ R0 ∈ F.X, J R0 ⊆ R0)
    (w : NormSphere F) {R : Subalgebra Λ K} (hR : R ∈ logRegularLocus F s.1) (hc : w.1.IsCentredAt R) {g : K}
    (hg : pullback F.X J R = spanIn R {g}) (hg0 : g ≠ 0) (hrad : pullback F.X F.π R ⊆ radicalIn R {g}) : IsMonomiallyBoundedAt s J w := by
  have hgJ : g ∈ pullback F.X J R := by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
  refine ⟨R, hR, hc, {g}, ?_, ?_, ?_⟩
  · intro m hm
    simp only [Finset.coe_singleton, mem_singleton_iff] at hm
    subst hm; exact ⟨pullback_subset hJX R hgJ, hg0, hrad⟩
  · rw [hg]; simp
  · intro m hm
    rw [Finset.mem_singleton] at hm; subst hm
    exact toFun_le_idealNorm_of_mem_pullback F hJX hc hgJ

theorem isMonomiallyBoundedAt_boundaryIdeal_of_pullback_eq (F : EquivariantBoundaryVariety Λ K 0) (s : StableModel F) (w : NormSphere F) {R : Subalgebra Λ K}
    (hR : R ∈ logRegularLocus F s.1) (hc : w.1.IsCentredAt R) {g : K} (hg : pullback F.X F.π R = spanIn R {g}) (hg0 : g ≠ 0) :
    IsMonomiallyBoundedAt s F.π w := by
  have hπ : ∀ R0 ∈ F.X, F.π R0 ⊆ R0 := fun R0 h => subset_of_isCoherentIdeal F.var F.idl h
  refine isMonomiallyBoundedAt_of_pullback_eq_spanIn F s F.π hπ w hR hc hg hg0 ?_
  intro f hf
  refine ⟨pullback_subset hπ R hf, 1, ?_⟩
  rw [pow_one, ← hg]; exact hf

theorem stableModelGoodNearStructure (F : EquivariantBoundaryVariety Λ K 0) : StableModelGoodNearStructure F := by
  rintro w ⟨σ, hσ⟩
  obtain ⟨J, hJ, hW⟩ := σ.model
  obtain ⟨-, U, hU, hwU, hUL⟩ := hσ
  refine ⟨⟨J, hJ⟩, Subtype.val ⁻¹' U, isOpen_induced (t := F.topology) hU, hwU rfl, fun w' hw' => ?_⟩
  have ht : w'.1 ∈ F.tube σ.V := hUL ⟨hw', w'.2⟩
  simp only [EquivariantBoundaryVariety.tube, mem_ofPred_eq] at ht
  obtain ⟨-, -, R, hRV, hc⟩ := ht
  refine (isMonomiallyBoundedAt_one_iff F ⟨J, hJ⟩ w').2 ⟨R, ⟨?_, ?_⟩, hc⟩
  · have := σ.op.1 hRV; rwa [hW] at this
  · obtain ⟨C, -⟩ := (σ.snc R hRV).1; exact ⟨C⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.EmptyNormSphere
