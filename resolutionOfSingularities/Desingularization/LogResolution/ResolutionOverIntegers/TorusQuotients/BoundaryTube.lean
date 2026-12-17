import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BumpFunctions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isNormalAffineChart_mem_spec_subset {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  rw [e] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hc A hA, hRA, by rw [e]; exact Set.subset_biUnion_of_mem hA⟩

theorem apply_subset_of_isCoherentIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_mem_spec_subset hW hR
  obtain ⟨S, -, hS, -, e⟩ := hJ A hA hAW
  rw [e R hRA]
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact NormalAffineChart.le_of_mem_spec hRA (hS hy)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 ha

theorem isOpenSubspace_self_of_isNormalVariety {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => exists_isNormalAffineChart_mem_spec_subset hW hR⟩

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 (fun h => h.2.1 rfl)

theorem mem_and_toFun_le_of_mem_spanIn (w : LocalSeminorm k K) {R : Subalgebra k K} (hR : R ≤ w.R) (hR1 : ∀ r ∈ R, w.v r ≤ 1) {S : Set K}
    (hS : S ⊆ R) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ s ∈ S, w.v s ≤ c) : ∀ g ∈ spanIn R S, g ∈ R ∧ w.v g ≤ c := by
  intro g hg
  change g ∈ Submodule.span R S at hg
  induction hg using Submodule.span_induction with
  | mem y hy => exact ⟨hS hy, hb y hy⟩
  | zero => exact ⟨zero_mem _, by rw [toFun_zero]; exact hc⟩
  | add a b _ _ ha hb' => exact ⟨add_mem ha.1 hb'.1, (w.add a (hR ha.1) b (hR hb'.1)).trans (max_le ha.2 hb'.2)⟩
  | smul r a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨mul_mem r.2 ha.1, ?_⟩
    rw [w.mul _ (hR r.2) _ (hR ha.1)]
    nlinarith [hR1 r r.2, w.nonneg r, w.nonneg a, ha.2]

theorem isCenteredAt_of_dominates {w : LocalSeminorm k K} {R R0 : Subalgebra k K} (c : w.IsCentredAt R) (d : Dominates R R0) : w.IsCentredAt R0 := by
  refine ⟨le_trans d.1 c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ?_⟩⟩
  rw [(c.2 f (d.1 hf)).2]
  constructor
  · intro h hu; exact h ⟨d.1 hu.1, hu.2.1, d.1 hu.2.2⟩
  · intro h hu; exact (d.2 ⟨hf, h⟩).2 hu

theorem bddAbove_toFun_boundaryIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) (w : LocalSeminorm k K) :
    BddAbove {t | ∃ R ∈ F.X, w.IsCentredAt R ∧ ∃ f ∈ F.π R, t = w.v f} :=
  ⟨1, fun _ ⟨R, hR, c, f, hf, ht⟩ => ht ▸ (c.2 f (apply_subset_of_isCoherentIdeal F.var F.idl hR hf)).1⟩

theorem mem_boundaryTube_of_mem_space {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} (hw : w ∈ boundaryTube F F.X) : w ∈ TiltPolydisc.boundaryTube F F.X := by
  obtain ⟨⟨h1, h2, R, hR, c⟩, hlt⟩ := hw
  refine ⟨h1, h2, R, ⟨hR, fun h1R => ?_⟩, c⟩
  have hgen : ∀ f ∈ {f | ∃ R0 ∈ F.X, Dominates R R0 ∧ f ∈ F.π R0}, f ∈ R ∧ w.v f ≤ idealNorm F.X F.π w := by
    rintro f ⟨R0, hR0, d, hf⟩
    exact ⟨d.1 (apply_subset_of_isCoherentIdeal F.var F.idl hR0 hf), le_csSup (bddAbove_toFun_boundaryIdeal F w) ⟨R0, hR0, isCenteredAt_of_dominates c d, f, hf, rfl⟩⟩
  have := (mem_and_toFun_le_of_mem_spanIn w c.1 (fun r hr => (c.2 r hr).1) (fun f hf => (hgen f hf).1)
    (Real.sSup_nonneg (fun t ht => by obtain ⟨_, _, _, f, _, rfl⟩ := ht; exact w.nonneg f)) (fun f hf => (hgen f hf).2) 1 h1R).2
  rw [w.one] at this
  unfold idealNorm at hlt
  linarith
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_boundaryTube_of_mem_of_subset_space (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {A : PointSpace k K} (hA : A ⊆ F.X) {w : LocalSeminorm k K}
    (hw : w ∈ TiltPolydisc.boundaryTube F A) : w ∈ boundaryTube F A := by
  obtain ⟨h1, h2, R, ⟨hRA, h1R⟩, c⟩ := hw
  refine ⟨⟨h1, h2, R, hRA, c⟩, ?_⟩
  have hRX := hA hRA
  have huniq := hM.centre (hM.self F).1 (⟨h1, h2, R, hRX, c⟩ : w ∈ F.tube F.X)
  obtain ⟨chart, hA0, hRA0, hA0X⟩ := exists_isNormalAffineChart_mem_spec_subset F.var hRX
  obtain ⟨S, hSf, hSA, -, e⟩ := F.idl chart hA0 hA0X
  have hSR : S ⊆ R := fun s hs => NormalAffineChart.le_of_mem_spec hRA0 (hSA hs)
  have hlt : ∀ s ∈ S, w.v s < 1 := by
    intro s hs
    refine ((c.2 s (hSR hs)).2).2 (fun hu => h1R ?_)
    have h1 : (1 : K) ∈ F.π R := by
      rw [e R hRA0]
      have : (⟨s⁻¹, hu.2.2⟩ : R) • s ∈ Submodule.span R S := Submodule.smul_mem _ _ (Submodule.subset_span hs)
      rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hu.2.1] at this
      exact this
    exact Submodule.subset_span ⟨R, hRX, ⟨le_rfl, subset_rfl⟩, h1⟩
  set c' : ℝ := max 0 (sSup (w.v '' S)) with hc'
  have hcb : ∀ s ∈ S, w.v s ≤ c' := fun s hs =>
    le_max_of_le_right (le_csSup (hSf.image _).bddAbove ⟨s, hs, rfl⟩)
  have hc1 : c' < 1 := by
    refine max_lt zero_lt_one ?_
    rcases (w.v '' S).eq_empty_or_nonempty with h | h
    · rw [h, Real.sSup_empty]; exact zero_lt_one
    · obtain ⟨s, hs, hs'⟩ := h.csSup_mem (hSf.image _)
      rw [← hs']; exact hlt s hs
  refine lt_of_le_of_lt (Real.sSup_le ?_ (le_max_left _ _)) hc1
  rintro t ⟨R0, hR0, c0, f, hf, rfl⟩
  have : R0 = R := huniq.unique ⟨hR0, c0⟩ ⟨hRX, c⟩
  subst this
  rw [e R0 hRA0] at hf
  exact (mem_and_toFun_le_of_mem_spanIn w c.1 (fun r hr => (c.2 r hr).1) hSR (le_max_left _ _) hcb f hf).2
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum
