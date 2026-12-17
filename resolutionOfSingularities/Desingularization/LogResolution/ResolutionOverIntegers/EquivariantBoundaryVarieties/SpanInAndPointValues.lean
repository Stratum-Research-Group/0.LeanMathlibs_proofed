import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace PrincipalIdealNorm
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

lemma mem_point_of_eq_top (w : LocalSeminorm k K) (hw : w.R = ⊤) (x : K) : x ∈ w.R := by
  rw [hw]
  exact Algebra.mem_top

lemma toFun_mul (w : LocalSeminorm k K) (hw : w.R = ⊤) (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (mem_point_of_eq_top w hw x) y (mem_point_of_eq_top w hw y)

lemma toFun_ne_zero (w : LocalSeminorm k K) (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x ≠ 0 := by
  intro h
  have h2 := (w.supp x (mem_point_of_eq_top w hw x)).1 h
  apply h2
  rw [hw]
  exact ⟨Algebra.mem_top, hx, Algebra.mem_top⟩

lemma toFun_pos (w : LocalSeminorm k K) (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : 0 < w.v x :=
  lt_of_le_of_ne (w.nonneg x) (toFun_ne_zero w hw hx).symm

lemma toFun_pow (w : LocalSeminorm k K) (hw : w.R = ⊤) (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, toFun_mul w hw, ih, pow_succ]

lemma toFun_div (w : LocalSeminorm k K) (hw : w.R = ⊤) (x : K) {y : K} (hy : y ≠ 0) : w.v (x / y) = w.v x / w.v y := by
  have h := toFun_mul w hw (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  rw [h, mul_div_cancel_right₀ _ (toFun_ne_zero w hw hy)]

lemma mem_tube_of_point_eq_top (hm : ModelProperties k) {j} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} {R : Subalgebra k K}
    (hW : F.IsBlowupModel W) (hR : R ∈ W) {w : LocalSeminorm k K} (hw : w.R = ⊤) (hc : w.IsCentredAt R) {A : PointSpace k K}
    (hA : R ∈ A) : w ∈ F.tube A := by
  obtain ⟨⟨w0, hw0, hw0R, -⟩, -⟩ := hm.surj hW hR
  obtain ⟨h1, h2, -⟩ := hw0
  refine ⟨?_, ?_, R, hA, hc⟩
  · rw [hw, ← hw0R]
    exact h1
  · rw [hw, ← hw0R]
    exact h2

lemma mem_spanIn_singleton {R : Subalgebra k K} {t x : K} : x ∈ spanIn R {t} ↔ ∃ a ∈ R, x = a * t := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma subset_spanIn {R : Subalgebra k K} (S : Set K) : S ⊆ spanIn R S := Submodule.subset_span

lemma spanIn_idem {R : Subalgebra k K} (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_eq]

lemma spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_mono h

lemma spanIn_empty (R : Subalgebra k K) : spanIn R (∅ : Set K) = {0} := by
  unfold spanIn
  rw [Submodule.span_empty]
  rfl

lemma spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  unfold spanIn at *
  exact Submodule.span_le.mpr h

lemma isChartPoint_of_mem (hV : VarietyProperties k) {W : PointSpace k K} {R : Subalgebra k K} (hW : IsNormalVariety W) (hR : R ∈ W) : IsChartPoint R :=
  let ⟨A, hA, hRA, _⟩ := hV.pt hW hR
  ⟨A, hA, hRA⟩

lemma isOpenSubspace_self (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

end PrincipalIdealNorm
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
