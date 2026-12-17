import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.MonomialHull
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem isCosupportedIn_self {W : PointSpace k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) : IsCosupportedIn W I I :=
  fun R hR f hf => ⟨subset_of_isCoherentIdeal hW hI hR hf, 1, by rw [pow_one]; exact subset_spanIn hf⟩

theorem spanIn_subset_radicalIn_of_le {R R1 : Subalgebra k K} (hle : R ≤ R1) {h m : K} (hh : h ∈ radicalIn R {m}) :
    spanIn R1 {h} ⊆ radicalIn R1 {m} := by
  intro f hf
  obtain ⟨hhR, n, hn⟩ := hh
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span R1 {h} from hf)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show h ^ n ∈ Submodule.span R {m} from hn)
  simp only [Subalgebra.smul_def, smul_eq_mul] at hr ⊢
  refine ⟨R1.mul_mem c.2 (hle hhR), n, ?_⟩
  rw [mul_pow, ← hr]
  apply Submodule.mem_span_singleton.2
  refine ⟨⟨(c : K) ^ n * r, R1.mul_mem (R1.pow_mem c.2 n) (hle r.2)⟩, ?_⟩
  simp only [Subalgebra.smul_def, smul_eq_mul]; ring

theorem mem_and_ne_zero_of_pullback_eq_spanIn_singleton {W : PointSpace k K} (hW : IsNormalVariety W) {I : IdealSheaf k K} (hI : IsCoherentIdeal W I) {R1 R2 : Subalgebra k K}
    (hR1 : R1 ∈ W) (hd : Dominates R2 R1) {g : K} (hg : pullback W I R2 = spanIn R2 {g}) : g ∈ R2 ∧ g ≠ 0 := by
  have hsub : pullback W I R2 ⊆ (R2 : Set K) := by
    unfold pullback
    apply spanIn_subset_of_subset
    rintro f ⟨R0, h0, hd0, hf⟩
    exact hd0.1 (subset_of_isCoherentIdeal hW hI h0 hf)
  refine ⟨hsub (hg ▸ subset_spanIn (Set.mem_singleton g)), ?_⟩
  rintro rfl
  obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero_of_isCoherentIdeal hW hI hR1
  have : f ∈ pullback W I R2 := subset_spanIn ⟨R1, hR1, hd, hf⟩
  rw [hg] at this
  unfold spanIn at this; simp at this
  exact hf0 this

theorem idealNorm_mono (hP : ValuativePointProperties k) [FaithfulSMul k K] {W : PointSpace k K} (hW : IsNormalVariety W) {I J : IdealSheaf k K}
    (hI : IsCoherentIdeal W I) (hJ : IsCoherentIdeal W J) {w : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ W) (hc : w.IsCentredAt R)
    (h : I R ⊆ J R) : idealNorm W I w ≤ idealNorm W J w := by
  obtain ⟨S, hSf, hSR, ⟨f0, hf0, _⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hW hI hR
  obtain ⟨S', hS'f, hS'R, ⟨f1, hf1, _⟩, hS'⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hW hJ hR
  obtain ⟨⟨g, hgS, hg⟩, -⟩ := hP.norm (J := I) hW hR hc hSf ⟨f0, hf0⟩ hSR hS
  have := (hP.norm (J := J) hW hR hc hS'f ⟨f1, hf1⟩ hS'R hS').2 g (h (hS ▸ subset_spanIn hgS))
  rw [hg]; exact this

theorem eq_of_dominates_of_isBlowupModel (hM : ModelProperties k) (hP : ValuativePointProperties k) [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K}
    (hW : F.IsBlowupModel W) {R1 : Subalgebra k K} (hR1 : R1 ∈ W) :
    ∀ R0 ∈ F.X, ∀ R0' ∈ F.X, Dominates R1 R0 → Dominates R1 R0' → R0 = R0' := by
  obtain ⟨⟨w, -, -, hc⟩, -⟩ := hM.surj hW hR1
  obtain ⟨O, hO, hOd⟩ := hP.cen_val w
  intro R0 h0 R0' h0' hd hd'
  exact eq_of_dominates_of_exists_valuationSubring F.var ⟨O, hO, hOd R1 hc⟩ h0 h0' hd hd'

theorem exists_dominates_mem_space_of_isBlowupModel (hM : ModelProperties k) [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K}
    (hW : F.IsBlowupModel W) {R : Subalgebra k K} (hR : R ∈ W) : ∃ R0 ∈ F.X, Dominates R R0 :=
  (hM.var hW).2.2.1.1 R hR

theorem exists_pullback_eq_spanIn_singleton (hM : ModelProperties k) (hP : ValuativePointProperties k) [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j}
    (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {W : PointSpace k K} (hW : F.IsBlowupModel W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ g, pullback F.X F.π R = spanIn R {g} := by
  obtain ⟨R0, h0, hd⟩ := exists_dominates_mem_space_of_isBlowupModel hM hW hR
  obtain ⟨g, hg⟩ := hπ R0 h0
  refine ⟨g, Set.Subset.antisymm ?_ ?_⟩
  · unfold pullback
    apply spanIn_subset_spanIn_of_subset
    rintro f ⟨R0', h0', hd', hf⟩
    have := eq_of_dominates_of_isBlowupModel hM hP hW hR R0' h0' R0 h0 hd' hd
    subst this
    rw [hg] at hf
    exact spanIn_subset_spanIn_of_le hd.1 hf
  · apply spanIn_subset_spanIn_of_subset
    rw [Set.singleton_subset_iff]
    exact subset_spanIn ⟨R0, h0, hd, hg ▸ subset_spanIn (Set.mem_singleton g)⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
