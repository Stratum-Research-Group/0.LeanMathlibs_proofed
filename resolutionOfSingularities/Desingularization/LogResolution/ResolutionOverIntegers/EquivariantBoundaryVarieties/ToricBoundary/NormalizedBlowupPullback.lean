import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalContraction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialSpanIntersection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨P, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem away_le_away_mul {A : Subalgebra k K} {b c : K} (hc : c ∈ A) (h0 : b * c ≠ 0) :
    away A b ≤ away A (b * c) := by
  rw [away, Algebra.adjoin_le_iff]
  rintro x (hx | rfl)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · have hbc : b⁻¹ = c * (b * c)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_comm c, mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul h0), mul_one]
    rw [hbc]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hc)) (Algebra.subset_adjoin (Or.inr rfl))

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem exists_isUnitIn_forall_away_of_finset {A R : Subalgebra k K} {ι : Type*} (s : Finset ι)
    (P : ι → Subalgebra k K → Prop) (hmono : ∀ i, ∀ B B' : Subalgebra k K, B ≤ B' → P i B → P i B')
    (hloc : ∀ i ∈ s, ∃ b ∈ A, IsUnitIn R b ∧ P i (away A b)) :
    ∃ u ∈ A, IsUnitIn R u ∧ ∀ i ∈ s, P i (away A u) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨u, hu, huR, hP⟩ := ih (fun i hi => hloc i (Finset.mem_insert_of_mem hi))
    obtain ⟨b, hb, hbR, hPb⟩ := hloc a (Finset.mem_insert_self a s)
    have h0 : u * b ≠ 0 := mul_ne_zero huR.2.1 hbR.2.1
    refine ⟨u * b, A.mul_mem hu hb, isUnitIn_mul huR hbR, ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · refine hmono _ _ _ ?_ hPb
      rw [mul_comm] at h0 ⊢
      exact away_le_away_mul hu h0
    · exact hmono _ _ _ (away_le_away_mul hb h0) (hP i hi)

theorem spanIn_mono_subalgebra {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : spanIn R S ⊆ spanIn ξ S := by
  intro x hx
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨(a : K), h a.2⟩ : ξ) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

theorem exists_isUnitIn_mem_spanIn_away (hB : ChartAxioms k) {A R : Subalgebra k K} (hR : R ∈ spec A) {T : Set K} {x : K}
    (hx : x ∈ spanIn R T) : ∃ b ∈ A, IsUnitIn R b ∧ x ∈ spanIn (away A b) T := by
  have hL := (hB.spec_iff.1 hR).2
  obtain ⟨b, hb, hbR, hbx⟩ := (hB.span_loc hL).1 hx
  exact ⟨b, hb, hbR, (hB.span_away hb hbR.2.1).2 ⟨1, by rw [pow_one]; exact hbx⟩⟩

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  unfold spanIn at *
  exact Submodule.span_le.2 h

theorem mem_radicalIn_singleton_trans {R : Subalgebra k K} {x y z : K} (hx : x ∈ radicalIn R {y}) (hy : y ∈ radicalIn R {z}) : x ∈ radicalIn R {z} := by
  obtain ⟨hxR, n, hn⟩ := hx
  obtain ⟨-, m, hm⟩ := hy
  refine ⟨hxR, n * m, ?_⟩
  unfold spanIn at hn hm ⊢
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hn hm ⊢
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hm
  refine ⟨a ^ m * b, ?_⟩
  rw [pow_mul, ← ha, smul_pow, ← hb]
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_pow]
  ring

theorem isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup (hB : ChartAxioms k) (hN : NormalizedBlowupProperties k) {V : PointSpace k K} {J : IdealSheaf k K} (hV : IsNormalVariety V) (hJ : IsCoherentIdeal V J)
    {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ normalizedBlowup V J) (hle : R ≤ R') :
    IsLocalSubalgebra R' ∧ ∃ R₀ ∈ V, Dominates R' R₀ ∧ R ≤ R₀ := by
  have hloc : IsLocalSubalgebra R' := VarietyProperties.isLocalSubalgebra_of_mem hB (hN.var hV hJ).1 hR'
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR'
  obtain ⟨R₃, ⟨h3, hd3⟩, -⟩ := hB.centre hloc hle
  have hR₃ : R₃ ∈ V := ((VarietyProperties.mem_spec_iff hB hV hR).1 h3).1
  have heq : R₃ = R₀ := VarietyProperties.eq_of_dominates_common hB hV hR₃ hR₀ hloc hd3 hdom
  exact ⟨hloc, R₀, hR₀, hdom, heq ▸ le_of_mem_spec h3⟩

theorem pullback_eq_spanIn_pullback_of_mem_normalizedBlowup (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {X V : PointSpace k K} {π₀ J : IdealSheaf k K}
    (hG : IsGoodOverBase X π₀ V) (hJ : IsCoherentIdeal V J) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ normalizedBlowup V J)
    (hle : R ≤ R') : pullback X π₀ R' = spanIn R' (pullback X π₀ R) := by
  obtain ⟨hX, hπ, hV, hOv, -⟩ := hG
  obtain ⟨hloc, R₀, hR₀, hd, hle₀⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB hN hV hJ hR hR' hle
  have e1 : pullback X π₀ R' = spanIn R' (pullback X π₀ R₀) := by
    rw [← hI.pull_pull hX hV hOv hloc ⟨R₀, hR₀, hd⟩, hI.pull_at hV hR₀ hloc hd]
  have hidl : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX ⟨subset_rfl, fun _ h => hVar.pt hV h⟩ hOv hπ).1
  have e2 : pullback X π₀ R₀ = spanIn R₀ (pullback X π₀ R) := hI.gen hV hidl hR hR₀ hle₀
  rw [e1, e2, ToricResolution.SimplicialReduction.spanIn_spanIn_of_le hd.1]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction
