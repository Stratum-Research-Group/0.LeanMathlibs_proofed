import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowDictionary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
namespace WindowWeakPrincipalizationOfDictionary
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hy

theorem apply_subset_of_isCoherentIdeal {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {R : Subalgebra k K}
    (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hX
  have hR' : R ∈ ⋃ A ∈ s, spec A := hXe ▸ hR
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hsub : spec A ⊆ X := by
    rw [hXe]; intro y hy; simp only [Set.mem_iUnion]; exact ⟨A, hA, hy⟩
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hch A hA) hsub
  rw [hJS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  exact spanIn_subset fun x hx => Algebra.subset_adjoin (Or.inl (hSA hx))

theorem toFun_zero (w : SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_pow (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simpa using w.one
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow w hx n, pow_succ]

theorem toFun_le_of_mem_span (w : SeminormPoint k K) {R : Subalgebra k K} (hc : w.HasCenterOn R) {S : Set K} (hS : S ⊆ R) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ f ∈ S, w.v f ≤ M) : ∀ x ∈ Submodule.span R S, x ∈ R ∧ w.v x ≤ M := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨hS hy, hM y hy⟩
  | zero => exact ⟨R.zero_mem, by rw [toFun_zero]; exact hM0⟩
  | add y z _ _ hy hz =>
    exact ⟨R.add_mem hy.1 hz.1, (w.add y (hc.1 hy.1) z (hc.1 hz.1)).trans (max_le hy.2 hz.2)⟩
  | smul r y _ hy =>
    simp only [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨R.mul_mem r.2 hy.1, ?_⟩
    rw [w.mul _ (hc.1 r.2) _ (hc.1 hy.1)]
    have h1 : w.v r ≤ 1 := (hc.2 r r.2).1
    calc w.v r * w.v y ≤ 1 * M := mul_le_mul h1 hy.2 (w.nonneg _) zero_le_one
      _ = M := one_mul M

theorem toFun_le_pow_of_mem_span_pow (w : SeminormPoint k K) {R : Subalgebra k K} (hc : w.HasCenterOn R) {S : Set K} (hS : S ⊆ R) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ f ∈ S, w.v f ≤ M) :
    ∀ n : ℕ, ∀ x ∈ (Submodule.span R S) ^ n, x ∈ R ∧ w.v x ≤ M ^ n
  | 0, x, hx => by
    rw [pow_zero] at hx
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx
    exact ⟨y.2, by rw [pow_zero]; exact (hc.2 _ y.2).1⟩
  | n + 1, x, hx => by
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨ha1, ha2⟩ := toFun_le_pow_of_mem_span_pow w hc hS hM0 hM n a ha
      obtain ⟨hb1, hb2⟩ := toFun_le_of_mem_span w hc hS hM0 hM b hb
      refine ⟨R.mul_mem ha1 hb1, ?_⟩
      rw [w.mul _ (hc.1 ha1) _ (hc.1 hb1), pow_succ]
      exact mul_le_mul ha2 hb2 (w.nonneg _) (pow_nonneg hM0 n)
    · exact ⟨R.add_mem ha.1 hb.1, (w.add a (hc.1 ha.1) b (hc.1 hb.1)).trans (max_le ha.2 hb.2)⟩

theorem idealNorm_powIdeal {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) (w : SeminormPoint k K) {n : ℕ}
    (hn : 1 ≤ n) : idealNorm X (powIdeal J n) w = idealNorm X J w ^ n := by
  unfold idealNorm
  set S := {t | ∃ R ∈ X, w.HasCenterOn R ∧ ∃ f ∈ J R, t = w.v f} with hSdef
  set Sn := {t | ∃ R ∈ X, w.HasCenterOn R ∧ ∃ f ∈ powIdeal J n R, t = w.v f} with hSndef
  have hbdd : BddAbove S := ⟨1, by
    rintro t ⟨R, hR, hc, f, hf, rfl⟩; exact (hc.2 f (apply_subset_of_isCoherentIdeal hX hJ hR hf)).1⟩
  have hM0 : 0 ≤ sSup S := Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)
  have hup : ∀ t ∈ Sn, t ≤ sSup S ^ n := by
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    exact (toFun_le_pow_of_mem_span_pow w hc (apply_subset_of_isCoherentIdeal hX hJ hR) hM0
      (fun g hg => le_csSup hbdd ⟨R, hR, hc, g, hg, rfl⟩) n f hf).2
  have hbn : BddAbove Sn := ⟨_, hup⟩
  have hN0 : 0 ≤ sSup Sn := Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)
  apply le_antisymm (Real.sSup_le hup (pow_nonneg hM0 n))
  have hn0 : n ≠ 0 := by omega
  have hlow : ∀ t ∈ S, t ≤ sSup Sn ^ (n⁻¹ : ℝ) := by
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    have hfR : f ∈ w.R := hc.1 (apply_subset_of_isCoherentIdeal hX hJ hR hf)
    have hmem : w.v f ^ n ∈ Sn := ⟨R, hR, hc, f ^ n,
      Submodule.pow_mem_pow _ (Submodule.subset_span hf) n, (toFun_pow w hfR n).symm⟩
    rw [← Real.pow_rpow_inv_natCast (w.nonneg f) hn0]
    exact Real.rpow_le_rpow (pow_nonneg (w.nonneg f) n) (le_csSup hbn hmem) (by positivity)
  have hMle : sSup S ≤ sSup Sn ^ (n⁻¹ : ℝ) := Real.sSup_le hlow (Real.rpow_nonneg hN0 _)
  calc sSup S ^ n ≤ (sSup Sn ^ (n⁻¹ : ℝ)) ^ n := pow_le_pow_left₀ hM0 hMle n
    _ = sSup Sn := Real.rpow_inv_natCast_pow hN0 hn0

theorem toFun_le_idealNorm {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) (w : SeminormPoint k K)
    {R : Subalgebra k K} (hR : R ∈ X) (hc : w.HasCenterOn R) {f : K} (hf : f ∈ J R) : w.v f ≤ idealNorm X J w :=
  le_csSup ⟨1, by rintro t ⟨R, hR, hc, f, hf, rfl⟩; exact (hc.2 f (apply_subset_of_isCoherentIdeal hX hJ hR hf)).1⟩
    ⟨R, hR, hc, f, hf, rfl⟩

theorem hasCenter_of_dominates {w : SeminormPoint k K} {R S : Subalgebra k K} (hc : w.HasCenterOn R) (hD : Dominates R S) :
    w.HasCenterOn S := by
  refine ⟨hD.1.trans hc.1, fun f hf => ⟨(hc.2 f (hD.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hD.1 hf)).2]
  constructor
  · intro h hu; exact h ⟨hD.1 hu.1, hu.2.1, hD.1 hu.2.2⟩
  · intro h hu; exact (hD.2 ⟨hf, h⟩).2 hu

end

end WindowWeakPrincipalizationOfDictionary
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
