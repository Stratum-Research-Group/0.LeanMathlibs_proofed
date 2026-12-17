import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueLinearIndependence
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

structure OrthonormalFlagBasis (S : SimpleRootSetup K) (N : ℕ) where
  w : Fin N → K
  h' : Fin N → K
  hL : ∀ l, h' l ∈ S.L
  a : Fin N → Fin N → K
  aP : ∀ i l, a i l ∈ S.P
  wdef : ∀ i, w i = ∑ l, a i l * h' l
  tri : ∀ i l, i < l → a i l = 0
  diag : ∀ i, a i i ≠ 0
  span : ∀ i, h' i ∈ Submodule.span S.P (w '' {l | l ≤ i})
  norm1 : ∀ i, ‖w i‖ = 1
  orth : ∀ (c : Fin N → S.P) i, ‖(c i : K)‖ ≤ ‖∑ l, (c l : K) * w l‖

namespace OrthonormalFlagBasis
variable {S : SimpleRootSetup K} {N : ℕ} (W : OrthonormalFlagBasis S N)

theorem basis_mem (i : Fin N) : W.w i ∈ S.compositumClosureAdjoinRoot := by
  rw [W.wdef]
  exact Subfield.sum_mem _ fun l _ => Subfield.mul_mem _ (S.perfectSubfield_le_compositumClosureAdjoinRoot (W.aP i l))
    (S.compositum_le_compositumClosureAdjoinRoot (S.imageSubfield_le_compositum (W.hL l)))

theorem norm_basis_le_one (i : Fin N) : ‖W.w i‖ ≤ 1 := (W.norm1 i).le

theorem exists_sum_of_mem_span_image (T : Set (Fin N)) {v : K} (hv : v ∈ Submodule.span S.P (W.w '' T)) :
    ∃ e : Fin N → S.P, (∀ k, k ∉ T → e k = 0) ∧ v = ∑ k, (e k : K) * W.w k := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨fun k' => if k' = k then 1 else 0, fun k' hk' => ?_, ?_⟩
    · show (if k' = k then (1 : S.P) else 0) = 0
      rw [if_neg]; rintro rfl; exact hk' hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ k) h
  | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he, rfl⟩ := hx; obtain ⟨e', he', rfl⟩ := hy
    refine ⟨e + e', fun k hk => by rw [Pi.add_apply, he k hk, he' k hk, add_zero], ?_⟩
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply, Subfield.coe_add]; ring
  | smul r x _ hx =>
    obtain ⟨e, he, rfl⟩ := hx
    refine ⟨r • e, fun k hk => by rw [Pi.smul_apply, he k hk, smul_zero], ?_⟩
    rw [Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul]
    change (r : K) * _ = _
    ring

end OrthonormalFlagBasis

namespace OrthonormalFlagBasis
variable {S : SimpleRootSetup K} {N : ℕ} (W : OrthonormalFlagBasis S N)

theorem coeff_mem (i l : Fin N) : W.a i l ∈ S.compositumClosureAdjoinRoot := S.perfectSubfield_le_compositumClosureAdjoinRoot (W.aP i l)
theorem gen_mem (l : Fin N) : W.h' l ∈ S.compositumClosureAdjoinRoot := S.compositum_le_compositumClosureAdjoinRoot (S.imageSubfield_le_compositum (W.hL l))

theorem apply_basis_eq_sum {σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot} (hσ : σ ∈ imageFixingIsometrySubgroup S) (i : Fin N) :
    (σ ⟨W.w i, W.basis_mem i⟩ : K) = ∑ l, (σ ⟨W.a i l, W.coeff_mem i l⟩ : K) * W.h' l := by
  have e : (⟨W.w i, W.basis_mem i⟩ : S.compositumClosureAdjoinRoot) = ∑ l, (⟨W.a i l, W.coeff_mem i l⟩ : S.compositumClosureAdjoinRoot) * ⟨W.h' l, W.gen_mem l⟩ :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; simp [W.wdef])
  rw [e, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, Subfield.coe_mul, hσ.lfix ⟨W.h' l, W.gen_mem l⟩ (W.hL l)]

theorem exists_map_basis_sub_eq_sum_lower_add_small {σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot} (hσ : σ ∈ imageFixingIsometrySubgroup S) (i : Fin N) :
    ∃ e : Fin N → S.P, (∀ k, ¬ k < i → e k = 0) ∧ (∀ k, ‖(e k : K)‖ ≤ 1) ∧ ∃ d : K, ‖d‖ < 1 ∧
      (σ ⟨W.w i, W.basis_mem i⟩ : K) - W.w i = ∑ k, (e k : K) * W.w k + d * W.w i := by
  classical
  set s : Fin N → K := fun l => (σ ⟨W.a i l, W.coeff_mem i l⟩ : K) with hs
  have hsP : ∀ l, s l ∈ S.P := fun l => (hσ.pmap _ (W.aP i l)).1
  have hai0 : (⟨W.a i i, W.coeff_mem i i⟩ : S.compositumClosureAdjoinRoot) ≠ 0 := fun h => W.diag i (by
    have := congrArg Subtype.val h; simpa using this)
  have hpf := hσ.pfix _ (W.aP i i) hai0
  set d : K := (s i - W.a i i) / W.a i i with hd
  have hdP : d ∈ S.P := S.P.div_mem (S.P.sub_mem (hsP i) (W.aP i i)) (W.aP i i)
  have hd1 : ‖d‖ < 1 := by
    rw [hd, norm_div]; exact (div_lt_one (norm_pos_iff.2 (W.diag i))).2 hpf
  set v : K := ((σ ⟨W.w i, W.basis_mem i⟩ : K) - W.w i) - d * W.w i with hv
  have hv' : v = ∑ l, (s l - W.a i l - d * W.a i l) * W.h' l := by
    rw [hv, W.apply_basis_eq_sum hσ i, W.wdef i, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hs]; ring
  have hvspan : v ∈ Submodule.span S.P (W.w '' {k | k < i}) := by
    rw [hv']
    refine Submodule.sum_mem _ fun l _ => ?_
    rcases lt_trichotomy l i with h | rfl | h
    · have hc : s l - W.a i l - d * W.a i l ∈ S.P :=
        S.P.sub_mem (S.P.sub_mem (hsP l) (W.aP i l)) (S.P.mul_mem hdP (W.aP i l))
      have hsub : {k | k ≤ l} ⊆ {k | k < i} := by
        intro k hk
        exact lt_of_le_of_lt (show k ≤ l from hk) h
      have hh : W.h' l ∈ Submodule.span S.P (W.w '' {k | k < i}) :=
        Submodule.span_mono (Set.image_mono hsub) (W.span l)
      have := Submodule.smul_mem _ (⟨_, hc⟩ : S.P) hh
      rwa [Algebra.smul_def] at this
    · have : s l - W.a l l - d * W.a l l = 0 := by rw [hd]; field_simp [W.diag l]; ring
      rw [this, zero_mul]; exact Submodule.zero_mem _
    · have ha : W.a i l = 0 := W.tri i l h
      have hsl : s l = 0 := by
        have h0 : (⟨W.a i l, W.coeff_mem i l⟩ : S.compositumClosureAdjoinRoot) = 0 := Subtype.ext (by
          show W.a i l = ((0 : S.compositumClosureAdjoinRoot) : K); rw [ha]; simp)
        simp only [hs, h0, map_zero]; simp
      rw [hsl, ha]; simp
  obtain ⟨e, he, hve⟩ := W.exists_sum_of_mem_span_image _ hvspan
  have hδ : (σ ⟨W.w i, W.basis_mem i⟩ : K) - W.w i = ∑ k, (e k : K) * W.w k + d * W.w i := by
    rw [← hve, hv]; ring
  refine ⟨e, fun k hk => he k hk, fun k => ?_, d, hd1, hδ⟩
  by_cases hk : k < i
  · set e' : Fin N → S.P := fun k' => if k' = i then ⟨d, hdP⟩ else e k'
    have hsum : ∑ k', (e' k' : K) * W.w k' = (σ ⟨W.w i, W.basis_mem i⟩ : K) - W.w i := by
      rw [hδ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hei : e i = 0 := he i (lt_irrefl i)
      simp only [e', if_pos rfl, hei, ZeroMemClass.coe_zero, zero_mul, zero_add]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun k' hk' => ?_
      rw [if_neg (Finset.ne_of_mem_erase hk')]
    have h1 := W.orth e' k
    rw [hsum] at h1
    have hek : e' k = e k := if_neg (ne_of_lt hk)
    rw [hek] at h1
    refine h1.trans ?_
    have := IsUltrametricDist.norm_add_le_max (σ ⟨W.w i, W.basis_mem i⟩ : K) (-W.w i)
    rw [← sub_eq_add_neg, norm_neg, hσ.iso] at this
    exact this.trans (max_le (W.norm_basis_le_one i) (W.norm_basis_le_one i))
  · rw [he k hk]; simp

end OrthonormalFlagBasis

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
