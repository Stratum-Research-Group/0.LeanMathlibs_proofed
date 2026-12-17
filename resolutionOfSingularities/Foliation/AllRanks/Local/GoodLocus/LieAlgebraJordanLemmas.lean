import Mathlib
import Foliation.AllRanks.Local.IndEtale.StandardFacts

universe u v

namespace Foliation.AllRanks.Local.GoodLocus

attribute [local instance] LieRing.ofAssociativeRing

section Eigen

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

theorem exists_eigenvector_of_genEigenvector {φ : Module.End K W} {μ : K} : ∀ (k : ℕ) (v : W), v ≠ 0 →
    ((φ - μ • (1 : Module.End K W)) ^ k) v = 0 → ∃ w, w ≠ 0 ∧ φ w = μ • w
  | 0, v, hv, h => by simp at h; exact absurd h hv
  | k+1, v, hv, h => by
    by_cases hu : (φ - μ • (1 : Module.End K W)) v = 0
    · refine ⟨v, hv, ?_⟩
      have : φ v - μ • v = 0 := by simpa using hu
      exact sub_eq_zero.mp this
    · refine exists_eigenvector_of_genEigenvector k _ hu ?_
      rw [← Module.End.mul_apply, ← pow_succ]; exact h

theorem isNilpotent_of_forall_exists_pow_apply_eq_zero [FiniteDimensional K W] {φ : Module.End K W}
    (h : ∀ w, ∃ n, (φ ^ n) w = 0) : IsNilpotent φ :=
  ((LinearMap.charpoly_nilpotent_tfae φ).out 3 1).mp h

theorem endomorphism_pow_apply_eq_zero_of_le {φ : Module.End K W} {v : W} {n m : ℕ} (h : (φ ^ n) v = 0) (hnm : n ≤ m) :
    (φ ^ m) v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [add_comm, pow_add, Module.End.mul_apply, h, map_zero]

theorem forall_exists_pow_apply_eq_zero_of_iSup {ι : Type*} {φ : Module.End K W} {p : ι → Submodule K W} (htop : ⨆ i, p i = ⊤)
    (h : ∀ i, ∀ v ∈ p i, ∃ n, (φ ^ n) v = 0) : ∀ v, ∃ n, (φ ^ n) v = 0 := by
  intro v
  have hv : v ∈ ⨆ i, p i := by rw [htop]; trivial
  refine Submodule.iSup_induction p (motive := fun v => ∃ n, (φ ^ n) v = 0) hv (fun i x hx => h i x hx)
    ⟨0, by simp⟩ ?_
  rintro x y ⟨n, hn⟩ ⟨m, hm⟩
  exact ⟨n + m, by rw [map_add, endomorphism_pow_apply_eq_zero_of_le hn (by omega), endomorphism_pow_apply_eq_zero_of_le hm (by omega),
    add_zero]⟩

theorem isNilpotent_of_no_nonzero_eigenvalue [IsAlgClosed K] [FiniteDimensional K W] (φ : Module.End K W)
    (h : ∀ μ : K, μ ≠ 0 → ∀ w, φ w = μ • w → w = 0) : IsNilpotent φ := by
  apply isNilpotent_of_forall_exists_pow_apply_eq_zero
  refine forall_exists_pow_apply_eq_zero_of_iSup (Module.End.iSup_maxGenEigenspace_eq_top φ) ?_
  intro μ v hv
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace φ μ v).mp hv
  by_cases hμ : μ = 0
  · subst hμ; exact ⟨k, by simpa using hk⟩
  · by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]⟩
    · obtain ⟨w, hw0, hw⟩ := exists_eigenvector_of_genEigenvector k v hv0 hk
      exact absurd (h μ hμ w hw) hw0

theorem sub_smul_one_pow_mul_of_commutator_eq_smul {X Y : Module.End K W} {c : K} (h : X * Y - Y * X = c • Y) (l : K) :
    ∀ k : ℕ, (X - (l + c) • (1 : Module.End K W)) ^ k * Y = Y * (X - l • (1 : Module.End K W)) ^ k
  | 0 => by simp
  | k+1 => by
    have h1 : (X - (l + c) • (1 : Module.End K W)) * Y = Y * (X - l • (1 : Module.End K W)) := by
      have h' : X * Y = c • Y + Y * X := sub_eq_iff_eq_add.mp h
      rw [sub_mul, mul_sub, h', smul_mul_assoc, one_mul, mul_smul_comm, mul_one, add_smul]; abel
    rw [pow_succ, mul_assoc, h1, ← mul_assoc, sub_smul_one_pow_mul_of_commutator_eq_smul h l k, mul_assoc, ← pow_succ]

theorem mem_maxGenEigenspace_add_of_commutator_eq_smul {X Y : Module.End K W} {c : K} (h : X * Y - Y * X = c • Y) {l : K} {v : W}
    (hv : v ∈ X.maxGenEigenspace l) : Y v ∈ X.maxGenEigenspace (l + c) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  rw [← Module.End.mul_apply, sub_smul_one_pow_mul_of_commutator_eq_smul h l k, Module.End.mul_apply, hk, map_zero]

theorem pow_mem_maxGenEigenspace_add_of_commutator_eq_smul {X Y : Module.End K W} {c : K} (h : X * Y - Y * X = c • Y) {l : K} {v : W}
    (hv : v ∈ X.maxGenEigenspace l) : ∀ N : ℕ, (Y ^ N) v ∈ X.maxGenEigenspace (l + N * c)
  | 0 => by simpa using hv
  | N+1 => by
    rw [pow_succ', Module.End.mul_apply]
    have := mem_maxGenEigenspace_add_of_commutator_eq_smul h (pow_mem_maxGenEigenspace_add_of_commutator_eq_smul h hv N)
    convert this using 2; push_cast; ring

theorem isNilpotent_of_lie_eq_smul [IsAlgClosed K] [CharZero K] [FiniteDimensional K W] {X Y : Module.End K W}
    {c : K} (hc : c ≠ 0) (h : X * Y - Y * X = c • Y) : IsNilpotent Y := by
  apply isNilpotent_of_forall_exists_pow_apply_eq_zero
  refine forall_exists_pow_apply_eq_zero_of_iSup (Module.End.iSup_maxGenEigenspace_eq_top X) ?_
  intro l v hv
  haveI := (Module.End.independent_maxGenEigenspace X).fintypeNeBotOfFiniteDimensional
  have hfin : {μ : K | X.maxGenEigenspace μ ≠ ⊥}.Finite :=
    Set.finite_coe_iff.mp (by exact Finite.of_fintype {μ // X.maxGenEigenspace μ ≠ ⊥})
  have hex : ∃ N : ℕ, X.maxGenEigenspace (l + N * c) = ⊥ := by
    by_contra hcon
    push Not at hcon
    refine Set.infinite_of_injective_forall_mem (f := fun N : ℕ => l + N * c) ?_ hcon hfin
    intro a b hab
    simp only [add_right_inj] at hab
    exact_mod_cast mul_right_cancel₀ hc hab
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, ?_⟩
  have := pow_mem_maxGenEigenspace_add_of_commutator_eq_smul h hv N
  rw [hN] at this
  exact (Submodule.mem_bot K).mp this

end Eigen

theorem commute_of_lieSubalgebra_without_nilpotents : IndEtale.LieSubalgebraWithoutNilpotentsIsAbelian.{u,v} := by
  intro K _ _ _ V _ _ _ g hcl hnil
  let L : LieSubalgebra K (Module.End K V) :=
    { g with lie_mem' := fun {x y} hx hy => by rw [Ring.lie_def]; exact hcl x hx y hy }
  have hnilL : ∀ x : L, IsNilpotent (LieAlgebra.ad K L x) := by
    intro x
    apply isNilpotent_of_no_nonzero_eigenvalue
    intro μ hμ y hy
    have h1 : (x : Module.End K V) * y - y * x = μ • (y : Module.End K V) := by
      have := congrArg (fun z : L => (z : Module.End K V)) hy
      simpa [LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, Ring.lie_def] using this
    have hY := isNilpotent_of_lie_eq_smul hμ h1
    exact Subtype.ext (hnil (y : Module.End K V) y.2 hY)
  haveI : LieRing.IsNilpotent L := (LieAlgebra.isNilpotent_iff_forall (R := K)).mpr hnilL
  intro x hx y hy
  let z : L := ⁅(⟨x, hx⟩ : L), ⟨y, hy⟩⁆
  have hz : (z : Module.End K V) = x * y - y * x := by
    simp [z, LieSubalgebra.coe_bracket, Ring.lie_def]
  have hte : LieModule.toEnd K L V z = (z : Module.End K V) := by ext v; rfl
  have hzn : IsNilpotent (z : Module.End K V) := by
    apply isNilpotent_of_forall_exists_pow_apply_eq_zero
    have htop := LieModule.iSup_genWeightSpace_eq_top K L V
    have htop' : ⨆ χ : L → K, (LieModule.genWeightSpace V χ : Submodule K V) = ⊤ := by
      rw [← LieSubmodule.iSup_toSubmodule, htop, LieSubmodule.top_toSubmodule]
    refine forall_exists_pow_apply_eq_zero_of_iSup htop' ?_
    intro χ v hv
    by_cases hχ : LieModule.genWeightSpace V χ = ⊥
    · have hv0 : v = 0 := by
        rw [hχ] at hv
        exact (LieSubmodule.mem_bot v).mp hv
      exact ⟨0, by simp [hv0]⟩
    · obtain ⟨k, hk⟩ := LieModule.exists_genWeightSpace_le_ker_of_isNoetherian V χ z
      have h0 : χ z = 0 := LieModule.LinearWeights.map_lie χ hχ _ _
      refine ⟨k, ?_⟩
      have := hk hv
      rw [LinearMap.mem_ker, h0, map_zero, sub_zero, hte] at this
      exact this
  have hmem : x * y - y * x ∈ g := hcl x hx y hy
  rw [hz] at hzn
  exact sub_eq_zero.mp (hnil _ hmem hzn)

section Jordan

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem commute_of_mem_adjoin_singleton {A : Type*} [Ring A] [Algebra K A] {x y a : A} (ha : a ∈ Algebra.adjoin K {x})
    (h : Commute x y) : Commute a y := by
  have hle : Algebra.adjoin K {x} ≤ Subalgebra.centralizer K {y} := by
    apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact h.eq.symm
  have := hle ha
  rw [Subalgebra.mem_centralizer_iff] at this
  exact (this y rfl).symm

theorem isJordanParts_eq_adjoin_decomposition [PerfectField K] [FiniteDimensional K V] {x s n s0 n0 : Module.End K V}
    (hn0 : n0 ∈ Algebra.adjoin K {x}) (hs0 : s0 ∈ Algebra.adjoin K {x}) (hn0n : IsNilpotent n0)
    (hs0s : s0.IsSemisimple) (hx : x = n0 + s0) (h : IndEtale.IsJordanParts x s n) : s = s0 ∧ n = n0 := by
  obtain ⟨hsum, hss, hnn, hcomm⟩ := h
  have hsx : Commute s x := by rw [← hsum]; exact (Commute.refl s).add_right hcomm
  have hnx : Commute n x := by rw [← hsum]; exact hcomm.symm.add_right (Commute.refl n)
  have hs_s0 : Commute s0 s := commute_of_mem_adjoin_singleton hs0 hsx.symm
  have hn_n0 : Commute n0 n := commute_of_mem_adjoin_singleton hn0 hnx.symm
  have heq : s - s0 = n0 - n := by
    rw [sub_eq_sub_iff_add_eq_add]; exact hsum.trans hx
  have hss' : (s - s0).IsSemisimple := Module.End.IsSemisimple.sub_of_commute hs_s0.symm hss hs0s
  have hnn' : IsNilpotent (s - s0) := by rw [heq]; exact Commute.isNilpotent_sub hn_n0 hn0n hnn
  have hs : s = s0 := sub_eq_zero.mp (Module.End.eq_zero_of_isNilpotent_isSemisimple hnn' hss')
  refine ⟨hs, ?_⟩
  have h2 : s + n = s + n0 := by rw [hsum, hx, hs, add_comm]
  exact add_left_cancel h2

theorem isJordanParts_unique [PerfectField K] [FiniteDimensional K V] {x s n s' n' : Module.End K V}
    (h : IndEtale.IsJordanParts x s n) (h' : IndEtale.IsJordanParts x s' n') : s = s' ∧ n = n' := by
  obtain ⟨n0, hn0, s0, hs0, hn0n, hs0s, hx⟩ := Module.End.exists_isNilpotent_isSemisimple (f := x)
  obtain ⟨e1, e2⟩ := isJordanParts_eq_adjoin_decomposition hn0 hs0 hn0n hs0s hx h
  obtain ⟨e1', e2'⟩ := isJordanParts_eq_adjoin_decomposition hn0 hs0 hn0n hs0s hx h'
  exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩

theorem isJordanParts_mem_adjoin [PerfectField K] [FiniteDimensional K V] {x s n : Module.End K V}
    (h : IndEtale.IsJordanParts x s n) : s ∈ Algebra.adjoin K {x} ∧ n ∈ Algebra.adjoin K {x} := by
  obtain ⟨n0, hn0, s0, hs0, hn0n, hs0s, hx⟩ := Module.End.exists_isNilpotent_isSemisimple (f := x)
  obtain ⟨e1, e2⟩ := isJordanParts_eq_adjoin_decomposition hn0 hs0 hn0n hs0s hx h
  exact ⟨e1 ▸ hs0, e2 ▸ hn0⟩

end Jordan

theorem jordanParts_linear_commute_of_commuting_family : IndEtale.JordanPartsLinearOnCommutingFamily.{u,v} := by
  intro K _ _ _ V _ _ _ W js jn hW hJ
  have adj : ∀ x ∈ W, js x ∈ Algebra.adjoin K {x} ∧ jn x ∈ Algebra.adjoin K {x} :=
    fun x hx => isJordanParts_mem_adjoin (hJ x hx)
  have comm : ∀ x ∈ W, ∀ y ∈ W, Commute (js x) (js y) ∧ Commute (js x) (jn y) ∧ Commute (jn x) (jn y) ∧
      Commute (jn x) (js y) := by
    intro x hx y hy
    have hxy := hW x hx y hy
    have a1 : Commute (js x) y := commute_of_mem_adjoin_singleton (adj x hx).1 hxy
    have a2 : Commute (jn x) y := commute_of_mem_adjoin_singleton (adj x hx).2 hxy
    refine ⟨(commute_of_mem_adjoin_singleton (adj y hy).1 a1.symm).symm, (commute_of_mem_adjoin_singleton (adj y hy).2 a1.symm).symm,
      (commute_of_mem_adjoin_singleton (adj y hy).2 a2.symm).symm, (commute_of_mem_adjoin_singleton (adj y hy).1 a2.symm).symm⟩
  refine ⟨fun x hx y hy a b => ?_, fun x hx y hy => ⟨(comm x hx y hy).1, (comm x hx y hy).2.1,
    (comm x hx y hy).2.2.1⟩⟩
  have hz : a • x + b • y ∈ W := W.add_mem (W.smul_mem a hx) (W.smul_mem b hy)
  obtain ⟨hsx, hssx, hnx, hcx⟩ := hJ x hx
  obtain ⟨hsy, hssy, hny, hcy⟩ := hJ y hy
  obtain ⟨c1, c2, c3, c4⟩ := comm x hx y hy
  have hJ' : IndEtale.IsJordanParts (a • x + b • y) (a • js x + b • js y) (a • jn x + b • jn y) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · conv_rhs => rw [← hsx, ← hsy]
      simp only [smul_add]; abel
    · exact Module.End.IsSemisimple.add_of_commute ((c1.smul_left a).smul_right b)
        (Module.End.IsSemisimple_smul a hssx) (Module.End.IsSemisimple_smul b hssy)
    · exact Commute.isNilpotent_add ((c3.smul_left a).smul_right b) (hnx.smul a) (hny.smul b)
    · refine Commute.add_left (Commute.add_right ?_ ?_) (Commute.add_right ?_ ?_)
      · exact (hcx.smul_left a).smul_right a
      · exact (c2.smul_left a).smul_right b
      · exact (c4.symm.smul_left b).smul_right a
      · exact (hcy.smul_left b).smul_right b
  exact isJordanParts_unique (hJ _ hz) hJ'

end Foliation.AllRanks.Local.GoodLocus
