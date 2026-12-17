import Mathlib
import Foliation.CodimOne.ClosedForms.TorusAndWeightStatements
import Foliation.CodimOne.ClosedForms.MaximalIdealPowersAndLimits

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.ClosedForms

variable {K : Type u} [Field K] {σ : Type v}

theorem aeval_apply_mem_of_stable {M : Type*} [AddCommGroup M] [Module K M] (W : Submodule K M) (T : Module.End K M)
    (hT : ∀ f ∈ W, T f ∈ W) (p : Polynomial K) : ∀ f ∈ W, Polynomial.aeval T p f ∈ W := by
  induction p using Polynomial.induction_on with
  | C a => intro f hf; rw [Polynomial.aeval_C, Module.algebraMap_end_apply]; exact W.smul_mem a hf
  | add p q hp hq => intro f hf; rw [map_add, LinearMap.add_apply]; exact W.add_mem (hp f hf) (hq f hf)
  | monomial n a ih =>
    intro f hf
    rw [aeval_C_mul_X_pow_succ, Module.End.mul_apply]
    exact ih _ (hT f hf)

theorem aeval_apply_of_apply_eq_smul {M : Type*} [AddCommGroup M] [Module K M] (T : Module.End K M) (w : K) (v : M)
    (hv : T v = w • v) (p : Polynomial K) : Polynomial.aeval T p v = p.eval w • v := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C, Module.algebraMap_end_apply, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a ih =>
    rw [aeval_C_mul_X_pow_succ, Module.End.mul_apply, hv, map_smul, ih, smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_C]
    ring

theorem mk_aeval_eq_aeval_of_inducesOnQuotient {P : Submodule (MvPowerSeries σ K) (MvPowerSeries σ K)} (T : Module.End K (MvPowerSeries σ K))
    (τ : Module.End K (MvPowerSeries σ K ⧸ P)) (h : InducesOnQuotient K σ P T τ) (p : Polynomial K) :
    ∀ f : MvPowerSeries σ K, (Submodule.Quotient.mk (Polynomial.aeval T p f) : MvPowerSeries σ K ⧸ P) =
      Polynomial.aeval τ p (Submodule.Quotient.mk f) := by
  induction p using Polynomial.induction_on with
  | C a => intro f; rw [Polynomial.aeval_C, Polynomial.aeval_C, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, Submodule.Quotient.mk_smul]
  | add p q hp hq => intro f; rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Submodule.Quotient.mk_add, hp, hq]
  | monomial n a ih =>
    intro f
    rw [aeval_C_mul_X_pow_succ, aeval_C_mul_X_pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h f]

theorem apply_mem_of_inducesOnQuotient {P : Submodule (MvPowerSeries σ K) (MvPowerSeries σ K)} (T : MvPowerSeries σ K → MvPowerSeries σ K)
    (τ : Module.End K (MvPowerSeries σ K ⧸ P)) (h : InducesOnQuotient K σ P T τ) : ∀ f ∈ P, T f ∈ P := by
  intro f hf
  rw [← Submodule.Quotient.mk_eq_zero] at hf ⊢
  rw [← h f, hf, map_zero]

theorem scalar_smul_mem_ideal (I : Ideal (MvPowerSeries σ K)) (c : K) {f : MvPowerSeries σ K} (hf : f ∈ I) : c • f ∈ I :=
  Submodule.smul_of_tower_mem I c hf

theorem exists_eigenprojector_mod_maximalIdeal_pow [Fintype σ] (n : ℕ) (T : Module.End K (MvPowerSeries σ K))
    (τ : Module.End K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n))
    (hτ : InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) T τ) (hss : τ.IsSemisimple) (w : K) :
    ∃ p : Polynomial K, p.eval w = 1 ∧ ∀ f, T (Polynomial.aeval T p f) - w • Polynomial.aeval T p f ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n := by
  haveI := finiteDimensional_quotient_maximalIdeal_pow (K := K) (σ := σ) n
  set q := minpoly K τ
  have hq0 : q ≠ 0 := minpoly.ne_zero_of_finite K τ
  obtain ⟨r, hqr, hr⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 w
  have hrw : r.eval w ≠ 0 := fun h => hr (Polynomial.dvd_iff_isRoot.2 h)
  refine ⟨Polynomial.C (r.eval w)⁻¹ * r, by rw [Polynomial.eval_mul, Polynomial.eval_C, inv_mul_cancel₀ hrw],
    fun f => ?_⟩
  set v := Polynomial.aeval τ (Polynomial.C (r.eval w)⁻¹ * r) (Submodule.Quotient.mk f)
  have hv : v ∈ τ.maxGenEigenspace w := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨Polynomial.rootMultiplicity w q, ?_⟩
    have h1 : (τ - w • 1) ^ Polynomial.rootMultiplicity w q =
        Polynomial.aeval τ ((Polynomial.X - Polynomial.C w) ^ Polynomial.rootMultiplicity w q) := by
      rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [h1, ← Module.End.mul_apply, ← map_mul, mul_left_comm, ← hqr, map_mul, minpoly.aeval, MulZeroClass.mul_zero,
      LinearMap.zero_apply]
  rw [(hss.isFinitelySemisimple).maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at hv
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ← hτ,
    mk_aeval_eq_aeval_of_inducesOnQuotient T τ hτ, hv, sub_self]

theorem aeval_apply_eigenvector_mod_maximalIdeal_pow (n : ℕ) (T : Module.End K (MvPowerSeries σ K))
    (τ : Module.End K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n))
    (hτ : InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) T τ) (w : K) (u : MvPowerSeries σ K)
    (hu : T u - w • u ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) (p : Polynomial K) :
    Polynomial.aeval T p u - p.eval w • u ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n := by
  rw [← Submodule.Quotient.mk_eq_zero] at hu ⊢
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at hu ⊢
  rw [mk_aeval_eq_aeval_of_inducesOnQuotient T τ hτ, aeval_apply_of_apply_eq_smul τ w _ (by rw [hτ, hu]) p]

variable {ι : Type w}

theorem exists_jointEigenvector_mod_pow_succ [Fintype σ] [Fintype ι] (T : ι → Module.End K (MvPowerSeries σ K))
    (hτ : ∀ j n, ∃ τ : Module.End K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n),
      InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) (T j) τ ∧ τ.IsSemisimple)
    (hcomm : ∀ i j, Commute (T i) (T j)) (J : Submodule K (MvPowerSeries σ K)) (hJ : ∀ j, ∀ f ∈ J, T j f ∈ J)
    (w : ι → K) (n : ℕ) (u : MvPowerSeries σ K) (huJ : u ∈ J)
    (hu : ∀ j, T j u - w j • u ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) :
    ∃ u' ∈ J, u' - u ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n ∧
      ∀ j, T j u' - w j • u' ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ (n + 1) := by
  classical
  have hpres : ∀ j N, ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N,
      T j f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
    intro j N
    obtain ⟨τ, hind, -⟩ := hτ j N
    exact apply_mem_of_inducesOnQuotient _ τ hind
  have key : ∀ F : Finset ι, ∃ u' ∈ J, u' - u ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n ∧
      (∀ j, T j u' - w j • u' ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) ∧
      ∀ j ∈ F, T j u' - w j • u' ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ (n + 1) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨u, huJ, by rw [sub_self]; exact zero_mem _, hu, by simp⟩
    | insert j F hjF ih =>
      obtain ⟨u', hu'J, hu'u, hu'n, hu'F⟩ := ih
      obtain ⟨τ, hind, hss⟩ := hτ j (n + 1)
      obtain ⟨p, hp1, hp⟩ := exists_eigenprojector_mod_maximalIdeal_pow (n + 1) (T j) τ hind hss (w j)
      have hcom : ∀ k f, T k (Polynomial.aeval (T j) p f) = Polynomial.aeval (T j) p (T k f) := by
        intro k f
        have hc : Commute (T k) (Polynomial.aeval (T j) p) :=
          Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton K _) (hcomm k j)
        rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply]
      have hgen : ∀ k N f, T k f - w k • f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N →
          T k (Polynomial.aeval (T j) p f) - w k • Polynomial.aeval (T j) p f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
        intro k N f hf
        rw [hcom, ← map_smul, ← map_sub]
        exact aeval_apply_mem_of_stable ((IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N).restrictScalars K) (T j)
          (hpres j N) p _ hf
      refine ⟨Polynomial.aeval (T j) p u', aeval_apply_mem_of_stable J (T j) (hJ j) p u' hu'J, ?_, fun k => hgen k n u' (hu'n k), ?_⟩
      · obtain ⟨τn, hindn, -⟩ := hτ j n
        have h1 := aeval_apply_eigenvector_mod_maximalIdeal_pow n (T j) τn hindn (w j) u' (hu'n j) p
        rw [hp1, one_smul] at h1
        have : Polynomial.aeval (T j) p u' - u = (Polynomial.aeval (T j) p u' - u') + (u' - u) := by abel
        rw [this]; exact add_mem h1 hu'u
      · intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact hp u'
        · exact hgen k (n + 1) u' (hu'F k hk)
  obtain ⟨u', h1, h2, -, h4⟩ := key Finset.univ
  exact ⟨u', h1, h2, fun j => h4 j (Finset.mem_univ j)⟩

theorem exists_jointEigenvector_of_mod_sq [Fintype σ] [Fintype ι] (T : ι → Module.End K (MvPowerSeries σ K))
    (hτ : ∀ j n, ∃ τ : Module.End K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n),
      InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) (T j) τ ∧ τ.IsSemisimple)
    (hcomm : ∀ i j, Commute (T i) (T j)) (J : Submodule K (MvPowerSeries σ K)) (hJ : ∀ j, ∀ f ∈ J, T j f ∈ J)
    (hJc : ∀ z : MvPowerSeries σ K, (∀ k, ∃ y ∈ J, z - y ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ k) → z ∈ J)
    (w : ι → K) (u : MvPowerSeries σ K) (huJ : u ∈ J)
    (hu : ∀ j, T j u - w j • u ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2) :
    ∃ z ∈ J, z - u ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 ∧ ∀ j, T j z = w j • z := by
  classical
  set m := IsLocalRing.maximalIdeal (MvPowerSeries σ K)
  have hpres : ∀ j N, ∀ f ∈ m ^ N, T j f ∈ m ^ N := by
    intro j N
    obtain ⟨τ, hind, -⟩ := hτ j N
    exact apply_mem_of_inducesOnQuotient _ τ hind
  let stepF : ℕ → MvPowerSeries σ K → MvPowerSeries σ K := fun n x =>
    if h : x ∈ J ∧ ∀ j, T j x - w j • x ∈ m ^ n then Classical.choose (exists_jointEigenvector_mod_pow_succ T hτ hcomm J hJ w n x h.1 h.2) else x
  have hF : ∀ n x, x ∈ J → (∀ j, T j x - w j • x ∈ m ^ n) →
      stepF n x ∈ J ∧ stepF n x - x ∈ m ^ n ∧ ∀ j, T j (stepF n x) - w j • stepF n x ∈ m ^ (n + 1) := by
    intro n x hx hxe
    have hh : x ∈ J ∧ ∀ j, T j x - w j • x ∈ m ^ n := ⟨hx, hxe⟩
    have e : stepF n x = Classical.choose (exists_jointEigenvector_mod_pow_succ T hτ hcomm J hJ w n x hh.1 hh.2) := dif_pos hh
    rw [e]
    exact Classical.choose_spec (exists_jointEigenvector_mod_pow_succ T hτ hcomm J hJ w n x hh.1 hh.2)
  let seq : ℕ → MvPowerSeries σ K := fun k => Nat.rec u (fun k x => stepF (k + 2) x) k
  have hseq_succ : ∀ k, seq (k + 1) = stepF (k + 2) (seq k) := fun k => rfl
  have hseq0 : seq 0 = u := rfl
  have hP : ∀ k, seq k ∈ J ∧ ∀ j, T j (seq k) - w j • seq k ∈ m ^ (k + 2) := by
    intro k
    induction k with
    | zero => exact ⟨huJ, hu⟩
    | succ k ih =>
      rw [hseq_succ]
      obtain ⟨a, -, c⟩ := hF _ _ ih.1 ih.2
      exact ⟨a, c⟩
  have hdiff : ∀ k, seq (k + 1) - seq k ∈ m ^ (k + 2) := fun k => by
    rw [hseq_succ]; exact (hF _ _ (hP k).1 (hP k).2).2.1
  obtain ⟨z, hz⟩ := exists_limit_of_sub_mem_maximalIdeal_pow seq (fun k => Ideal.pow_le_pow_right (by omega) (hdiff k))
  refine ⟨z, hJc z (fun k => ⟨seq k, (hP k).1, hz k⟩), ?_, ?_⟩
  · have : z - u = (z - seq 2) + (seq 2 - seq 1) + (seq 1 - seq 0) := by
      rw [hseq0]; abel
    rw [this]
    refine add_mem (add_mem (hz 2) (Ideal.pow_le_pow_right (by omega) (hdiff 1))) (hdiff 0)
  · intro j
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_mem_maximalIdeal_pow
    intro k
    have : T j z - w j • z = (T j (z - seq k) - w j • (z - seq k)) + (T j (seq k) - w j • seq k) := by
      rw [map_sub, smul_sub]; abel
    rw [this]
    exact add_mem (sub_mem (hpres j k _ (hz k)) (scalar_smul_mem_ideal _ _ (hz k)))
      (Ideal.pow_le_pow_right (by omega) ((hP k).2 j))

end Foliation.CodimOne.ClosedForms
