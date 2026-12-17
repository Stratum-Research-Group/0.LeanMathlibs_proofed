import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite
open Polynomial

theorem isIntegral_of_coe_subset {S S' K : Type*} [CommRing S] [CommRing S'] [Field K] [Algebra S K] [Algebra S' K]
    {U : Subalgebra S K} {V : Subalgebra S' K} (h : (U : Set K) ⊆ V) {x : K} (hx : IsIntegral U x) :
    IsIntegral V x := by
  let ι : U →+* V :=
    { toFun := fun u => ⟨u, h u.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq ι (RingHom.id K) (by ext u; rfl) hx

theorem isIntegral_of_monic_of_eval_eq_zero {R K : Type*} [CommRing R] [Field K] [Algebra R K] {g : K[X]} (hg : g.Monic)
    (hc : ∀ i, IsIntegral R (g.coeff i)) {y : K} (hy : g.eval y = 0) : IsIntegral R y := by
  let C := integralClosure R K
  have hl : g ∈ lifts (algebraMap C K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨g.coeff i, hc i⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hl hg
  have : IsIntegral C y := ⟨q, hqm, by rw [eval₂_eq_eval_map, hq, hy]⟩
  exact isIntegral_trans y this

theorem isIntegral_pow_mul_of_le {R K : Type*} [CommRing R] [Field K] [Algebra R K] {r a : K}
    (hr : IsIntegral R r) {m m' : ℕ} (h : m ≤ m') (ha : IsIntegral R (r ^ m * a)) :
    IsIntegral R (r ^ m' * a) := by
  have : r ^ m' * a = r ^ (m' - m) * (r ^ m * a) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  rw [this]
  exact (hr.pow _).mul ha

theorem exists_isIntegral_pow_mul_of_isIntegral {R S K : Type*} [CommRing R] [CommRing S] [Field K] [Algebra R K] [Algebra S K]
    (U : Subalgebra S K) {r : K} (hr : IsIntegral R r)
    (hU : ∀ a ∈ U, ∃ m : ℕ, IsIntegral R (r ^ m * a)) {x : K} (hx : IsIntegral U x) :
    ∃ M : ℕ, IsIntegral R (r ^ M * x) := by
  classical
  obtain ⟨f, hf, hfx⟩ := hx
  choose mi hmi using fun i => hU _ (f.coeff i).2
  set n := f.natDegree
  set m := ∑ i ∈ Finset.range (n + 1), mi i
  have hle : ∀ i ≤ n, mi i ≤ m := fun i hi =>
    Finset.single_le_sum (f := mi) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  let φ : U →+* K := algebraMap U K
  let g := (f.map φ).scaleRoots (r ^ m)
  have hdeg : (f.map φ).natDegree = n := hf.natDegree_map φ
  refine ⟨m, isIntegral_of_monic_of_eval_eq_zero (g := g) ((monic_scaleRoots_iff _).2 (hf.map φ)) (fun i => ?_) ?_⟩
  · rw [coeff_scaleRoots, hdeg, coeff_map]
    rcases lt_trichotomy i n with hi | rfl | hi
    · obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega⟩
      rw [hj, show φ (f.coeff i) * (r ^ m) ^ (j + 1) = (r ^ m * φ (f.coeff i)) * (r ^ m) ^ j by ring]
      have h1 : IsIntegral R (r ^ m * φ (f.coeff i)) := isIntegral_pow_mul_of_le hr (hle i hi.le) (hmi i)
      exact (h1.mul ((hr.pow m).pow j))
    · rw [Nat.sub_self, pow_zero, mul_one]
      have : f.coeff f.natDegree = 1 := hf
      rw [this, map_one]; exact isIntegral_one
    · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero, zero_mul]; exact isIntegral_zero
  · have := scaleRoots_eval₂_mul (p := f.map φ) (RingHom.id K) x (r ^ m)
    simp only [RingHom.id_apply, eval₂_id] at this
    rw [this, eval_map, hfx, mul_zero]

theorem exists_finset_span_of_span_eq_top {k K : Type*} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) (N : Set K)
    (S : Set A) (hS : Ideal.span S = ⊤)
    (hloc : ∀ s ∈ S, ∃ T : Finset K, (T : Set K) ⊆ N ∧
      ∀ x ∈ N, ∃ m : ℕ, (s : K) ^ m * x ∈ Submodule.span A (T : Set K)) :
    ∃ T : Finset K, (T : Set K) ⊆ N ∧ ∀ x ∈ N, x ∈ Submodule.span A (T : Set K) := by
  classical
  obtain ⟨S0, hS0, h1⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hS)
  choose! T hTN hT using hloc
  refine ⟨S0.biUnion T, ?_, fun x hx => ?_⟩
  · intro y hy
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hy
    obtain ⟨s, hs, hy⟩ := hy
    exact hTN s (hS0 hs) hy
  choose! mx hmx using fun s hs => hT s hs x hx
  set m := ∑ s ∈ S0, mx s
  set W := Submodule.span A (↑(S0.biUnion T) : Set K)
  let I : Ideal A := W.comap (LinearMap.toSpanSingleton A K x)
  have hsub : ∀ s ∈ S0, s ^ m ∈ I := by
    intro s hs
    have hle : mx s ≤ m := Finset.single_le_sum (f := mx) (fun _ _ => Nat.zero_le _) hs
    have h2 : (s : K) ^ (mx s) * x ∈ W := Submodule.span_mono (by
      intro y hy
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
      exact ⟨s, hs, hy⟩) (hmx s (hS0 hs))
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
    have : (s ^ m) • x = (s ^ (m - mx s)) • ((s : K) ^ (mx s) * x) := by
      show ((s ^ m : A) : K) * x = ((s ^ (m - mx s) : A) : K) * ((s : K) ^ (mx s) * x)
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [this]
    exact W.smul_mem _ h2
  have hS0top : Ideal.span (S0 : Set A) = ⊤ := (Ideal.eq_top_iff_one _).2 h1
  have hI : I = ⊤ := by
    rw [eq_top_iff, ← Ideal.span_pow_eq_top _ hS0top m, Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact hsub s hs
  have : (1 : A) ∈ I := hI ▸ Submodule.mem_top
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, one_smul] at this
  exact this

theorem exists_finset_integral_span_of_charZero {P K : Type*} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [IsNoetherianRing P] [Field K] [CharZero K] [Algebra P K] [FaithfulSMul P K]
    (Z : Finset K) (hZ : ∀ z ∈ Z, IsIntegral P z)
    (hfr : ∀ x : K, ∃ a ∈ Algebra.adjoin P (Z : Set K), ∃ b ∈ Algebra.adjoin P (Z : Set K),
      x = a / b) :
    ∃ G : Finset K, (∀ g ∈ G, IsIntegral P g) ∧
      ∀ x : K, IsIntegral P x → x ∈ Submodule.span P (G : Set K) := by
  classical
  let _ : Algebra (FractionRing P) K := FractionRing.liftAlgebra P K
  have hE : IntermediateField.adjoin (FractionRing P) (Z : Set K) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨a, ha, b, hb, rfl⟩ := hfr x
    have hle : Algebra.adjoin P (Z : Set K) ≤
        ((IntermediateField.adjoin (FractionRing P) (Z : Set K)).toSubalgebra.restrictScalars P) :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin _ _)
    exact div_mem (hle ha) (hle hb)
  have : FiniteDimensional (FractionRing P) K := by
    have : FiniteDimensional (FractionRing P) (IntermediateField.adjoin (FractionRing P) (Z : Set K)) :=
      IntermediateField.finiteDimensional_adjoin (fun z hz => (hZ z hz).tower_top)
    rw [hE] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have : CharZero (FractionRing P) :=
    RingHom.charZero (algebraMap (FractionRing P) K)
  have : Algebra.IsSeparable (FractionRing P) K := inferInstance
  have : Module.Finite P (integralClosure P K) :=
    IsIntegralClosure.finite P (FractionRing P) K (integralClosure P K)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := P) (M := integralClosure P K)
  let φ : integralClosure P K →ₗ[P] K := (integralClosure P K).val.toLinearMap
  refine ⟨S.image φ, fun g hg => ?_, fun x hx => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hg
    exact c.2
  let c : integralClosure P K := ⟨x, hx⟩
  have hc : c ∈ Submodule.span P (S : Set (integralClosure P K)) := hS ▸ trivial
  have h2 := Submodule.mem_map_of_mem (f := φ) hc
  rw [Submodule.map_span] at h2
  rw [Finset.coe_image]
  exact h2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite
