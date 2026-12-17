import Mathlib

namespace Foliation.CodimOne.Local

open Polynomial

variable {k Ω : Type*} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {R : Subalgebra k Ω}

def normLeIdeal (hR1 : ∀ s : R, ‖(s : Ω)‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) : Ideal R where
  carrier := {s | ‖(s : Ω)‖ ≤ t}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp [ht]
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, norm_mul] at *
    calc ‖(c : Ω)‖ * ‖(x : Ω)‖ ≤ 1 * t := mul_le_mul (hR1 c) hx (norm_nonneg _) zero_le_one
      _ = t := one_mul t

theorem norm_le_of_mem_span (hR1 : ∀ s : R, ‖(s : Ω)‖ ≤ 1) {ι : Type*} (G : ι → R) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hG : ∀ i, ‖(G i : Ω)‖ ≤ ρ) : ∀ s ∈ Ideal.span (Set.range G), ‖(s : Ω)‖ ≤ ρ := by
  intro s hs
  have hle : Ideal.span (Set.range G) ≤ normLeIdeal hR1 ρ hρ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hG i)
  exact hle hs

theorem norm_le_of_mem_pow (hR1 : ∀ s : R, ‖(s : Ω)‖ ≤ 1) (m : Ideal R) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hm : ∀ s ∈ m, ‖(s : Ω)‖ ≤ ρ) : ∀ N : ℕ, ∀ s ∈ m ^ N, ‖(s : Ω)‖ ≤ ρ ^ N := by
  intro N
  induction N with
  | zero => intro s _; simpa using hR1 s
  | succ N ih =>
    intro s hs
    have hle : m ^ (N + 1) ≤ normLeIdeal hR1 (ρ ^ (N + 1)) (pow_nonneg hρ _) := by
      rw [pow_succ]
      refine Ideal.mul_le.2 fun a ha b hb => ?_
      show ‖((a * b : R) : Ω)‖ ≤ ρ ^ (N + 1)
      rw [Subalgebra.coe_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih a ha) (hm b hb) (norm_nonneg _) (pow_nonneg hρ _)
    exact hle hs

theorem derivation_mem_pow_of_mem_pow (D : Derivation k R R) (m : Ideal R) (hDm : ∀ s, D s ∈ m) :
    ∀ N : ℕ, ∀ s ∈ m ^ N, D s ∈ m ^ N := by
  intro N
  induction N with
  | zero => intro s _; simp
  | succ N ih =>
    intro s hs
    rw [pow_succ'] at hs
    refine Submodule.mul_induction_on hs (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_succ']; exact Ideal.mul_mem_mul ha (ih b hb)
      · rw [pow_succ]; exact Ideal.mul_mem_mul hb (hDm a)
    · rw [_root_.map_add]; exact Ideal.add_mem _ hx hy

theorem exists_finite_residue_combination_mod_pow {κ : Type*} [CommRing κ] (ι' : κ →+* R) (m : Ideal R)
    (hres : ∀ h : R, ∃ c : κ, h - ι' c ∈ m) {ι : Type} [Fintype ι] (G : ι → R) (hGm : ∀ i, G i ∈ m)
    (hG : m ≤ Ideal.span (Set.range G)) :
    ∀ N : ℕ, ∃ (J : Type) (_ : Fintype J) (φ : J → R), ∀ h : R, ∃ c : J → κ,
      h - ∑ j, ι' (c j) * φ j ∈ m ^ N := by
  intro N
  induction N with
  | zero => exact ⟨Empty, inferInstance, Empty.elim, fun h => ⟨Empty.elim, by simp⟩⟩
  | succ N ih =>
    obtain ⟨J, hJ, φ, hφ⟩ := ih
    refine ⟨Option (ι × J), inferInstance, fun o => o.elim 1 (fun x => G x.1 * φ x.2), fun h => ?_⟩
    obtain ⟨c0, hc0⟩ := hres h
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hG hc0)
    choose cc hcc using fun i => hφ (b i)
    refine ⟨fun o => o.elim c0 (fun x => cc x.1 x.2), ?_⟩
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Option.elim, mul_one]
    have hh : h = ι' c0 + ∑ i, b i * G i := by
      simp only [← smul_eq_mul, hb]; ring
    have e1 : (∑ i, ∑ j, ι' (cc i j) * (G i * φ j)) = ∑ i, ∑ j, G i * (ι' (cc i j) * φ j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : (∑ i, b i * G i) = ∑ i, G i * b i := Finset.sum_congr rfl fun i _ => mul_comm _ _
    have key : h - (ι' c0 + ∑ i, ∑ j, ι' (cc i j) * (G i * φ j)) =
        ∑ i, G i * (b i - ∑ j, ι' (cc i j) * φ j) := by
      rw [e1]; conv_lhs => rw [hh, e2]
      simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [key]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [pow_succ']
    exact Ideal.mul_mem_mul (hGm i) (hcc i)

theorem exists_derivation_iterate_norm_le {κ : Type*} [Field κ] (ι' : κ →+* R) (hκ1 : ∀ c : κ, c ≠ 0 → ‖(ι' c : Ω)‖ = 1)
    (m : Ideal R) (hres : ∀ h : R, ∃ c : κ, h - ι' c ∈ m) {ι : Type} [Fintype ι] (G : ι → R)
    (hGm : ∀ i, G i ∈ m) (hG : m ≤ Ideal.span (Set.range G))
    (D : Derivation k R R) (hDκ : ∀ c, D (ι' c) = 0) (hDm : ∀ s, D s ∈ m)
    (hstrict : ∀ s : R, s ≠ 0 → ‖(D s : Ω)‖ < ‖(s : Ω)‖) (N : ℕ) :
    ∃ a : ℕ, ∀ f : R, ∃ z ∈ m ^ N, ‖(((⇑D)^[a] f : R) : Ω)‖ ≤ ‖(z : Ω)‖ := by
  letI : Algebra κ R := ι'.toAlgebra
  have hsm : ∀ (c : κ) (r : R), c • r = ι' c * r := fun c r => Algebra.smul_def c r
  let Dκ : R →ₗ[κ] R :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c r => by
        simp only [RingHom.id_apply]
        rw [hsm, hsm, D.leibniz, hDκ, smul_zero, add_zero, smul_eq_mul] }
  have hDκa : ∀ r, Dκ r = D r := fun _ => rfl
  let I : Submodule κ R := (m ^ N).restrictScalars κ
  have hI : I ≤ I.comap Dκ := fun s hs => derivation_mem_pow_of_mem_pow D m hDm N s hs
  let A : (R ⧸ I) →ₗ[κ] (R ⧸ I) := I.mapQ I Dκ hI
  haveI : Module.Finite κ (R ⧸ I) := by
    obtain ⟨J, hJ, φ, hφ⟩ := exists_finite_residue_combination_mod_pow ι' m hres G hGm hG N
    classical
    refine ⟨⟨Finset.univ.image (fun j => I.mkQ (φ j)), eq_top_iff.2 fun x _ => ?_⟩⟩
    obtain ⟨h, rfl⟩ := I.mkQ_surjective x
    obtain ⟨cf, hcf⟩ := hφ h
    have h0 : I.mkQ (h - ∑ j, cf j • φ j) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem]
      simpa only [hsm] using hcf
    have h1 : I.mkQ h = ∑ j, cf j • I.mkQ (φ j) := by
      rw [_root_.map_sub, _root_.map_sum, sub_eq_zero] at h0
      simpa only [_root_.map_smul] using h0
    rw [h1]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (by simp))
  haveI : Module.Free κ (R ⧸ I) := Module.Free.of_divisionRing κ _
  have hCH := LinearMap.aeval_self_charpoly A
  have hpow : ∀ (n : ℕ) (f : R), I.mkQ ((Dκ ^ n) f) = (A ^ n) (I.mkQ f) := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      rfl
  have hmk : ∀ (p : κ[X]) (f : R), I.mkQ (aeval Dκ p f) = aeval A p (I.mkQ f) := by
    intro p f
    rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, _root_.map_smul, hpow]
  have hzero : ∀ f, aeval Dκ A.charpoly f ∈ I := by
    intro f
    have h2 := hmk A.charpoly f
    rw [hCH, LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
    exact h2
  have hweak : ∀ s : R, ‖(D s : Ω)‖ ≤ ‖(s : Ω)‖ := by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · exact (hstrict s hs).le
  have hiter : ∀ (n : ℕ) (s : R), ‖(((Dκ ^ n) s : R) : Ω)‖ ≤ ‖(s : Ω)‖ := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [pow_succ', Module.End.mul_apply, hDκa]
      exact (hweak _).trans (ih s)
  have hP : ∀ (p : κ[X]) (s : R), ‖((aeval Dκ p s : R) : Ω)‖ ≤ ‖(s : Ω)‖ := by
    intro p s
    rw [aeval_eq_sum_range, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [LinearMap.smul_apply, hsm, Subalgebra.coe_mul, norm_mul]
    by_cases hc : p.coeff i = 0
    · rw [hc, _root_.map_zero, ZeroMemClass.coe_zero, norm_zero, zero_mul]; exact norm_nonneg _
    · rw [hκ1 _ hc, one_mul]; exact hiter i s
  obtain ⟨Q, hQ, hnd⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly (LinearMap.charpoly_monic A).ne_zero 0
  simp only [_root_.map_zero, sub_zero] at hQ hnd
  have hQ0 : Q.coeff 0 ≠ 0 := fun h => hnd (X_dvd_iff.2 h)
  refine ⟨rootMultiplicity 0 A.charpoly, fun f => ⟨aeval Dκ A.charpoly f, hzero f, ?_⟩⟩
  have hfa : (⇑D)^[rootMultiplicity 0 A.charpoly] f = (Dκ ^ rootMultiplicity 0 A.charpoly) f := by
    rw [Module.End.pow_apply]; rfl
  rw [hfa]
  set h := (Dκ ^ rootMultiplicity 0 A.charpoly) f with hh
  have e1 : aeval Dκ A.charpoly f = aeval Dκ Q h := by
    conv_lhs => rw [hQ, mul_comm]
    rw [aeval_mul, aeval_X_pow, Module.End.mul_apply]
  have e2 : aeval Dκ Q h = Dκ (aeval Dκ Q.divX h) + Q.coeff 0 • h := by
    conv_lhs => rw [← X_mul_divX_add Q]
    rw [aeval_add, aeval_mul, aeval_X, aeval_C, LinearMap.add_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply]
  rw [e1, e2]
  by_cases h0 : h = 0
  · rw [h0]; simp
  have hh0 : (h : Ω) ≠ 0 := fun e => h0 (Subtype.ext e)
  have hs : ‖((Dκ (aeval Dκ Q.divX h) : R) : Ω)‖ < ‖(h : Ω)‖ := by
    by_cases hs0 : aeval Dκ Q.divX h = 0
    · rw [hs0, _root_.map_zero, ZeroMemClass.coe_zero, norm_zero]; exact norm_pos_iff.2 hh0
    · exact (hstrict _ hs0).trans_le (hP _ _)
  have hq : ‖((Q.coeff 0 • h : R) : Ω)‖ = ‖(h : Ω)‖ := by
    rw [hsm, Subalgebra.coe_mul, norm_mul, hκ1 _ hQ0, one_mul]
  rw [Subalgebra.coe_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hq]; exact hs.ne), hq]
  exact le_max_right _ _

theorem exists_derivation_iterate_maps_into_sq {κ : Type*} [Field κ] (ι' : κ →+* R) (hκ1 : ∀ c : κ, c ≠ 0 → ‖(ι' c : Ω)‖ = 1)
    (hR1 : ∀ s : R, ‖(s : Ω)‖ ≤ 1) (m : Ideal R) (hm : ∀ s : R, s ∈ m ↔ ‖(s : Ω)‖ < 1)
    (hres : ∀ h : R, ∃ c : κ, h - ι' c ∈ m) {A B : Type} [Fintype A] [Fintype B]
    (X : A → R) (U : B → R) (hXm : ∀ i, X i ∈ m) (hUm : ∀ q, U q ∈ m)
    (hG : m ≤ Ideal.span (Set.range (Sum.elim X U)))
    (D : Derivation k R R) (hDκ : ∀ c, D (ι' c) = 0) (hDm : ∀ s, D s ∈ m)
    (hstrict : ∀ s : R, s ≠ 0 → ‖(D s : Ω)‖ < ‖(s : Ω)‖) (hDX : ∀ i, D (X i) = 0)
    (θ : B → Derivation k R R) (hθX : ∀ p i, θ p (X i) = 0)
    (hθUs : ∀ p, θ p (U p) = 1) (hθUo : ∀ p q, p ≠ q → θ p (U q) = 0)
    (hθb : ∀ p, ∃ C : ℝ, ∀ s : R, ‖(θ p s : Ω)‖ ≤ C * ‖(s : Ω)‖) :
    ∃ n : ℕ, ∀ s : R, (⇑D)^[n] s ∈ m ^ 2 := by
  classical
  set G : A ⊕ B → R := Sum.elim X U with hGdef
  have hGm : ∀ e, G e ∈ m := by
    rintro (i | q)
    · exact hXm i
    · exact hUm q
  obtain ⟨ρ, hρ0, hρ1, hρG⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ e, ‖(G e : Ω)‖ ≤ ρ := by
    rcases isEmpty_or_nonempty (A ⊕ B) with hE | hE
    · exact ⟨0, le_rfl, zero_lt_one, fun e => isEmptyElim e⟩
    · obtain ⟨e0, he0⟩ := Finite.exists_max (fun e => ‖(G e : Ω)‖)
      exact ⟨_, norm_nonneg _, (hm _).1 (hGm e0), he0⟩
  have hmρ : ∀ s ∈ m, ‖(s : Ω)‖ ≤ ρ := fun s hs => norm_le_of_mem_span hR1 G ρ hρ0 hρG s (hG hs)
  have hpowρ := norm_le_of_mem_pow hR1 m ρ hρ0 hmρ
  choose C hC using hθb
  set C' : ℝ := 1 + ∑ p, |C p| with hC'
  have hsum0 : 0 ≤ ∑ p, |C p| := Finset.sum_nonneg fun p _ => abs_nonneg _
  have hC'1 : 1 ≤ C' := by linarith
  have hC'pos : 0 < C' := by linarith
  have hCle : ∀ p, C p ≤ C' := fun p =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ p)).trans
      (by linarith))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC'pos) hρ1
  obtain ⟨a, ha⟩ := exists_derivation_iterate_norm_le ι' hκ1 m hres G hGm hG D hDκ hDm hstrict N
  refine ⟨a + 1, fun s => ?_⟩
  obtain ⟨z, hz, hgz⟩ := ha s
  set g := (⇑D)^[a] s with hgdef
  have hg : ‖(g : Ω)‖ < C'⁻¹ := hgz.trans_lt ((hpowρ N z hz).trans_lt hN)
  have hC'inv : C'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC'1
  have hgm : g ∈ m := (hm g).2 (hg.trans_le hC'inv)
  have hθg : ∀ p, θ p g ∈ m := by
    intro p
    refine (hm _).2 ?_
    calc ‖(θ p g : Ω)‖ ≤ C p * ‖(g : Ω)‖ := hC p g
      _ ≤ C' * ‖(g : Ω)‖ := mul_le_mul_of_nonneg_right (hCle p) (norm_nonneg _)
      _ < C' * C'⁻¹ := mul_lt_mul_of_pos_left hg hC'pos
      _ = 1 := mul_inv_cancel₀ hC'pos.ne'
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hG hgm)
  have hbU : ∀ p, b (Sum.inr p) ∈ m := by
    intro p
    have hθ : θ p g = b (Sum.inr p) + ∑ e, G e * θ p (b e) := by
      rw [← hb, _root_.map_sum]
      simp only [smul_eq_mul, Derivation.leibniz, Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_sum_type]
        simp only [hGdef, Sum.elim_inl, Sum.elim_inr, hθX, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single p (fun q _ hq => by rw [hθUo p q (Ne.symm hq), mul_zero])
          (fun h => absurd (Finset.mem_univ p) h), hθUs, mul_one]
    have hbe : b (Sum.inr p) = θ p g - ∑ e, G e * θ p (b e) := by rw [hθ]; ring
    rw [hbe]
    exact m.sub_mem (hθg p) (m.sum_mem fun e _ => m.mul_mem_right _ (hGm e))
  rw [Function.iterate_succ_apply', ← hgdef, ← hb, _root_.map_sum]
  refine Ideal.sum_mem _ fun e _ => ?_
  rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  refine Ideal.add_mem _ ?_ ?_
  · rcases e with i | q
    · simp [hGdef, hDX]
    · rw [pow_two]; exact Ideal.mul_mem_mul (hbU q) (hDm _)
  · rw [pow_two]; exact Ideal.mul_mem_mul (hGm e) (hDm _)

end Foliation.CodimOne.Local
