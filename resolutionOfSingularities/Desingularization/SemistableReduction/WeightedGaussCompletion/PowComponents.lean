import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
import Mathlib

open Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {E : Type u} [NormedField E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

def truncMonomial (p : ℕ) (z : σ → E) (I : σ → Fin p) : E := ∏ m, z m ^ (I m : ℕ)

def HasPowComponents (p : ℕ) (L : Subring E) (z : σ → E) (x : E) : Prop :=
  ∃ a : (σ → Fin p) → E, (∀ I, a I ∈ L) ∧ x = ∑ I, truncMonomial p z I * a I ^ p

variable (L : Subring E) {z : σ → E}

lemma hasPowComponents_sum_truncMonomial_mul_pow {ι : Type*} [DecidableEq (σ → Fin p)] (s : Finset ι) (k : ι → σ → Fin p) (c : ι → E)
    (hc : ∀ i ∈ s, c i ∈ L) : HasPowComponents p L z (∑ i ∈ s, truncMonomial p z (k i) * c i ^ p) := by
  classical
  refine ⟨fun K => ∑ i ∈ s.filter (fun i => k i = K), c i, fun K => L.sum_mem fun i hi =>
    hc i (Finset.mem_filter.mp hi).1, ?_⟩
  have e1 : ∀ K, truncMonomial p z K * (∑ i ∈ s.filter (fun i => k i = K), c i) ^ p =
      ∑ i ∈ s.filter (fun i => k i = K), truncMonomial p z (k i) * c i ^ p := by
    intro K
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [e1]
  rw [Finset.sum_fiberwise s k (fun i => truncMonomial p z (k i) * c i ^ p)]

lemma hasPowComponents_truncMonomial_mul_pow (K : σ → Fin p) {c : E} (hc : c ∈ L) : HasPowComponents p L z (truncMonomial p z K * c ^ p) := by
  classical
  simpa using hasPowComponents_sum_truncMonomial_mul_pow L (Finset.univ : Finset Unit) (fun _ => K) (fun _ => c) (fun _ _ => hc)

lemma hasPowComponents_one : HasPowComponents p L z 1 := by
  have h1 : truncMonomial p z (fun _ : σ => (⟨0, hp.out.pos⟩ : Fin p)) = 1 := by unfold truncMonomial; simp
  have := hasPowComponents_truncMonomial_mul_pow L (z := z) (fun _ => ⟨0, hp.out.pos⟩) L.one_mem
  rwa [one_pow, mul_one, h1] at this

lemma hasPowComponents_add {x y : E} (hx : HasPowComponents p L z x) (hy : HasPowComponents p L z y) : HasPowComponents p L z (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨fun I => a I + b I, fun I => L.add_mem (ha I) (hb I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [add_pow_char]; ring

lemma truncMonomial_mul (I J : σ → Fin p) : truncMonomial p z I * truncMonomial p z J =
    truncMonomial p z (fun m => (⟨(I m + J m) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p)) *
      truncMonomial p z (fun m => (⟨(I m + J m) / p, Nat.div_lt_of_lt_mul (by
        have := (I m).2; have := (J m).2; have := hp.out.two_le; nlinarith)⟩ : Fin p)) ^ p := by
  unfold truncMonomial
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  simp only
  rw [mul_comm, Nat.mod_add_div]

lemma prod_pow_mem (hz : ∀ m, z m ∈ L) {B : ℕ} (K : σ → Fin B) : (∏ m, z m ^ (K m : ℕ)) ∈ L :=
  L.prod_mem fun m _ => L.pow_mem (hz m) _

lemma hasPowComponents_mul (hz : ∀ m, z m ∈ L) {x y : E} (hx : HasPowComponents p L z x) (hy : HasPowComponents p L z y) :
    HasPowComponents p L z (x * y) := by
  classical
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have e : ∀ x ∈ (Finset.univ ×ˢ Finset.univ : Finset ((σ → Fin p) × (σ → Fin p))),
      truncMonomial p z x.1 * a x.1 ^ p * (truncMonomial p z x.2 * b x.2 ^ p) =
      truncMonomial p z (fun m => (⟨(x.1 m + x.2 m) % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p)) *
        (truncMonomial p z (fun m => (⟨(x.1 m + x.2 m) / p, Nat.div_lt_of_lt_mul (by
          have := (x.1 m).2; have := (x.2 m).2; have := hp.out.two_le; nlinarith)⟩ : Fin p)) *
          a x.1 * b x.2) ^ p := by
    intro x _x
    have := truncMonomial_mul (z := z) x.1 x.2
    rw [mul_pow, mul_pow]
    calc truncMonomial p z x.1 * a x.1 ^ p * (truncMonomial p z x.2 * b x.2 ^ p)
        = (truncMonomial p z x.1 * truncMonomial p z x.2) * a x.1 ^ p * b x.2 ^ p := by ring
      _ = _ := by rw [this]; ring
  rw [Finset.sum_congr rfl e]
  exact hasPowComponents_sum_truncMonomial_mul_pow L _ _ _ fun x _ => L.mul_mem (L.mul_mem (prod_pow_mem L hz _) (ha _)) (hb _)

lemma hasPowComponents_pow (hz : ∀ m, z m ∈ L) {x : E} (hx : HasPowComponents p L z x) (n : ℕ) : HasPowComponents p L z (x ^ n) := by
  induction n with
  | zero => simpa using hasPowComponents_one L (z := z)
  | succ n ih => rw [pow_succ]; exact hasPowComponents_mul L hz ih hx

lemma hasPowComponents_prod (hz : ∀ m, z m ∈ L) {ι : Type*} (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, HasPowComponents p L z (f i)) : HasPowComponents p L z (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPowComponents_one L (z := z)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact hasPowComponents_mul L hz (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

lemma eq_zero_of_sum_truncMonomial_mul_pow_eq_zero {z : σ → E} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (e : (σ → Fin p) → E)
    (h : ∑ I, truncMonomial p z I * e I ^ p = 0) (I : σ → Fin p) : e I = 0 := by
  have h1 := (hz.2 e I).1
  rw [show (∑ I, (∏ m, z m ^ (I m : ℕ)) * e I ^ p) = 0 from h, norm_zero] at h1
  have h2 : ‖e I‖ ^ p = 0 := le_antisymm h1 (by positivity)
  exact norm_eq_zero.mp ((pow_eq_zero_iff hp.out.ne_zero).mp h2)

lemma norm_pow_le_norm_sum_truncMonomial {z : σ → E} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (c : (σ → Fin p) → E) (I : σ → Fin p) :
    ‖c I‖ ^ p ≤ ‖∑ I, truncMonomial p z I * c I ^ p‖ := (hz.2 c I).1

theorem orthonormalPBasis_of_expansions {z w : σ → E} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hw : ∀ m, ‖w m‖ ≤ 1)
    (a : (σ → Fin p) → (σ → Fin p) → E)
    (hwa : ∀ I, truncMonomial p w I = ∑ J, truncMonomial p z J * a I J ^ p)
    (b : (σ → Fin p) → (σ → Fin p) → E) (hb : ∀ J I, ‖b J I‖ ≤ 1)
    (hzb : ∀ J, truncMonomial p z J = ∑ I, truncMonomial p w I * b J I ^ p) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w := by
  have hBA : (Matrix.of b) * (Matrix.of a) = 1 := by
    ext J L
    have e1 : truncMonomial p z J = ∑ L', truncMonomial p z L' * (∑ I, b J I * a I L') ^ p := by
      rw [hzb J]
      simp_rw [hwa, Finset.sum_mul, sum_pow_char, mul_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L' _ => Finset.sum_congr rfl fun I _ => by ring
    have e2 : truncMonomial p z J = ∑ L', truncMonomial p z L' * ((1 : Matrix (σ → Fin p) (σ → Fin p) E) J L') ^ p := by
      rw [Finset.sum_eq_single J]
      · simp
      · intro L' _ hL
        simp [Ne.symm hL, zero_pow hp.out.ne_zero]
      · intro h; exact absurd (Finset.mem_univ J) h
    have key : ∑ L', truncMonomial p z L' * ((∑ I, b J I * a I L') -
        (1 : Matrix (σ → Fin p) (σ → Fin p) E) J L') ^ p = 0 := by
      simp_rw [sub_pow_char, mul_sub]
      rw [Finset.sum_sub_distrib, ← e1, ← e2, sub_self]
    have := eq_zero_of_sum_truncMonomial_mul_pow_eq_zero hz _ key L
    rw [sub_eq_zero] at this
    simpa [Matrix.mul_apply] using this
  have hAB : Matrix.of a * Matrix.of b = 1 := mul_eq_one_comm.mp hBA
  refine ⟨fun x => ?_, fun d K => ⟨?_, hw⟩⟩
  · obtain ⟨c, hc⟩ := hz.1 x
    refine ⟨fun I => ∑ J, b J I * c J, ?_⟩
    change x = ∑ I, truncMonomial p w I * (∑ J, b J I * c J) ^ p
    rw [show x = ∑ J, truncMonomial p z J * c J ^ p from hc]
    simp_rw [hzb, Finset.sum_mul, sum_pow_char, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  · set x := ∑ I, truncMonomial p w I * d I ^ p with hx
    set e : (σ → Fin p) → E := fun L => ∑ I, d I * a I L with he
    have hxe : x = ∑ L, truncMonomial p z L * e L ^ p := by
      rw [hx]
      simp_rw [he, hwa, Finset.sum_mul, sum_pow_char, mul_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun I _ => by ring
    have hnorm : ∀ L, ‖e L‖ ^ p ≤ ‖x‖ := fun L => by
      rw [hxe]; exact norm_pow_le_norm_sum_truncMonomial hz e L
    have hd : d K = ∑ J, e J * b J K := by
      have h2 : ∑ J, e J * b J K = ∑ I, d I * (Matrix.of a * Matrix.of b) I K := by
        simp_rw [he, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
      rw [h2, hAB, Finset.sum_eq_single K]
      · simp
      · intro I _ hI; simp [hI]
      · intro h; exact absurd (Finset.mem_univ K) h
    obtain ⟨J0, -, hJ0⟩ := Finset.exists_max_image (Finset.univ : Finset (σ → Fin p))
      (fun J => ‖e J‖) Finset.univ_nonempty
    have hle : ‖d K‖ ≤ ‖e J0‖ := by
      rw [hd]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun J _ => ?_
      rw [norm_mul]
      calc ‖e J‖ * ‖b J K‖ ≤ ‖e J‖ * 1 := by gcongr; exact hb J K
        _ ≤ ‖e J0‖ := by rw [mul_one]; exact hJ0 J (Finset.mem_univ _)
    change ‖d K‖ ^ p ≤ ‖x‖
    exact (pow_le_pow_left₀ (norm_nonneg _) hle p).trans (hnorm J0)
end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

def closedUnitBall (E : Type u) [NormedField E] [IsUltrametricDist E] : Subring E where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    nlinarith [norm_nonneg a, norm_nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma mem_closedUnitBall {x : E} : x ∈ closedUnitBall E ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma hasPowComponents_of_orthonormalPBasis {z : σ → E} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) {x : E} (hx : ‖x‖ ≤ 1) : HasPowComponents p (closedUnitBall E) z x := by
  obtain ⟨c, hc⟩ := hz.1 x
  refine ⟨c, fun I => ?_, hc⟩
  have h1 := (hz.2 c I).1
  rw [← hc] at h1
  rw [mem_closedUnitBall]
  by_contra h
  push_neg at h
  have : 1 < ‖c I‖ ^ p := one_lt_pow₀ h hp.out.ne_zero
  linarith

lemma hasPowComponents_map {F : Type u} [NormedField F] [IsUltrametricDist F] (f : E →+* F)
    (hf : ∀ x, ‖f x‖ = ‖x‖) {z : σ → E} {x : E} (h : HasPowComponents p (closedUnitBall E) z x) :
    HasPowComponents p (closedUnitBall F) (fun m => f (z m)) (f x) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨fun I => f (a I), fun I => by rw [mem_closedUnitBall, hf]; exact ha I, ?_⟩
  simp [truncMonomial, map_sum, map_prod]

theorem orthonormalPBasis_of_hasPowComponents {z w : σ → E} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hw : ∀ m, ‖w m‖ ≤ 1)
    (h1 : ∀ I, HasPowComponents p (closedUnitBall E) z (truncMonomial p w I)) (h2 : ∀ J, HasPowComponents p (closedUnitBall E) w (truncMonomial p z J)) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w := by
  choose a _ ha using h1
  choose b hb hb' using h2
  exact orthonormalPBasis_of_expansions hz hw a ha b (fun J I => hb J I) hb'

lemma hasPowComponents_truncMonomial_of_forall {z w : σ → E} (hz : ∀ m, ‖z m‖ ≤ 1)
    (h : ∀ m, HasPowComponents p (closedUnitBall E) z (w m)) (I : σ → Fin p) : HasPowComponents p (closedUnitBall E) z (truncMonomial p w I) :=
  hasPowComponents_prod (closedUnitBall E) hz Finset.univ _ fun m _ => hasPowComponents_pow (closedUnitBall E) hz (h m) _

lemma truncMonomial_indicator_eq (z : σ → E) (m : σ) :
    truncMonomial p z (fun m' => if m' = m then (⟨1, hp.out.one_lt⟩ : Fin p) else ⟨0, hp.out.pos⟩) = z m := by
  unfold truncMonomial
  rw [Finset.prod_eq_single m]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ m) h

lemma truncMonomial_zero (z : σ → E) : truncMonomial p z (fun _ => (⟨0, hp.out.pos⟩ : Fin p)) = 1 := by
  unfold truncMonomial; simp

lemma hasPowComponents_pow_mul_add_pow {z : σ → E} (hz : ∀ m, ‖z m‖ ≤ 1) {α β : E} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    (m : σ) : HasPowComponents p (closedUnitBall E) z (α ^ p * z m + β ^ p) := by
  have e1 := hasPowComponents_truncMonomial_mul_pow (closedUnitBall E) (z := z)
    (fun m' => if m' = m then (⟨1, hp.out.one_lt⟩ : Fin p) else ⟨0, hp.out.pos⟩)
    (show α ∈ closedUnitBall E from hα)
  have e2 := hasPowComponents_truncMonomial_mul_pow (closedUnitBall E) (z := z) (fun _ => (⟨0, hp.out.pos⟩ : Fin p)) (show β ∈ closedUnitBall E from hβ)
  rw [truncMonomial_indicator_eq] at e1
  rw [truncMonomial_zero, one_mul] at e2
  have := hasPowComponents_add (closedUnitBall E) e1 e2
  rwa [mul_comm (z m)] at this

theorem orthonormalPBasis_pow_mul_add_pow {z : σ → E} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (α β : σ → E) (hα : ∀ m, ‖α m‖ = 1)
    (hβ : ∀ m, ‖β m‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p fun m => α m ^ p * z m + β m ^ p := by
  have hz1 : ∀ m, ‖z m‖ ≤ 1 := fun m => (hz.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m
  have hw : ∀ m, ‖α m ^ p * z m + β m ^ p‖ ≤ 1 := fun m => by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow, hα, one_pow, one_mul]; exact hz1 m
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hβ m)
  refine orthonormalPBasis_of_hasPowComponents hz hw (hasPowComponents_truncMonomial_of_forall hz1 fun m => hasPowComponents_pow_mul_add_pow hz1 (hα m).le (hβ m) m) ?_
  refine hasPowComponents_truncMonomial_of_forall hw fun m => ?_
  have hα0 : α m ≠ 0 := by intro h; have := hα m; rw [h, norm_zero] at this; exact zero_ne_one this
  have key : z m = (α m)⁻¹ ^ p * (α m ^ p * z m + β m ^ p) + (-(β m * (α m)⁻¹)) ^ p := by
    rw [neg_pow, neg_one_pow_char E p, mul_pow, inv_pow]
    field_simp
    ring
  have := hasPowComponents_pow_mul_add_pow (p := p) hw (α := (α m)⁻¹) (β := -(β m * (α m)⁻¹))
    (by rw [norm_inv, hα]; simp) (by rw [norm_neg, norm_mul, norm_inv, hα]; simpa using hβ m) m
  rwa [← key] at this
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
