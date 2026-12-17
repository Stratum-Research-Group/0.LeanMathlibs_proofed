import Mathlib
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogRegularFFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.SubringOfPowers
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.PthPowerSubring

universe u

theorem exists_finset_sum_pow_mul_eq {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k] :
    ∃ s : Finset k, ∀ c : k, ∃ f : k → k, c = ∑ i ∈ s, f i ^ p * i := by
  obtain ⟨h⟩ := Desingularization.LogResolution.FrobeniusFinite.finite_frobenius_of_charP k p
  let _ : Module k k := ((frobenius k p).toAlgebra).toModule
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun c => ?_⟩
  rw [Submodule.eq_top_iff'] at hs
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp (hs c)
  exact ⟨f, hf.symm⟩

section
variable {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

def pthPowerSubring (A : Subring K) : Subring K := A.map (frobenius K p)

theorem mem_pthPowerSubring {A : Subring K} {z : K} : z ∈ pthPowerSubring p A ↔ ∃ a ∈ A, a ^ p = z := by
  simp [pthPowerSubring, Subring.mem_map, frobenius_def]

theorem exists_sum_pow_mul_of_mem_span {A : Subring K} {ι : Type*} [Fintype ι] (g : ι → K) {x : K}
    (hx : x ∈ Submodule.span (pthPowerSubring p A) (Set.range g)) :
    ∃ c : ι → K, (∀ i, c i ∈ A) ∧ x = ∑ i, c i ^ p * g i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  have hc' : ∀ i, ∃ a ∈ A, a ^ p = (c i : K) := fun i => (mem_pthPowerSubring p).1 (c i).2
  choose a ha hpa using hc'
  refine ⟨a, ha, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Subring.smul_def, smul_eq_mul, hpa]

theorem exists_sum_pow_mul_of_forall_eq_div {A B : Subring K} {ι : Type*} [Fintype ι] (g : ι → K) (hAB : A ≤ B)
    (hA : ∀ a ∈ A, ∃ c : ι → K, (∀ i, c i ∈ A) ∧ a = ∑ i, c i ^ p * g i)
    (hB : ∀ x ∈ B, ∃ a ∈ A, ∃ s ∈ A, s ≠ 0 ∧ s⁻¹ ∈ B ∧ x = a / s) :
    ∀ x ∈ B, ∃ d : ι → K, (∀ i, d i ∈ B) ∧ x = ∑ i, d i ^ p * g i := by
  intro x hx
  obtain ⟨a, ha, s, hs, hs0, hsi, rfl⟩ := hB x hx
  obtain ⟨c, hc, hcs⟩ := hA (a * s ^ (p - 1)) (A.mul_mem ha (A.pow_mem hs _))
  refine ⟨fun i => c i * s⁻¹, fun i => B.mul_mem (hAB (hc i)) hsi, ?_⟩
  have hp1 : p = (p - 1) + 1 := (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm
  have key : a / s = a * s ^ (p - 1) * s⁻¹ ^ p := by
    rw [hp1, pow_succ, Nat.add_sub_cancel, div_eq_mul_inv, mul_assoc, ← mul_assoc (s ^ (p - 1)),
      ← mul_pow, mul_inv_cancel₀ hs0, one_pow, one_mul]
  rw [key, hcs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow]; ring

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem finite_subringOfPowers_of_forall_sum_pow_mul (p : ℕ) [Fact p.Prime] (R : Subalgebra k K) {ι : Type*} [Fintype ι] (g : ι → K)
    (hg : ∀ i, g i ∈ R) (hR : ∀ x ∈ R, ∃ d : ι → K, (∀ i, d i ∈ R) ∧ x = ∑ i, d i ^ p * g i) :
    Module.Finite (Desingularization.LogResolution.PBasisDegree.SubringOfPowers.subringOfPowers R p) R := by
  refine ⟨(Submodule.fg_def).2 ⟨Set.range fun i => (⟨g i, hg i⟩ : R), Set.finite_range _, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  obtain ⟨d, hd, hxd⟩ := hR x hx
  let c : ι → Desingularization.LogResolution.PBasisDegree.SubringOfPowers.subringOfPowers R p := fun i =>
    ⟨(⟨d i, hd i⟩ : R) ^ p, Subring.subset_closure ⟨_, rfl⟩⟩
  have : (⟨x, hx⟩ : R) = ∑ i, c i • (⟨g i, hg i⟩ : R) := by
    apply Subtype.ext
    change x = _
    rw [hxd]
    simp only [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subring.smul_def, smul_eq_mul]
    simp [c]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_eq_div_of_mem_localizationAt (A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime) :
    ∀ x ∈ Desingularization.LogRegularModels.localizationAt A P, ∃ a : A, ∃ s : A, s ∉ P ∧ x = (a : K) / (s : K) := by
  have h1 : (1 : A) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h)
  have hne : ∀ s : A, s ∉ P → (s : K) ≠ 0 := by
    intro s hs h0
    apply hs
    have : s = 0 := Subtype.ext h0
    rw [this]; exact P.zero_mem
  intro x hx
  unfold Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨a', s', hs', rfl⟩ := hy
    refine ⟨a * s' + a' * s, s * s', fun h => (hP.mem_or_mem h).elim hs hs', ?_⟩
    have h0 := hne s hs
    have h0' := hne s' hs'
    push_cast
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨a', s', hs', rfl⟩ := hy
    refine ⟨a * a', s * s', fun h => (hP.mem_or_mem h).elim hs hs', ?_⟩
    push_cast
    rw [div_mul_div_comm]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem mem_span_pthPowerSubring_of_adjoin_eq (A : Subalgebra k K) (t : Finset K) (ht : Algebra.adjoin k (t : Set K) = A) (s : Finset k)
    (hs : ∀ c : k, ∃ f : k → k, c = ∑ i ∈ s, f i ^ p * i) :
    ∀ a ∈ A, a ∈ Submodule.span (pthPowerSubring p A.toSubring)
      (Set.range fun j : s × (t → Fin p) => algebraMap k K j.1 * ∏ l : t, (l : K) ^ (j.2 l : ℕ)) := by
  classical
  set g : s × (t → Fin p) → K := fun j => algebraMap k K j.1 * ∏ l : t, (l : K) ^ (j.2 l : ℕ) with hg
  set S := Submodule.span (pthPowerSubring p A.toSubring) (Set.range g) with hS
  have htA : ∀ l : t, (l : K) ∈ A := fun l => ht ▸ Algebra.subset_adjoin l.2
  have hsc : ∀ a ∈ A, ∀ y ∈ S, a ^ p * y ∈ S := by
    intro a ha y hy
    have : a ^ p * y = (⟨a ^ p, (mem_pthPowerSubring p).2 ⟨a, ha, rfl⟩⟩ : pthPowerSubring p A.toSubring) • y := by
      rw [Subring.smul_def, smul_eq_mul]
    rw [this]; exact S.smul_mem _ hy
  have hk : ∀ (κ : k) (α : t → Fin p), algebraMap k K κ * ∏ l : t, (l : K) ^ (α l : ℕ) ∈ S := by
    intro κ α
    obtain ⟨f, hf⟩ := hs κ
    have : algebraMap k K κ * ∏ l : t, (l : K) ^ (α l : ℕ) =
        ∑ b : s, (algebraMap k K (f b)) ^ p * g (b, α) := by
      rw [hf, map_sum, Finset.sum_mul, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hg, map_mul, map_pow]; ring
    rw [this]
    exact S.sum_mem fun b _ => hsc _ (A.algebraMap_mem _) _ (Submodule.subset_span ⟨_, rfl⟩)
  have hprod : ∀ (α : t → Fin p) (l0 : t) (x : Fin p),
      ∏ l : t, (l : K) ^ ((Function.update α l0 x l : Fin p) : ℕ) =
      (l0 : K) ^ (x : ℕ) * ∏ l ∈ Finset.univ.erase l0, (l : K) ^ (α l : ℕ) := by
    intro α l0 x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l0), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hθ : ∀ (l0 : t) (j : s × (t → Fin p)), (l0 : K) * g j ∈ S := by
    rintro l0 ⟨b, α⟩
    have hα := hprod α l0 (α l0)
    rw [Function.update_eq_self] at hα
    by_cases h : (α l0 : ℕ) + 1 < p
    · have h2 := hprod α l0 ⟨(α l0 : ℕ) + 1, h⟩
      have : (l0 : K) * g (b, α) = g (b, Function.update α l0 ⟨(α l0 : ℕ) + 1, h⟩) := by
        simp only [hg]; rw [hα, h2]; ring
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have hp : (α l0 : ℕ) + 1 = p := by have := (α l0).2; omega
      have h0 : (0 : ℕ) < p := (Fact.out : p.Prime).pos
      have h2 := hprod α l0 ⟨0, h0⟩
      have : (l0 : K) * g (b, α) = (l0 : K) ^ p * g (b, Function.update α l0 ⟨0, h0⟩) := by
        have hpw : (l0 : K) ^ p = (l0 : K) ^ ((α l0 : ℕ) + 1) := by rw [hp]
        simp only [hg]; rw [hα, h2, hpw]; simp only [pow_zero, pow_succ]; ring
      rw [this]; exact hsc _ (htA l0) _ (Submodule.subset_span ⟨_, rfl⟩)
  have hmul : ∀ x : K, (∀ j, x * g j ∈ S) → ∀ y ∈ S, x * y ∈ S := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hx j
    | zero => rw [mul_zero]; exact S.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact S.add_mem hy hz
    | smul c y _ hy =>
      have : x * (c • y) = c • (x * y) := by
        rw [Subring.smul_def, Subring.smul_def, smul_eq_mul, smul_eq_mul]; ring
      rw [this]; exact S.smul_mem _ hy
  have hT : ∀ a ∈ A, ∀ y ∈ S, a * y ∈ S := by
    intro a ha
    rw [← ht] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hmul x (fun j => hθ ⟨x, hx⟩ j)
    | algebraMap r =>
      refine hmul _ fun j => ?_
      obtain ⟨b, α⟩ := j
      have : algebraMap k K r * g (b, α) = algebraMap k K (r * b) * ∏ l : t, (l : K) ^ (α l : ℕ) := by
        simp only [hg, map_mul]; ring
      rw [this]; exact hk _ _
    | add x y _ _ hx hy => intro z hz; rw [add_mul]; exact S.add_mem (hx z hz) (hy z hz)
    | mul x y _ _ hx hy => intro z hz; rw [mul_assoc]; exact hx _ (hy z hz)
  have h1 : (1 : K) ∈ S := by
    have := hk 1 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)
    simpa using this
  intro a ha
  simpa using hT a ha 1 h1

end

theorem finite_subringOfPowers_localizationAt {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Desingularization.LogResolution.FrobeniusFinite k] (A : Subalgebra k K) (hA : A.FG) (P : Ideal A) (hP : P.IsPrime) :
    Module.Finite (Desingularization.LogResolution.PBasisDegree.SubringOfPowers.subringOfPowers (Desingularization.LogRegularModels.localizationAt A P) p) (Desingularization.LogRegularModels.localizationAt A P) := by
  classical
  have : CharP K p := (Algebra.charP_iff k K p).1 inferInstance
  obtain ⟨t, ht⟩ := hA
  obtain ⟨s, hs⟩ := exists_finset_sum_pow_mul_eq (k := k) p
  have hsp := mem_span_pthPowerSubring_of_adjoin_eq p A t ht s hs
  have hAR : ∀ x ∈ A, x ∈ Desingularization.LogRegularModels.localizationAt A P := fun x hx => by
    unfold Desingularization.LogRegularModels.localizationAt; exact Algebra.subset_adjoin (Or.inl hx)
  have hgA : ∀ j : s × (t → Fin p), algebraMap k K j.1 * ∏ l : t, (l : K) ^ (j.2 l : ℕ) ∈ A :=
    fun j => A.mul_mem (A.algebraMap_mem _)
      (A.prod_mem fun l _ => A.pow_mem (ht ▸ Algebra.subset_adjoin l.2) _)
  refine finite_subringOfPowers_of_forall_sum_pow_mul p (Desingularization.LogRegularModels.localizationAt A P)
    (fun j : s × (t → Fin p) => algebraMap k K j.1 * ∏ l : t, (l : K) ^ (j.2 l : ℕ))
    (fun j : s × (t → Fin p) => hAR (algebraMap k K j.1 * ∏ l : t, (l : K) ^ (j.2 l : ℕ)) (hgA j)) ?_
  refine exists_sum_pow_mul_of_forall_eq_div p (A := A.toSubring) (B := (Desingularization.LogRegularModels.localizationAt A P).toSubring) _ (fun x hx => hAR x hx)
    (fun a ha => exists_sum_pow_mul_of_mem_span p _ (hsp a ha)) ?_
  intro x hx
  obtain ⟨a, d, hd, rfl⟩ := exists_eq_div_of_mem_localizationAt A P hP x hx
  have hd0 : (d : K) ≠ 0 := by
    intro h0
    apply hd
    have : d = 0 := Subtype.ext h0
    rw [this]; exact P.zero_mem
  refine ⟨a, a.2, d, d.2, hd0, ?_, rfl⟩
  show (d : K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A P
  unfold Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inr ⟨d, hd, rfl⟩)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.PthPowerSubring

open IsLocalRing Desingularization.LogRegularModels Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LocalRingParameters

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnit_iff_isUnitIn (R : Subalgebra k K) (x : R) : IsUnit x ↔ Desingularization.LogRegularModels.IsUnitIn R (x : K) := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := congrArg Subtype.val u.mul_inv
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2
  · rintro ⟨-, h0, hi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem coe_mem_nonUnits_iff (R : Subalgebra k K) (x : R) : (x : K) ∈ Desingularization.LogRegularModels.nonUnits R ↔ x ∈ nonunits R := by
  rw [mem_nonunits_iff, isUnit_iff_isUnitIn]; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩

theorem isLocalRing_of_nonUnits_eq_spanIn (R : Subalgebra k K) (S : Set K) (h : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R S) : IsLocalRing R := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [← coe_mem_nonUnits_iff] at ha hb ⊢
  rw [h] at ha hb ⊢
  exact (Submodule.span R S).add_mem ha hb

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    ((∏ i, e i ^ (a + b) i : Kˣ) : K) = ((∏ i, e i ^ a i : Kˣ) : K) * ((∏ i, e i ^ b i : Kˣ) : K) := by
  simp [zpow_add, Finset.prod_mul_distrib]

section
variable {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR)

theorem laurentMonomial_mem_of_mem_monoid {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ R := by
  by_cases h0 : a = 0
  · subst h0; simp
  · have : ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
    exact this.1

theorem laurentMonomial_mem_nonUnits_of_ne_zero {a : Fin C.r → ℤ} (ha : a ∈ C.Q) (h0 : a ≠ 0) : ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)

theorem parameters_mem_nonUnits (i : Fin C.c) : C.y i ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

theorem exists_span_eq_maximalIdeal_laurentMonomial_parameters [IsLocalRing R] :
    ∃ (g : ℕ) (z : Fin g → R), Ideal.span (Set.range z) = maximalIdeal R ∧
      ∀ i, (z i : K) ∈ {f | ∃ a ∈ C.Q, f = ((∏ j, C.e j ^ a j : Kˣ) : K)} ∪ Set.range C.y := by
  classical
  obtain ⟨s, hs, -⟩ := C.fg.exists_minimal_closure_eq
  let s' := s.filter (· ≠ 0)
  have hs'Q : ∀ j : Fin s'.card, (s'.equivFin.symm j : Fin C.r → ℤ) ∈ C.Q := fun j =>
    hs ▸ AddSubmonoid.subset_closure (Finset.mem_filter.1 (s'.equivFin.symm j).2).1
  have hs'0 : ∀ j : Fin s'.card, (s'.equivFin.symm j : Fin C.r → ℤ) ≠ 0 := fun j =>
    (Finset.mem_filter.1 (s'.equivFin.symm j).2).2
  let zE : Fin s'.card → R := fun j => ⟨_, laurentMonomial_mem_of_mem_monoid C (hs'Q j)⟩
  let zY : Fin C.c → R := fun i => ⟨C.y i, (parameters_mem_nonUnits C i).1⟩
  refine ⟨s'.card + C.c, Sum.elim zE zY ∘ finSumFinEquiv.symm, ?_, ?_⟩
  · rw [finSumFinEquiv.symm.surjective.range_comp, Set.Sum.elim_range]
    set J := Ideal.span (Set.range zE ∪ Set.range zY) with hJ
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact (coe_mem_nonUnits_iff R _).1 (laurentMonomial_mem_nonUnits_of_ne_zero C (hs'Q j) (hs'0 j))
      · exact (coe_mem_nonUnits_iff R _).1 (parameters_mem_nonUnits C j)
    · have L1 : ∀ a ∈ C.Q, a ≠ 0 → ∃ hR : ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ R,
          (⟨_, hR⟩ : R) ∈ J := by
        intro a ha
        rw [← hs] at ha
        induction ha using AddSubmonoid.closure_induction with
        | mem a has =>
          intro h0
          have ha' : a ∈ s' := Finset.mem_filter.2 ⟨has, h0⟩
          refine ⟨laurentMonomial_mem_of_mem_monoid C (hs ▸ AddSubmonoid.subset_closure has), ?_⟩
          have : (⟨_, laurentMonomial_mem_of_mem_monoid C (hs ▸ AddSubmonoid.subset_closure has)⟩ : R) =
              zE (s'.equivFin ⟨a, ha'⟩) := by
            apply Subtype.ext; simp [zE]
          rw [this]; exact Ideal.subset_span (Or.inl ⟨_, rfl⟩)
        | zero => intro h; exact absurd rfl h
        | add a b ha hb iha ihb =>
          intro h0
          have haQ : a ∈ C.Q := hs ▸ ha
          have hbQ : b ∈ C.Q := hs ▸ hb
          by_cases ha0 : a = 0
          · subst ha0
            simp only [zero_add] at h0 ⊢
            exact ihb h0
          · obtain ⟨hR, hJa⟩ := iha ha0
            have hab : ((∏ i, C.e i ^ (a + b) i : Kˣ) : K) ∈ R := by
              rw [laurentMonomial_add]; exact R.mul_mem hR (laurentMonomial_mem_of_mem_monoid C hbQ)
            refine ⟨hab, ?_⟩
            have : (⟨_, hab⟩ : R) = (⟨_, laurentMonomial_mem_of_mem_monoid C hbQ⟩ : R) * ⟨_, hR⟩ := by
              apply Subtype.ext
              change ((∏ i, C.e i ^ (a + b) i : Kˣ) : K) =
                ((∏ i, C.e i ^ b i : Kˣ) : K) * ((∏ i, C.e i ^ a i : Kˣ) : K)
              rw [laurentMonomial_add, mul_comm]
            rw [this]; exact J.mul_mem_left _ hJa
      intro x hx
      have hxK : (x : K) ∈ Desingularization.LogRegularModels.nonUnits R := (coe_mem_nonUnits_iff R x).2 hx
      rw [C.maxl] at hxK
      have key : ∃ hR : (x : K) ∈ R, (⟨(x : K), hR⟩ : R) ∈ J := by
        refine Submodule.span_induction (p := fun w _ => ∃ hR : w ∈ R, (⟨w, hR⟩ : R) ∈ J)
          ?_ ?_ ?_ ?_ hxK
        · rintro w (⟨a, ha, h0, rfl⟩ | ⟨i, rfl⟩)
          · exact L1 a ha h0
          · exact ⟨(parameters_mem_nonUnits C i).1, Ideal.subset_span (Or.inr ⟨i, rfl⟩)⟩
        · exact ⟨R.zero_mem, J.zero_mem⟩
        · rintro w1 w2 - - ⟨h1, j1⟩ ⟨h2, j2⟩
          refine ⟨R.add_mem h1 h2, ?_⟩
          exact J.add_mem j1 j2
        · rintro a w - ⟨h1, j1⟩
          refine ⟨R.mul_mem a.2 h1, ?_⟩
          exact J.mul_mem_left a j1
      obtain ⟨_, hJx⟩ := key
      exact hJx
  · intro i
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = t
    rcases t with j | j
    · exact Or.inl ⟨_, hs'Q j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LocalRingParameters

open IsLocalRing Desingularization.LogRegularModels Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LocalRingParameters

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.ModuleFiniteClosure

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subset_closure_pow_monomials_of_moduleFinite (p : ℕ) [Fact p.Prime] [CharP k p] {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR)
    (hfin : Module.Finite (Desingularization.LogResolution.PBasisDegree.SubringOfPowers.subringOfPowers R p) R) :
    (R : Set K) ⊆ Subring.closure ({x | ∃ a ∈ R, x = a ^ p} ∪
      {f | ∃ a ∈ C.Q, f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y ∪ Set.range C.W) := by
  classical
  haveI := isLocalRing_of_nonUnits_eq_spanIn R _ C.maxl
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  obtain ⟨g, z, hz, hzmem⟩ := exists_span_eq_maximalIdeal_laurentMonomial_parameters C
  have hres : IsResidueFieldPBasis p R C.W := (ringExpChar.eq K p) ▸ C.res
  let W' : Fin C.d → R := fun i => ⟨C.W i, hres.1 i⟩
  have hW : ∀ f : R, ∃ c : (Fin C.d → Fin p) → R,
      f - ∑ β, (∏ i, W' i ^ (β i : ℕ)) * c β ^ p ∈ maximalIdeal R := by
    intro f
    obtain ⟨c, hcR, hc⟩ := hres.2.1 f f.2
    refine ⟨fun β => ⟨c β, hcR β⟩, ?_⟩
    rw [mem_maximalIdeal, ← coe_mem_nonUnits_iff]
    simpa [W'] using hc
  have hall := Desingularization.LogResolution.PBasisDegree.SubringOfPowers.mem_adjoin_subringOfPowers p g C.d z W' hz hfin hW
  intro x hx
  refine Algebra.adjoin_induction (p := fun (w : R) _ => (w : K) ∈ Subring.closure ({x | ∃ a ∈ R, x = a ^ p} ∪
      {f | ∃ a ∈ C.Q, f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y ∪ Set.range C.W))
      ?_ ?_ ?_ ?_ (hall ⟨x, hx⟩)
  · rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rcases hzmem i with h | h
      · exact Subring.subset_closure (Or.inl (Or.inl (Or.inr h)))
      · exact Subring.subset_closure (Or.inl (Or.inr h))
    · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  · intro s
    obtain ⟨y, hy⟩ := (Desingularization.LogResolution.PBasisDegree.SubringOfPowers.mem_subringOfPowers_iff p s.1).1 s.2
    refine Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨y, y.2, ?_⟩)))
    show ((s.1 : R) : K) = (y : K) ^ p
    rw [← hy]; simp
  · intro a b _ _ ha hb; exact Subring.add_mem _ ha hb
  · intro a b _ _ ha hb; exact Subring.mul_mem _ ha hb

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.ModuleFiniteClosure
