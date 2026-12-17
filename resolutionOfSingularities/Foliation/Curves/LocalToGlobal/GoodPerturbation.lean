import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.Local.Derivations.PerturbationInvariance

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E} {R : Subalgebra k E}

section Max

theorem mem_positiveValuationIdeal_iff (hR : IsHenselianLocalAt R S.positiveValuationSet) (a : R) : a ∈ S.positiveValuationIdeal R ↔ (a : E) ∈ S.positiveValuationSet := by
  obtain ⟨hH, hmax⟩ := hR
  have : IsLocalRing R := hH.toIsLocalRing
  constructor
  · intro ha
    have hle : S.positiveValuationIdeal R ≤ IsLocalRing.maximalIdeal R :=
      Ideal.span_le.mpr fun b hb => (hmax b).mpr hb
    exact (hmax a).mp (hle ha)
  · intro ha; exact Ideal.subset_span ha

theorem zero_mem_pw_of_isHenselianLocalAt (hR : IsHenselianLocalAt R S.positiveValuationSet) : (0 : E) ∈ S.positiveValuationSet := by
  have := (mem_positiveValuationIdeal_iff hR (0 : R)).mp (Ideal.zero_mem _)
  simpa using this

theorem add_mem_pw_of_isHenselianLocalAt (hR : IsHenselianLocalAt R S.positiveValuationSet) {a b : E} (ha : a ∈ R) (hpa : a ∈ S.positiveValuationSet) (hb : b ∈ R)
    (hpb : b ∈ S.positiveValuationSet) : a + b ∈ S.positiveValuationSet := by
  have := (mem_positiveValuationIdeal_iff hR (⟨a, ha⟩ + ⟨b, hb⟩ : R)).mp
    (Ideal.add_mem _ ((mem_positiveValuationIdeal_iff hR ⟨a, ha⟩).mpr hpa) ((mem_positiveValuationIdeal_iff hR ⟨b, hb⟩).mpr hpb))
  simpa using this

theorem mul_mem_pw_left_of_isHenselianLocalAt (hR : IsHenselianLocalAt R S.positiveValuationSet) {r a : E} (hr : r ∈ R) (ha : a ∈ R) (hpa : a ∈ S.positiveValuationSet) :
    r * a ∈ S.positiveValuationSet := by
  have := (mem_positiveValuationIdeal_iff hR (⟨r, hr⟩ * ⟨a, ha⟩ : R)).mp
    (Ideal.mul_mem_left _ _ ((mem_positiveValuationIdeal_iff hR ⟨a, ha⟩).mpr hpa))
  simpa using this

theorem mul_mem_pw_right_of_isHenselianLocalAt (hR : IsHenselianLocalAt R S.positiveValuationSet) {r a : E} (hr : r ∈ R) (ha : a ∈ R) (hpa : a ∈ S.positiveValuationSet) :
    a * r ∈ S.positiveValuationSet := by
  rw [mul_comm]; exact mul_mem_pw_left_of_isHenselianLocalAt hR hr ha hpa

theorem neg_mem_pw_of_isHenselianLocalAt (hR : IsHenselianLocalAt R S.positiveValuationSet) {a : E} (ha : a ∈ R) (hpa : a ∈ S.positiveValuationSet) : -a ∈ S.positiveValuationSet := by
  have := (mem_positiveValuationIdeal_iff hR (-⟨a, ha⟩ : R)).mp
    (Submodule.neg_mem _ ((mem_positiveValuationIdeal_iff hR ⟨a, ha⟩).mpr hpa))
  simpa using this

theorem sub_mem_pw_of_isHenselianLocalAt (hR : IsHenselianLocalAt R S.positiveValuationSet) {a b : E} (ha : a ∈ R) (hpa : a ∈ S.positiveValuationSet) (hb : b ∈ R)
    (hpb : b ∈ S.positiveValuationSet) : a - b ∈ S.positiveValuationSet := by
  rw [sub_eq_add_neg]; exact add_mem_pw_of_isHenselianLocalAt hR ha hpa (R.neg_mem hb) (neg_mem_pw_of_isHenselianLocalAt hR hb hpb)

theorem sum_mem_and_mem_pw_of_isHenselianLocalAt (hR : IsHenselianLocalAt R S.positiveValuationSet) {ι : Type*} (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, f i ∈ R ∧ f i ∈ S.positiveValuationSet) : ∑ i ∈ s, f i ∈ R ∧ ∑ i ∈ s, f i ∈ S.positiveValuationSet := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_pw_of_isHenselianLocalAt hR
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact ⟨R.add_mem h1.1 h2.1, add_mem_pw_of_isHenselianLocalAt hR h1.1 h1.2 h2.1 h2.2⟩

theorem inv_mem_of_notMem_pw (hR : IsHenselianLocalAt R S.positiveValuationSet) {h : E} (hh : h ∈ R) (hP : h ∉ S.positiveValuationSet) : h⁻¹ ∈ R := by
  obtain ⟨hH, hmax⟩ := hR
  have : IsLocalRing R := hH.toIsLocalRing
  have hnm : (⟨h, hh⟩ : R) ∉ IsLocalRing.maximalIdeal R := fun hm => hP ((hmax _).mp hm)
  have hu : IsUnit (⟨h, hh⟩ : R) := by
    by_contra hc; exact hnm ((IsLocalRing.mem_maximalIdeal _).mpr hc)
  obtain ⟨u, hu⟩ := hu
  have hmul : ((u : R) : E) * (((u⁻¹ : Rˣ) : R) : E) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
  rw [hu] at hmul
  have : (((u⁻¹ : Rˣ) : R) : E) = h⁻¹ := eq_inv_of_mul_eq_one_right hmul
  rw [← this]; exact ((u⁻¹ : Rˣ) : R).2

theorem mem_and_mem_pw_of_mem_maxIdealSqSet (hR : IsHenselianLocalAt R S.positiveValuationSet) {z : E} (hz : z ∈ S.maxIdealSqSet R) : z ∈ R ∧ z ∈ S.positiveValuationSet := by
  obtain ⟨a, rfl, ha⟩ := hz
  exact ⟨a.2, (mem_positiveValuationIdeal_iff hR a).mp (Ideal.pow_le_self two_ne_zero ha)⟩

theorem mul_mem_maxIdealSqSet (hR : IsHenselianLocalAt R S.positiveValuationSet) {a b : E} (ha : a ∈ R) (hpa : a ∈ S.positiveValuationSet) (hb : b ∈ R)
    (hpb : b ∈ S.positiveValuationSet) : a * b ∈ S.maxIdealSqSet R :=
  ⟨⟨a, ha⟩ * ⟨b, hb⟩, rfl, by
    rw [pow_two]
    exact Ideal.mul_mem_mul ((mem_positiveValuationIdeal_iff hR _).mpr hpa) ((mem_positiveValuationIdeal_iff hR _).mpr hpb)⟩

theorem zero_mem_maxIdealSqSet : (0 : E) ∈ S.maxIdealSqSet R := ⟨0, rfl, Ideal.zero_mem _⟩

theorem add_mem_maxIdealSqSet {a b : E} (ha : a ∈ S.maxIdealSqSet R) (hb : b ∈ S.maxIdealSqSet R) : a + b ∈ S.maxIdealSqSet R := by
  obtain ⟨a', rfl, ha'⟩ := ha
  obtain ⟨b', rfl, hb'⟩ := hb
  exact ⟨a' + b', rfl, Ideal.add_mem _ ha' hb'⟩

theorem neg_mem_maxIdealSqSet {a : E} (ha : a ∈ S.maxIdealSqSet R) : -a ∈ S.maxIdealSqSet R := by
  obtain ⟨a', rfl, ha'⟩ := ha
  exact ⟨-a', rfl, Submodule.neg_mem _ ha'⟩

theorem sub_mem_maxIdealSqSet {a b : E} (ha : a ∈ S.maxIdealSqSet R) (hb : b ∈ S.maxIdealSqSet R) : a - b ∈ S.maxIdealSqSet R := by
  rw [sub_eq_add_neg]; exact add_mem_maxIdealSqSet ha (neg_mem_maxIdealSqSet hb)

theorem mul_mem_maxIdealSqSet_left {r a : E} (hr : r ∈ R) (ha : a ∈ S.maxIdealSqSet R) : r * a ∈ S.maxIdealSqSet R := by
  obtain ⟨a', rfl, ha'⟩ := ha
  exact ⟨⟨r, hr⟩ * a', rfl, Ideal.mul_mem_left _ _ ha'⟩

theorem sum_mem_maxIdealSqSet {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.maxIdealSqSet R) :
    ∑ i ∈ s, f i ∈ S.maxIdealSqSet R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem_maxIdealSqSet : (0 : E) ∈ S.maxIdealSqSet R)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_maxIdealSqSet (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem derivation_apply_mem_pw_of_mem_maxIdealSqSet (hR : IsHenselianLocalAt R S.positiveValuationSet) (D : Derivation k E E) (hD : ∀ s ∈ R, D s ∈ R) {z : E}
    (hz : z ∈ S.maxIdealSqSet R) : D z ∈ R ∧ D z ∈ S.positiveValuationSet := by
  obtain ⟨a, rfl, ha⟩ := hz
  rw [pow_two] at ha
  refine Submodule.mul_induction_on (C := fun x : R => D (x : E) ∈ R ∧ D (x : E) ∈ S.positiveValuationSet) ha ?_ ?_
  · intro m hm n hn
    have hm' := (mem_positiveValuationIdeal_iff hR m).mp hm
    have hn' := (mem_positiveValuationIdeal_iff hR n).mp hn
    have e : D ((m * n : R) : E) = (m : E) * D n + (n : E) * D m := by
      rw [Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [e]
    have h1 : (m : E) * D n ∈ S.positiveValuationSet := mul_mem_pw_right_of_isHenselianLocalAt hR (hD _ n.2) m.2 hm'
    have h2 : (n : E) * D m ∈ S.positiveValuationSet := mul_mem_pw_right_of_isHenselianLocalAt hR (hD _ m.2) n.2 hn'
    exact ⟨R.add_mem (R.mul_mem m.2 (hD _ n.2)) (R.mul_mem n.2 (hD _ m.2)),
      add_mem_pw_of_isHenselianLocalAt hR (R.mul_mem m.2 (hD _ n.2)) h1 (R.mul_mem n.2 (hD _ m.2)) h2⟩
  · intro x y hx hy
    rw [Subalgebra.coe_add, map_add]
    exact ⟨R.add_mem hx.1 hy.1, add_mem_pw_of_isHenselianLocalAt hR hx.1 hx.2 hy.1 hy.2⟩

theorem derivation_apply_mem_maxIdealSqSet_of_mem_maxIdealSqSet (hR : IsHenselianLocalAt R S.positiveValuationSet) (D : Derivation k E E) (hD : ∀ s ∈ R, D s ∈ R ∧ D s ∈ S.positiveValuationSet)
    {z : E} (hz : z ∈ S.maxIdealSqSet R) : D z ∈ S.maxIdealSqSet R := by
  obtain ⟨a, rfl, ha⟩ := hz
  rw [pow_two] at ha
  refine Submodule.mul_induction_on (C := fun x : R => D (x : E) ∈ S.maxIdealSqSet R) ha ?_ ?_
  · intro m hm n hn
    have hm' := (mem_positiveValuationIdeal_iff hR m).mp hm
    have hn' := (mem_positiveValuationIdeal_iff hR n).mp hn
    have e : D ((m * n : R) : E) = (m : E) * D n + (n : E) * D m := by
      rw [Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [e]
    exact add_mem_maxIdealSqSet (mul_mem_maxIdealSqSet hR m.2 hm' (hD _ n.2).1 (hD _ n.2).2)
      (mul_mem_maxIdealSqSet hR n.2 hn' (hD _ m.2).1 (hD _ m.2).2)
  · intro x y hx hy
    rw [Subalgebra.coe_add, map_add]
    exact add_mem_maxIdealSqSet hx hy

end Max

section Lam

theorem derivation_finsetSum_apply' {ι : Type*} (s : Finset ι) (D : ι → Derivation k E E) (z : E) :
    (∑ i ∈ s, D i) z = ∑ i ∈ s, D i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem zero_mem_logDerivations' (bd : Set E) : (0 : Derivation k E E) ∈ logDerivations R bd :=
  ⟨fun _ _ => by simp, fun x _ => ⟨0, R.zero_mem, by simp⟩⟩

theorem add_mem_logDerivations' {bd : Set E} {θ₁ θ₂ : Derivation k E E} (h1 : θ₁ ∈ logDerivations R bd) (h2 : θ₂ ∈ logDerivations R bd) :
    θ₁ + θ₂ ∈ logDerivations R bd := by
  refine ⟨fun s hs => ?_, fun x hx => ?_⟩
  · rw [Derivation.add_apply]; exact R.add_mem (h1.1 s hs) (h2.1 s hs)
  · obtain ⟨g1, hg1, e1⟩ := h1.2 x hx
    obtain ⟨g2, hg2, e2⟩ := h2.2 x hx
    exact ⟨g1 + g2, R.add_mem hg1 hg2, by rw [Derivation.add_apply, e1, e2]; ring⟩

theorem smul_mem_logDerivations' {bd : Set E} {θ : Derivation k E E} (h : θ ∈ logDerivations R bd) {g : E} (hg : g ∈ R) :
    g • θ ∈ logDerivations R bd := by
  refine ⟨fun s hs => ?_, fun x hx => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul]; exact R.mul_mem hg (h.1 s hs)
  · obtain ⟨g1, hg1, e1⟩ := h.2 x hx
    exact ⟨g * g1, R.mul_mem hg hg1, by rw [Derivation.smul_apply, smul_eq_mul, e1]; ring⟩

theorem neg_mem_logDerivations {bd : Set E} {θ : Derivation k E E} (h : θ ∈ logDerivations R bd) : -θ ∈ logDerivations R bd := by
  have := smul_mem_logDerivations' h (R.neg_mem R.one_mem)
  simpa using this

theorem sub_mem_logDerivations' {bd : Set E} {θ₁ θ₂ : Derivation k E E} (h1 : θ₁ ∈ logDerivations R bd) (h2 : θ₂ ∈ logDerivations R bd) :
    θ₁ - θ₂ ∈ logDerivations R bd := by
  rw [sub_eq_add_neg]; exact add_mem_logDerivations' h1 (neg_mem_logDerivations h2)

theorem sum_mem_logDerivations' {bd : Set E} {ι : Type*} (s : Finset ι) (θ : ι → Derivation k E E)
    (h : ∀ i ∈ s, θ i ∈ logDerivations R bd) : ∑ i ∈ s, θ i ∈ logDerivations R bd := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_logDerivations' (R := R) bd
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_logDerivations' (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem derivation_iterate_eqOn_and_mem_of_eqOn {θ₁ θ₂ : Derivation k E E} (h12 : ∀ s ∈ R, θ₁ s = θ₂ s)
    (h1R : ∀ s ∈ R, θ₁ s ∈ R) (N : ℕ) : ∀ s ∈ R, (⇑θ₁)^[N] s = (⇑θ₂)^[N] s ∧ (⇑θ₁)^[N] s ∈ R := by
  induction N with
  | zero => intro s hs; exact ⟨rfl, hs⟩
  | succ N ih =>
    intro s hs
    obtain ⟨e, hm⟩ := ih s hs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← e]
    exact ⟨h12 _ hm, h1R _ hm⟩

theorem isGoodDerivation_congr {θ₁ θ₂ : Derivation k E E} (h12 : ∀ s ∈ R, θ₁ s = θ₂ s)
    (h1R : ∀ s ∈ R, θ₁ s ∈ R) : S.IsGoodDerivation R θ₁ ↔ S.IsGoodDerivation R θ₂ := by
  have h2R : ∀ s ∈ R, θ₂ s ∈ R := fun s hs => h12 s hs ▸ h1R s hs
  have it := derivation_iterate_eqOn_and_mem_of_eqOn h12 h1R
  unfold StrictHenselianSetting.IsGoodDerivation
  constructor
  · rintro (⟨s, hs, h⟩ | h)
    · exact Or.inl ⟨s, hs, by rwa [← h12 s hs]⟩
    · refine Or.inr fun N => ?_
      obtain ⟨s, hs, h1, h2⟩ := h N
      exact ⟨s, hs, h1, by rwa [← (it N s hs).1]⟩
  · rintro (⟨s, hs, h⟩ | h)
    · exact Or.inl ⟨s, hs, by rwa [h12 s hs]⟩
    · refine Or.inr fun N => ?_
      obtain ⟨s, hs, h1, h2⟩ := h N
      exact ⟨s, hs, h1, by rwa [(it N s hs).1]⟩

theorem logDerivations_congr {bd : Set E} (hbd : bd ⊆ R) {θ₁ θ₂ : Derivation k E E} (h12 : ∀ s ∈ R, θ₁ s = θ₂ s) :
    θ₁ ∈ logDerivations R bd ↔ θ₂ ∈ logDerivations R bd := by
  constructor
  · rintro ⟨hR1, hb1⟩
    exact ⟨fun s hs => h12 s hs ▸ hR1 s hs, fun x hx => by rw [← h12 x (hbd hx)]; exact hb1 x hx⟩
  · rintro ⟨hR1, hb1⟩
    exact ⟨fun s hs => (h12 s hs).symm ▸ hR1 s hs, fun x hx => by rw [h12 x (hbd hx)]; exact hb1 x hx⟩

theorem isGoodChartLogDerivation_congr {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ} {θ₁ θ₂ : Derivation k E E}
    (hbd : S.chartBoundary c M ⊆ S.chartScaledHenselization c M) (h12 : ∀ s ∈ S.chartScaledHenselization c M, θ₁ s = θ₂ s) :
    S.IsGoodChartLogDerivation c M θ₁ ↔ S.IsGoodChartLogDerivation c M θ₂ := by
  unfold StrictHenselianSetting.IsGoodChartLogDerivation StrictHenselianSetting.chartLogDerivations
  constructor
  · rintro ⟨hL, hG⟩
    exact ⟨(logDerivations_congr hbd h12).mp hL, (isGoodDerivation_congr h12 hL.1).mp hG⟩
  · rintro ⟨hL, hG⟩
    exact ⟨(logDerivations_congr hbd h12).mpr hL,
      (isGoodDerivation_congr (fun s hs => (h12 s hs).symm) hL.1).mp hG⟩

end Lam

section Pert

variable (S R) in

def paramsMulAddMaxIdealSq {r : ℕ} (x : Fin r → E) : AddSubgroup E where
  carrier := {z | ∃ a : Fin r → E, (∀ j, a j ∈ R) ∧ ∃ w ∈ S.maxIdealSqSet R, z = ∑ j, x j * a j + w}
  add_mem' := by
    rintro _ _ ⟨a, ha, w, hw, rfl⟩ ⟨b, hb, w', hw', rfl⟩
    refine ⟨a + b, fun j => R.add_mem (ha j) (hb j), w + w', add_mem_maxIdealSqSet hw hw', ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  zero_mem' := ⟨0, fun _ => R.zero_mem, 0, zero_mem_maxIdealSqSet, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, ha, w, hw, rfl⟩
    refine ⟨-a, fun j => R.neg_mem (ha j), -w, neg_mem_maxIdealSqSet hw, ?_⟩
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring

variable (S R) in

def maxIdealSqAddSubgroup : AddSubgroup E where
  carrier := S.maxIdealSqSet R
  add_mem' := add_mem_maxIdealSqSet
  zero_mem' := zero_mem_maxIdealSqSet
  neg_mem' := neg_mem_maxIdealSqSet

theorem mem_and_mem_pw_of_mem_paramsMulAddMaxIdealSq (hR : IsHenselianLocalAt R S.positiveValuationSet) {r : ℕ} {x : Fin r → E} (hx : ∀ i, x i ∈ R ∧ x i ∈ S.positiveValuationSet) {z : E}
    (hz : z ∈ paramsMulAddMaxIdealSq S R x) : z ∈ R ∧ z ∈ S.positiveValuationSet := by
  obtain ⟨a, ha, w, hw, rfl⟩ := hz
  have h1 := sum_mem_and_mem_pw_of_isHenselianLocalAt hR Finset.univ (fun j => x j * a j)
    (fun j _ => ⟨R.mul_mem (hx j).1 (ha j), mul_mem_pw_right_of_isHenselianLocalAt hR (ha j) (hx j).1 (hx j).2⟩)
  have h2 := mem_and_mem_pw_of_mem_maxIdealSqSet hR hw
  exact ⟨R.add_mem h1.1 h2.1, add_mem_pw_of_isHenselianLocalAt hR h1.1 h1.2 h2.1 h2.2⟩

theorem exists_derivation_apply_sum_params_mul_add {r : ℕ} {x : Fin r → E} {bd : Set E} (hbd : Set.range x ⊆ bd) {θ : Derivation k E E}
    (hθ : θ ∈ logDerivations R bd) (a : Fin r → E) (w : E) :
    ∃ h : Fin r → E, (∀ j, h j ∈ R) ∧
      θ (∑ j, x j * a j + w) = ∑ j, x j * (h j * a j + θ (a j)) + θ w := by
  choose h hhR hh using fun j => hθ.2 (x j) (hbd ⟨j, rfl⟩)
  refine ⟨h, hhR, ?_⟩
  rw [map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, hh j, smul_eq_mul, smul_eq_mul]; ring

theorem derivation_apply_mem_paramsMulAddMaxIdealSq (hR : IsHenselianLocalAt R S.positiveValuationSet) {r : ℕ} {x : Fin r → E} {bd : Set E} (hbd : Set.range x ⊆ bd)
    {θ : Derivation k E E} (hθ : θ ∈ logDerivations R bd) (hθP : ∀ s ∈ R, θ s ∈ S.positiveValuationSet) {z : E}
    (hz : z ∈ paramsMulAddMaxIdealSq S R x) : θ z ∈ paramsMulAddMaxIdealSq S R x := by
  obtain ⟨a, ha, w, hw, rfl⟩ := hz
  obtain ⟨h, hhR, e⟩ := exists_derivation_apply_sum_params_mul_add hbd hθ a w
  rw [e]
  exact ⟨fun j => h j * a j + θ (a j), fun j => R.add_mem (R.mul_mem (hhR j) (ha j)) (hθ.1 _ (ha j)),
    θ w, derivation_apply_mem_maxIdealSqSet_of_mem_maxIdealSqSet hR θ (fun s hs => ⟨hθ.1 s hs, hθP s hs⟩) hw, rfl⟩

theorem derivation_apply_mem_pw_of_mem_paramsMulAddMaxIdealSq (hR : IsHenselianLocalAt R S.positiveValuationSet) {r : ℕ} {x : Fin r → E} (hx : ∀ i, x i ∈ R ∧ x i ∈ S.positiveValuationSet)
    {bd : Set E} (hbd : Set.range x ⊆ bd) {θ : Derivation k E E} (hθ : θ ∈ logDerivations R bd) {z : E}
    (hz : z ∈ paramsMulAddMaxIdealSq S R x) : θ z ∈ R ∧ θ z ∈ S.positiveValuationSet := by
  obtain ⟨a, ha, w, hw, rfl⟩ := hz
  obtain ⟨h, hhR, e⟩ := exists_derivation_apply_sum_params_mul_add hbd hθ a w
  rw [e]
  have hb : ∀ j, h j * a j + θ (a j) ∈ R := fun j =>
    R.add_mem (R.mul_mem (hhR j) (ha j)) (hθ.1 _ (ha j))
  have h1 := sum_mem_and_mem_pw_of_isHenselianLocalAt hR Finset.univ (fun j => x j * (h j * a j + θ (a j)))
    (fun j _ => ⟨R.mul_mem (hx j).1 (hb j), mul_mem_pw_right_of_isHenselianLocalAt hR (hb j) (hx j).1 (hx j).2⟩)
  have h2 := derivation_apply_mem_pw_of_mem_maxIdealSqSet hR θ hθ.1 hw
  exact ⟨R.add_mem h1.1 h2.1, add_mem_pw_of_isHenselianLocalAt hR h1.1 h1.2 h2.1 h2.2⟩

theorem isGoodDerivation_iff_isGoodDerivation_add_sum_smul (hR : IsHenselianLocalAt R S.positiveValuationSet) {r n : ℕ} (x : Fin r → E) (hx : ∀ i, x i ∈ R ∧ x i ∈ S.positiveValuationSet)
    (bd : Set E) (hbd : Set.range x ⊆ bd) {V : Derivation k E E} (hV : V ∈ logDerivations R bd)
    (W : Fin n → Derivation k E E) (hW : ∀ i, W i ∈ logDerivations R bd) (g : Fin n → E)
    (hg : ∀ i, ∃ a : Fin r → E, (∀ j, a j ∈ R) ∧ g i = ∑ j, x j * a j) :
    S.IsGoodDerivation R V ↔ S.IsGoodDerivation R (V + ∑ i, g i • W i) := by
  classical
  choose a ha hga using hg
  have hgR : ∀ i, g i ∈ R ∧ g i ∈ S.positiveValuationSet := fun i => by
    rw [hga i]
    exact sum_mem_and_mem_pw_of_isHenselianLocalAt hR _ _ (fun j _ =>
      ⟨R.mul_mem (hx j).1 (ha i j), mul_mem_pw_right_of_isHenselianLocalAt hR (ha i j) (hx j).1 (hx j).2⟩)
  have hpapp : ∀ z, (∑ i, g i • W i) z = ∑ i, g i * W i z := fun z => by
    rw [derivation_finsetSum_apply']; simp only [Derivation.smul_apply, smul_eq_mul]
  have hpLam : (∑ i, g i • W i) ∈ logDerivations R bd := sum_mem_logDerivations' _ _ fun i _ => smul_mem_logDerivations' (hW i) (hgR i).1
  have hpR : ∀ s ∈ R, (∑ i, g i • W i) s ∈ R ∧ (∑ i, g i • W i) s ∈ S.positiveValuationSet := fun s hs => by
    rw [hpapp]
    exact sum_mem_and_mem_pw_of_isHenselianLocalAt hR _ _ fun i _ => ⟨R.mul_mem (hgR i).1 ((hW i).1 s hs),
      mul_mem_pw_right_of_isHenselianLocalAt hR ((hW i).1 s hs) (hgR i).1 (hgR i).2⟩
  have hVpLam : V + ∑ i, g i • W i ∈ logDerivations R bd := add_mem_logDerivations' hV hpLam
  have hpU : ∀ z ∈ R, (∑ i, g i • W i) z ∈ paramsMulAddMaxIdealSq S R x := fun z hz => by
    refine ⟨fun j => ∑ i, a i j * W i z, fun j => R.sum_mem fun i _ => R.mul_mem (ha i j) ((hW i).1 z hz),
      0, zero_mem_maxIdealSqSet, ?_⟩
    rw [hpapp, add_zero]
    simp_rw [hga, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hpM2 : ∀ z ∈ paramsMulAddMaxIdealSq S R x, (∑ i, g i • W i) z ∈ S.maxIdealSqSet R := fun z hz => by
    rw [hpapp]
    exact sum_mem_maxIdealSqSet _ _ fun i _ => mul_mem_maxIdealSqSet hR (hgR i).1 (hgR i).2
      (derivation_apply_mem_pw_of_mem_paramsMulAddMaxIdealSq hR hx hbd (hW i) hz).1 (derivation_apply_mem_pw_of_mem_paramsMulAddMaxIdealSq hR hx hbd (hW i) hz).2
  unfold StrictHenselianSetting.IsGoodDerivation
  by_cases hc : ∃ s ∈ R, ¬ ‖S.residueEval (V s)‖ < 1
  · obtain ⟨s, hs, hns⟩ := hc
    have hW' : ¬ ‖S.residueEval ((V + ∑ i, g i • W i) s)‖ < 1 := by
      intro h
      apply hns
      have e : V s = (V + ∑ i, g i • W i) s - (∑ i, g i • W i) s := by
        rw [Derivation.add_apply, add_sub_cancel_right]
      show V s ∈ S.positiveValuationSet
      rw [e]
      exact sub_mem_pw_of_isHenselianLocalAt hR (hVpLam.1 s hs) h (hpR s hs).1 (hpR s hs).2
    exact ⟨fun _ => Or.inl ⟨s, hs, hW'⟩, fun _ => Or.inl ⟨s, hs, hns⟩⟩
  · push Not at hc
    have hc' : ∀ s ∈ R, V s ∈ S.positiveValuationSet := hc
    have hcW : ∀ s ∈ R, (V + ∑ i, g i • W i) s ∈ S.positiveValuationSet := fun s hs => by
      rw [Derivation.add_apply]
      exact add_mem_pw_of_isHenselianLocalAt hR (hV.1 s hs) (hc' s hs) (hpR s hs).1 (hpR s hs).2
    have key := eventually_iterate_mem_iff_of_perturbation (⇑V) (⇑(V + ∑ i, g i • W i)) (fun a b => map_sub V a b)
      (fun a b => map_sub (V + ∑ i, g i • W i) a b) {s | s ∈ R ∧ s ∈ S.positiveValuationSet} (paramsMulAddMaxIdealSq S R x) (maxIdealSqAddSubgroup S R)
      (fun z hz => mem_and_mem_pw_of_mem_paramsMulAddMaxIdealSq hR hx hz)
      (fun z hz => ⟨0, fun _ => R.zero_mem, z, hz, by simp⟩)
      (fun z hz => ⟨hV.1 z hz.1, hc' z hz.1⟩) (fun z hz => ⟨hVpLam.1 z hz.1, hcW z hz.1⟩)
      (fun z hz => derivation_apply_mem_paramsMulAddMaxIdealSq hR hbd hV hc' hz)
      (fun z hz => derivation_apply_mem_maxIdealSqSet_of_mem_maxIdealSqSet hR V (fun s hs => ⟨hV.1 s hs, hc' s hs⟩) hz)
      (fun z hz => derivation_apply_mem_paramsMulAddMaxIdealSq hR hbd hVpLam hcW hz)
      (fun z hz => derivation_apply_mem_maxIdealSqSet_of_mem_maxIdealSqSet hR _ (fun s hs => ⟨hVpLam.1 s hs, hcW s hs⟩) hz)
      (fun z hz => by rw [Derivation.add_apply, add_sub_cancel_left]; exact hpU z hz.1)
      (fun z hz => by rw [Derivation.add_apply, add_sub_cancel_left]; exact hpM2 z hz)
    constructor
    · rintro (⟨s, hs, h⟩ | h)
      · exact absurd (hc s hs) h
      · right
        intro N
        by_contra hN
        push Not at hN
        obtain ⟨a', ha'⟩ := key.mpr ⟨N, fun z hz => hN z hz.1 hz.2⟩
        obtain ⟨s, hs, hs1, hs2⟩ := h a'
        exact hs2 (ha' s ⟨hs, hs1⟩)
    · rintro (⟨s, hs, h⟩ | h)
      · exact absurd (hcW s hs) h
      · right
        intro N
        by_contra hN
        push Not at hN
        obtain ⟨a', ha'⟩ := key.mp ⟨N, fun z hz => hN z hz.1 hz.2⟩
        obtain ⟨s, hs, hs1, hs2⟩ := h a'
        exact hs2 (ha' s ⟨hs, hs1⟩)

end Pert

end Foliation.Curves.LocalToGlobal
