import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBounds
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.LocalRingAtCenter
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] (w : Desingularization.LogRegularModels.SeminormPoint k K)

lemma seminormPoint_zero : w.v 0 = 0 := by
  have h := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)
  exact h

lemma isUnitIn_of_seminormPoint_ne_zero {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : Desingularization.LogRegularModels.IsUnitIn w.R x := by
  by_contra h'
  exact h ((w.supp x hx).2 h')

lemma seminormPoint_mul_inv_eq_one_of_isUnitIn {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn w.R x) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul x hx.1 _ hx.2.2, mul_inv_cancel₀ hx.2.1, w.one]

lemma seminormPoint_eq_one_of_inv_mem {x : K} (hx : x ∈ w.R) (h1 : w.v x ≤ 1) (hi : x⁻¹ ∈ w.R) (h2 : w.v x⁻¹ ≤ 1)
    (hne : x ≠ 0) : w.v x = 1 := by
  have := seminormPoint_mul_inv_eq_one_of_isUnitIn w ⟨hx, hne, hi⟩
  have h0 := w.nonneg x
  have h0' := w.nonneg x⁻¹
  nlinarith
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'}

def adjoinVars (C : LogCoordinateSystem η) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K') : Subalgebra k K' :=
  Algebra.adjoin k (i '' (C.R : Set K) ∪ Set.range v)

variable (C : LogCoordinateSystem η) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'}

lemma mem_ring_and_toFun_le_one_of_mem_adjoinVars (hres : IsRestriction i η' η) (hv : ∀ a, Desingularization.LogRegularModels.IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) :
    ∀ b ∈ adjoinVars C i v, b ∈ η'.R ∧ η'.v b ≤ 1 := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
    · have hcR : c ∈ η.R := C.cen.1 hc
      rw [hres.1] at hcR
      refine ⟨hcR, ?_⟩
      rw [← hres.2]; exact (C.cen.2 c hc).1
    · exact ⟨(hv a).1.1, (hv a).2.le⟩
  | algebraMap c => exact ⟨η'.R.algebraMap_mem c, η'.triv c⟩
  | add x y _ _ hx hy =>
    exact ⟨η'.R.add_mem hx.1 hy.1, (η'.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  | mul x y _ _ hx hy =>
    refine ⟨η'.R.mul_mem hx.1 hy.1, ?_⟩
    rw [η'.mul x hx.1 y hy.1]
    exact mul_le_one₀ hx.2 (η'.nonneg y) hy.2

variable (hres : IsRestriction i η' η) (hv : ∀ a, Desingularization.LogRegularModels.IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1)
include hres hv

def centerIdeal : Ideal (adjoinVars C i v) where
  carrier := {b | η'.v b < 1}
  add_mem' := by
    intro a b ha hb
    have h := η'.add a (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv a a.2).1 b (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv b b.2).1
    exact lt_of_le_of_lt h (max_lt ha hb)
  zero_mem' := by
    show η'.v ((0 : adjoinVars C i v) : K') < 1
    simp [seminormPoint_zero]
  smul_mem' := by
    intro a b hb
    show η'.v ((a : K') * b) < 1
    rw [η'.mul a (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv a a.2).1 b (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv b b.2).1]
    calc η'.v a * η'.v b ≤ 1 * η'.v b := mul_le_mul_of_nonneg_right (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv a a.2).2 (η'.nonneg _)
      _ < 1 := by simpa using hb

lemma mem_centerIdeal_iff (b : adjoinVars C i v) : b ∈ centerIdeal C hres hv ↔ η'.v b < 1 := Iff.rfl

lemma centerIdeal_isPrime : (centerIdeal C hres hv).IsPrime := by
  constructor
  · intro h
    have : (1 : adjoinVars C i v) ∈ centerIdeal C hres hv := by rw [h]; trivial
    rw [mem_centerIdeal_iff] at this
    simp [η'.one] at this
  · intro a b hab
    rw [mem_centerIdeal_iff] at hab ⊢
    rw [mem_centerIdeal_iff]
    have h := hab
    push_cast at h
    rw [η'.mul a (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv a a.2).1 b (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv b b.2).1] at h
    by_contra hc
    push_neg at hc
    have ha1 : η'.v a = 1 := le_antisymm (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv a a.2).2 hc.1
    have hb1 : η'.v b = 1 := le_antisymm (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv b b.2).2 hc.2
    rw [ha1, hb1] at h; norm_num at h

def localRingAtCenter : Subalgebra k K' := Desingularization.LogRegularModels.localizationAt (adjoinVars C i v) (centerIdeal C hres hv)

lemma localRingAtCenter_mem_spec : localRingAtCenter C hres hv ∈ Desingularization.LogRegularModels.spec (adjoinVars C i v) := ⟨centerIdeal C hres hv, centerIdeal_isPrime C hres hv, rfl⟩

lemma adjoinVars_le_localRingAtCenter : adjoinVars C i v ≤ localRingAtCenter C hres hv := fun x hx => Algebra.subset_adjoin (Or.inl hx)

lemma mem_ring_and_toFun_le_one_of_mem_localRingAtCenter : ∀ f ∈ localRingAtCenter C hres hv, f ∈ η'.R ∧ η'.v f ≤ 1 := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv x hx
    · have hb1 : η'.v b = 1 := by
        rw [mem_centerIdeal_iff] at hb; exact le_antisymm (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv b b.2).2 (not_lt.1 hb)
      have hbU : Desingularization.LogRegularModels.IsUnitIn η'.R b := isUnitIn_of_seminormPoint_ne_zero η' (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv b b.2).1 (by rw [hb1]; norm_num)
      have := seminormPoint_mul_inv_eq_one_of_isUnitIn η' hbU
      rw [hb1, one_mul] at this
      exact ⟨hbU.2.2, this.le⟩
  | algebraMap c => exact ⟨η'.R.algebraMap_mem c, η'.triv c⟩
  | add x y _ _ hx hy =>
    exact ⟨η'.R.add_mem hx.1 hy.1, (η'.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  | mul x y _ _ hx hy =>
    refine ⟨η'.R.mul_mem hx.1 hy.1, ?_⟩
    rw [η'.mul x hx.1 y hy.1]
    exact mul_le_one₀ hx.2 (η'.nonneg y) hy.2

lemma isUnitIn_localRingAtCenter_of_toFun_eq_one {b : K'} (hb : b ∈ adjoinVars C i v) (h1 : η'.v b = 1) : Desingularization.LogRegularModels.IsUnitIn (localRingAtCenter C hres hv) b := by
  have hb0 : b ≠ 0 := by rintro rfl; rw [seminormPoint_zero] at h1; norm_num at h1
  refine ⟨adjoinVars_le_localRingAtCenter C hres hv hb, hb0, Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, ?_, rfl⟩)⟩
  rw [mem_centerIdeal_iff]; simp [h1]

lemma toFun_eq_one_of_isUnitIn_localRingAtCenter {f : K'} (hf : Desingularization.LogRegularModels.IsUnitIn (localRingAtCenter C hres hv) f) : η'.v f = 1 :=
  seminormPoint_eq_one_of_inv_mem η' (mem_ring_and_toFun_le_one_of_mem_localRingAtCenter C hres hv f hf.1).1 (mem_ring_and_toFun_le_one_of_mem_localRingAtCenter C hres hv f hf.1).2 (mem_ring_and_toFun_le_one_of_mem_localRingAtCenter C hres hv _ hf.2.2).1
    (mem_ring_and_toFun_le_one_of_mem_localRingAtCenter C hres hv _ hf.2.2).2 hf.2.1

lemma hasCenter_localRingAtCenter (hB : SubalgebraSpectrumProperties k) : η'.HasCenter (localRingAtCenter C hres hv) := by
  refine ⟨fun f hf => (mem_ring_and_toFun_le_one_of_mem_localRingAtCenter C hres hv f hf).1, fun f hf => ⟨(mem_ring_and_toFun_le_one_of_mem_localRingAtCenter C hres hv f hf).2, ?_⟩⟩
  constructor
  · intro hlt hU
    rw [toFun_eq_one_of_isUnitIn_localRingAtCenter C hres hv hU] at hlt; exact lt_irrefl _ hlt
  · intro hnU
    by_contra hge
    have h1 : η'.v f = 1 := le_antisymm (mem_ring_and_toFun_le_one_of_mem_localRingAtCenter C hres hv f hf).2 (not_lt.1 hge)
    apply hnU
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).2).2 _ hf
    have hb1 := toFun_eq_one_of_isUnitIn_localRingAtCenter C hres hv hbU
    have hbR := (mem_ring_and_toFun_le_one_of_mem_localRingAtCenter C hres hv b hbU.1).1
    have haR := (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv a ha).1
    have hbi := (mem_ring_and_toFun_le_one_of_mem_localRingAtCenter C hres hv _ hbU.2.2).1
    have : η'.v (a / b) = η'.v a * η'.v b⁻¹ := by rw [div_eq_mul_inv, η'.mul a haR _ hbi]
    have hbinv : η'.v b⁻¹ = 1 := by
      have := seminormPoint_mul_inv_eq_one_of_isUnitIn η' ⟨hbR, hbU.2.1, hbi⟩; rw [hb1, one_mul] at this; exact this
    rw [this, hbinv, mul_one] at h1
    have haU := isUnitIn_localRingAtCenter_of_toFun_eq_one C hres hv ha h1
    refine ⟨hf, ?_, ?_⟩
    · exact div_ne_zero haU.2.1 hbU.2.1
    · rw [inv_div, div_eq_mul_inv]; exact Subalgebra.mul_mem _ hbU.1 haU.2.2

lemma mem_nonUnits_localRingAtCenter_iff (hB : SubalgebraSpectrumProperties k) (f : K') : f ∈ Desingularization.LogRegularModels.nonUnits (localRingAtCenter C hres hv) ↔ f ∈ localRingAtCenter C hres hv ∧ η'.v f < 1 := by
  constructor
  · rintro ⟨hf, hn⟩; exact ⟨hf, ((hasCenter_localRingAtCenter C hres hv hB).2 f hf).2.2 hn⟩
  · rintro ⟨hf, hlt⟩; exact ⟨hf, ((hasCenter_localRingAtCenter C hres hv hB).2 f hf).2.1 hlt⟩

end
end Desingularization.SemistableReduction.CubeTranslations.LocalRingAtCenter
