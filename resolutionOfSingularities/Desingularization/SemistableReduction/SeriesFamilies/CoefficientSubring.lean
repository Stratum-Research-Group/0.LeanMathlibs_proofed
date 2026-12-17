import Desingularization.SemistableReduction.SeriesFamilies.CodimensionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BoxExponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem v_zero (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem v_le_one_of_mem {w : Desingularization.LogRegularModels.SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenter z) {x : K} (hx : x ∈ z) :
    w.v x ≤ 1 := (hc.2 x hx).1

theorem v_eq_one_of_isUnitIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenter z) {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn z x) :
    w.v x = 1 :=
  le_antisymm (hc.2 x hx.1).1 (not_lt.1 fun h => ((hc.2 x hx.1).2.1 h) hx)

theorem v_lt_one_of_not_isUnitIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenter z) {x : K} (hx : x ∈ z)
    (hu : ¬ Desingularization.LogRegularModels.IsUnitIn z x) : w.v x < 1 := ((hc.2 x hx).2).2 hu

theorem sum_mem_and_v_le {w : Desingularization.LogRegularModels.SeminormPoint k K} {ι : Type*} (s : Finset ι) (f : ι → K) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ t) : (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [v_zero]; exact ht⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨w.R.add_mem h1.1 h2.1, (w.add _ h1.1 _ h2.1).trans (max_le h1.2 h2.2)⟩

theorem sum_mem_and_v_lt {w : Desingularization.LogRegularModels.SeminormPoint k K} {ι : Type*} (s : Finset ι) (f : ι → K) (t : ℝ) (ht : 0 < t)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) < t) : (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) < t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [v_zero]; exact ht⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨w.R.add_mem h1.1 h2.1, (w.add _ h1.1 _ h2.1).trans_lt (max_lt h1.2 h2.2)⟩

noncomputable def coeffSubring (σ : Type) (z : Subalgebra k K) : Subring (MvPowerSeries σ K) :=
  (MvPowerSeries.map (σ := σ) (z.val : z →ₐ[k] K).toRingHom).range

theorem hasCoeffsIn_iff_mem_coeffSubring {σ : Type} (z : Subalgebra k K) (P : MvPowerSeries σ K) :
    HasCoeffsIn (z : Set K) P ↔ P ∈ coeffSubring σ z := by
  constructor
  · intro h
    have h' : ∀ d, coeff d P ∈ z := h
    refine ⟨((fun d => ⟨coeff d P, h' d⟩ : (σ →₀ ℕ) → z) : MvPowerSeries σ z), ?_⟩
    ext d
    rfl
  · rintro ⟨P', rfl⟩ d
    rw [MvPowerSeries.coeff_map]
    exact (coeff d P').2

theorem mem_span_singleton_iff {S : Subalgebra k K} {n f : K} :
    f ∈ Desingularization.LogRegularModels.spanIn S {n} ↔ ∃ a ∈ S, f = a * n := by
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem span_subset_radical_of_le {S S' : Subalgebra k K} (hle : S ≤ S') {n : K} {I : Set K}
    (hI : I ⊆ Desingularization.LogRegularModels.radical S {n}) (hn : n ∈ S) : Desingularization.LogRegularModels.spanIn S' I ⊆ Desingularization.LogRegularModels.radical S' {n} := by
  classical
  let n' : S' := ⟨n, hle hn⟩
  let J : Ideal S' := (Ideal.span {n'}).radical
  have key : ∀ f : S', f ∈ J ↔ (f : K) ∈ Desingularization.LogRegularModels.radical S' {n} := by
    intro f
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨f.2, m, mem_span_singleton_iff.2 ⟨a, a.2, ?_⟩⟩
      have := congrArg (fun x : S' => (x : K)) ha
      simpa [n'] using this.symm
    · rintro ⟨_, m, hm⟩
      obtain ⟨a, ha, he⟩ := mem_span_singleton_iff.1 hm
      refine ⟨m, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, Subtype.ext ?_⟩⟩
      simp [n', he]
  intro f hf
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxS, m, hm⟩ := hI hx
    obtain ⟨a, ha, he⟩ := mem_span_singleton_iff.1 hm
    exact ⟨hle hxS, m, mem_span_singleton_iff.2 ⟨a, hle ha, he⟩⟩
  | zero => exact ⟨S'.zero_mem, 1, mem_span_singleton_iff.2 ⟨0, S'.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy =>
    have := J.add_mem ((key ⟨x, hx.1⟩).2 hx) ((key ⟨y, hy.1⟩).2 hy)
    simpa using (key _).1 this
  | smul a x _ hx =>
    have := J.mul_mem_left a ((key ⟨x, hx.1⟩).2 hx)
    simpa [Subalgebra.smul_def] using (key _).1 this

theorem mem_monomials_of_le {π : Desingularization.LogRegularModels.IdealSheaf k K} {S S' : Subalgebra k K} (hle : S ≤ S')
    (hπ : π S' = Desingularization.LogRegularModels.spanIn S' (π S)) {n : K} (hn : n ∈ Desingularization.LogRegularModels.monomials π S) : n ∈ Desingularization.LogRegularModels.monomials π S' :=
  ⟨hle hn.1, hn.2.1, by rw [hπ]; exact span_subset_radical_of_le hle hn.2.2 hn.1⟩

theorem isUnitIn_of_mem_monomials_of_one_mem {π : Desingularization.LogRegularModels.IdealSheaf k K} {S S' : Subalgebra k K} (hle : S ≤ S')
    (hπ : π S' = Desingularization.LogRegularModels.spanIn S' (π S)) {n : K} (hn : n ∈ Desingularization.LogRegularModels.monomials π S) (h1 : (1 : K) ∈ π S') :
    Desingularization.LogRegularModels.IsUnitIn S' n := by
  obtain ⟨_, m, hm⟩ := (mem_monomials_of_le hle hπ hn).2.2 h1
  rw [one_pow] at hm
  obtain ⟨a, ha, he⟩ := mem_span_singleton_iff.1 hm
  refine ⟨hle hn.1, hn.2.1, ?_⟩
  rw [inv_eq_of_mul_eq_one_left he.symm]
  exact ha

theorem mul_mem_monomials_of_isUnitIn {π : Desingularization.LogRegularModels.IdealSheaf k K} {S : Subalgebra k K} {m u : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π S)
    (hu : Desingularization.LogRegularModels.IsUnitIn S u) : m * u ∈ Desingularization.LogRegularModels.monomials π S := by
  refine ⟨S.mul_mem hm.1 hu.1, mul_ne_zero hm.2.1 hu.2.1, fun f hf => ?_⟩
  obtain ⟨hfS, e, he⟩ := hm.2.2 hf
  obtain ⟨a, ha, hae⟩ := mem_span_singleton_iff.1 he
  refine ⟨hfS, e, mem_span_singleton_iff.2 ⟨a * u⁻¹, S.mul_mem ha hu.2.2, ?_⟩⟩
  rw [hae]
  field_simp [hu.2.1]

theorem gaussNorm_eq_one {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} (P : MvPowerSeries σ K)
    (hP : ∀ d, w.v (coeff d P) ≤ 1) (d₀ : σ →₀ ℕ) (h₀ : w.v (coeff d₀ P) = 1) : Desingularization.SemistableReduction.BallPresentations.gaussNorm w P = 1 := by
  unfold Desingularization.SemistableReduction.BallPresentations.gaussNorm
  have hb : BddAbove (Set.range fun d => w.v (coeff d P)) := ⟨1, by rintro _ ⟨d, rfl⟩; exact hP d⟩
  exact le_antisymm (ciSup_le hP) (h₀ ▸ le_ciSup hb d₀)

theorem gaussNorm_C_mul {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {a : K} (ha : a ∈ w.R) (P : MvPowerSeries σ K)
    (hP : ∀ d, coeff d P ∈ w.R ∧ w.v (coeff d P) ≤ 1) (d₀ : σ →₀ ℕ) (h₀ : w.v (coeff d₀ P) = 1) :
    Desingularization.SemistableReduction.BallPresentations.gaussNorm w (C a * P) = w.v a := by
  unfold Desingularization.SemistableReduction.BallPresentations.gaussNorm
  have e : ∀ d, w.v (coeff d (C a * P)) = w.v a * w.v (coeff d P) := fun d => by
    rw [coeff_C_mul]; exact w.mul _ ha _ (hP d).1
  simp_rw [e]
  have hb : BddAbove (Set.range fun d => w.v a * w.v (coeff d P)) :=
    ⟨w.v a, by rintro _ ⟨d, rfl⟩; exact mul_le_of_le_one_right (w.nonneg a) (hP d).2⟩
  refine le_antisymm (ciSup_le fun d => mul_le_of_le_one_right (w.nonneg a) (hP d).2) ?_
  have := le_ciSup hb d₀
  simp only [h₀, mul_one] at this
  exact this

theorem hasUnitCoeff_of_mul {σ : Type} {w : Desingularization.LogRegularModels.SeminormPoint k K} {z : Subalgebra k K} (hc : w.HasCenter z)
    {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (z : Set K) P) (hQ : HasCoeffsIn (z : Set K) Q)
    (h : HasUnitCoeff z (P * Q)) : HasUnitCoeff z P := by
  classical
  by_contra hn
  obtain ⟨d, hd⟩ := h
  have hlt : ∀ e, w.v (coeff e P) < 1 := fun e => v_lt_one_of_not_isUnitIn hc (hP e) (fun hu => hn ⟨e, hu⟩)
  rw [coeff_mul] at hd
  have hs := sum_mem_and_v_lt (w := w) (Finset.HasAntidiagonal.antidiagonal d)
    (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff p.1 P * coeff p.2 Q) 1 one_pos
    (fun p _ => ⟨hc.1 (z.mul_mem (hP _) (hQ _)), by
      rw [w.mul _ (hc.1 (hP _)) _ (hc.1 (hQ _))]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) (v_le_one_of_mem hc (hQ _))) (hlt _)⟩)
  have := v_eq_one_of_isUnitIn hc hd
  linarith [hs.2]

end Desingularization.SemistableReduction.BallFamilies.BoxExponents
