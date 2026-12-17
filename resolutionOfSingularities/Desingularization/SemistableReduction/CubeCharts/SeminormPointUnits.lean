import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.MonomialsAndModelCenter
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {f g : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) (hg : Desingularization.LogRegularModels.IsUnitIn R g) : Desingularization.LogRegularModels.IsUnitIn R (f * g) :=
  ⟨R.mul_mem hf.1 hg.1, mul_ne_zero hf.2.1 hg.2.1, by rw [mul_inv]; exact R.mul_mem hf.2.2 hg.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn R f⁻¹ :=
  ⟨hf.2.2, inv_ne_zero hf.2.1, by rw [inv_inv]; exact hf.1⟩

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_zpow {R : Subalgebra k K} {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) (n : ℤ) : Desingularization.LogRegularModels.IsUnitIn R (f ^ n) := by
  have hnat : ∀ m : ℕ, Desingularization.LogRegularModels.IsUnitIn R (f ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact isUnitIn_one R
    | succ m ih => rw [pow_succ]; exact isUnitIn_mul ih hf
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat m
  | negSucc m => rw [zpow_negSucc]; exact isUnitIn_inv (hnat _)

theorem isUnitIn_prod {R : Subalgebra k K} {β : Type} (s : Finset β) (f : β → K)
    (hf : ∀ b ∈ s, Desingularization.LogRegularModels.IsUnitIn R (f b)) :
    Desingularization.LogRegularModels.IsUnitIn R (∏ b ∈ s, f b) :=
  Finset.prod_induction _ (fun x => Desingularization.LogRegularModels.IsUnitIn R x) (fun _ _ h h' => isUnitIn_mul h h') (isUnitIn_one R) hf

theorem isUnitIn_div {R : Subalgebra k K} {f g : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) (hg : Desingularization.LogRegularModels.IsUnitIn R g) : Desingularization.LogRegularModels.IsUnitIn R (f / g) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul hf (isUnitIn_inv hg)

theorem toFun_mul (w : Desingularization.LogRegularModels.SeminormPoint k K) {f g : K} (hf : Desingularization.LogRegularModels.IsUnitIn w.R f) (hg : Desingularization.LogRegularModels.IsUnitIn w.R g) :
    w.v (f * g) = w.v f * w.v g :=
  w.mul f hf.1 g hg.1

theorem toFun_pos (w : Desingularization.LogRegularModels.SeminormPoint k K) {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn w.R f) : 0 < w.v f := by
  rcases (w.nonneg f).lt_or_eq with h | h
  · exact h
  · exact absurd ((w.supp f hf.1).1 h.symm) (not_not.2 hf)

theorem toFun_inv (w : Desingularization.LogRegularModels.SeminormPoint k K) {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn w.R f) : w.v f⁻¹ = (w.v f)⁻¹ := by
  have h1 : w.v f * w.v f⁻¹ = 1 := by
    rw [← toFun_mul w hf (isUnitIn_inv hf), mul_inv_cancel₀ hf.2.1, w.one]
  exact eq_inv_of_mul_eq_one_right h1

theorem toFun_div (w : Desingularization.LogRegularModels.SeminormPoint k K) {f g : K} (hf : Desingularization.LogRegularModels.IsUnitIn w.R f) (hg : Desingularization.LogRegularModels.IsUnitIn w.R g) :
    w.v (f / g) = w.v f / w.v g := by
  rw [div_eq_mul_inv, toFun_mul w hf (isUnitIn_inv hg), toFun_inv w hg, div_eq_mul_inv]

theorem toFun_zpow (w : Desingularization.LogRegularModels.SeminormPoint k K) {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn w.R f) (n : ℤ) : w.v (f ^ n) = w.v f ^ n := by
  have hnat : ∀ m : ℕ, w.v (f ^ m) = w.v f ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, w.one]
    | succ m ih =>
      have hm : Desingularization.LogRegularModels.IsUnitIn w.R (f ^ m) := by
        have := isUnitIn_zpow hf (m : ℤ)
        rwa [zpow_natCast] at this
      rw [pow_succ, toFun_mul w hm hf, ih, pow_succ]
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact hnat m
  | negSucc m =>
    have hm : Desingularization.LogRegularModels.IsUnitIn w.R (f ^ (m + 1)) := by
      have := isUnitIn_zpow hf ((m + 1 : ℕ) : ℤ)
      rwa [zpow_natCast] at this
    rw [zpow_negSucc, zpow_negSucc, toFun_inv w hm, hnat]

theorem toFun_prod (w : Desingularization.LogRegularModels.SeminormPoint k K) {β : Type} (s : Finset β) (f : β → K) (hf : ∀ b ∈ s, Desingularization.LogRegularModels.IsUnitIn w.R (f b)) :
    w.v (∏ b ∈ s, f b) = ∏ b ∈ s, w.v (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      toFun_mul w (hf a (Finset.mem_insert_self a s))
        (isUnitIn_prod s f fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

theorem exists_mul_le_one_and_minimal_of_pred {L : Type} [Fintype L] (Fz : L → Prop) (a b : L → ℝ) (D : ℝ) (hD : 1 ≤ D)
    (ha : ∀ l, 0 < a l) (hb : ∀ l, D⁻¹ ≤ b l ∧ b l ≤ D)
    (hex : ∃ l, Fz l ∧ D * a l ≤ 1 ∧ ∀ l', ¬ Fz l' → D ^ 2 * a l ≤ a l') :
    ∃ l₀, Fz l₀ ∧ a l₀ * b l₀ ≤ 1 ∧ ∀ l, a l₀ * b l₀ ≤ a l * b l := by
  classical
  obtain ⟨ls, hls, hD1, hD2⟩ := hex
  obtain ⟨l₀, hl₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter Fz) (fun l => a l * b l)
    ⟨ls, by simpa using hls⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ hmin
  have hDpos : 0 < D := by linarith
  have hls' : a l₀ * b l₀ ≤ a ls * b ls := hmin ls hls
  have hbls : a ls * b ls ≤ D * a ls := by
    have := (hb ls).2
    have := ha ls
    nlinarith
  refine ⟨l₀, hl₀, by linarith, fun l => ?_⟩
  by_cases hl : Fz l
  · exact hmin l hl
  · have h1 := hD2 l hl
    have h2 := (hb l).1
    have h3 : D * a ls ≤ a l * D⁻¹ := by
      rw [le_mul_inv_iff₀ hDpos]
      nlinarith [ha ls]
    have h4 : a l * D⁻¹ ≤ a l * b l := mul_le_mul_of_nonneg_left h2 (ha l).le
    linarith

theorem mem_of_hasCenter_of_toFun_le_one {w : Desingularization.LogRegularModels.SeminormPoint k K} {x : Subalgebra k K} (hc : w.HasCenter x) {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn w.R f)
    (hle : w.v f ≤ 1) (h : f ∈ x ∨ f⁻¹ ∈ x) : f ∈ x := by
  rcases h with h | h
  · exact h
  · have h1 : w.v f⁻¹ ≤ 1 := (hc.2 _ h).1
    rw [toFun_inv w hf] at h1
    have hpos := toFun_pos w hf
    have h2 : w.v f = 1 := by
      have : 1 ≤ w.v f := by rwa [inv_le_one₀ hpos] at h1
      linarith
    have h3 : w.v f⁻¹ = 1 := by rw [toFun_inv w hf, h2, inv_one]
    have hu : Desingularization.LogRegularModels.IsUnitIn x f⁻¹ := (isUnitIn_iff_toFun_eq_one_of_hasCenter hc h).2 h3
    have := hu.2.2
    rwa [inv_inv] at this

theorem movesVisibly_of_le {σ : Type} {R R' : Subalgebra k K} (h : R ≤ R') {M : Set K}
    {τ : K → MvPowerSeries σ K}
    (hv : MovesVisibly R M τ) : MovesVisibly R' M τ := by
  obtain ⟨d, hd, hc⟩ := hv
  refine ⟨d, hd, ?_⟩
  rcases hc with ⟨f, hf, hu⟩ | ⟨m, hm, hu⟩
  · exact Or.inl ⟨f, h hf, isUnitIn_of_le h hu⟩
  · exact Or.inr ⟨m, hm, isUnitIn_of_le h hu⟩

end Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
