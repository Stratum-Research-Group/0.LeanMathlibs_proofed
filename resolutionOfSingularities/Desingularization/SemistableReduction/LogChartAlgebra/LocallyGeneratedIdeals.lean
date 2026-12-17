import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.SemistableReduction.Patching.MonomialSubmodule
namespace Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) :
    Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R A) = Desingularization.LogRegularModels.spanIn S A :=
  congrArg (fun N : Submodule S K => (N : Set K)) (span_coe_span_of_le h A)

theorem subset_spanIn (R : Subalgebra k K) (A : Set K) : A ⊆ Desingularization.LogRegularModels.spanIn R A := Submodule.subset_span

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {A B : Set K} (h : A ⊆ Desingularization.LogRegularModels.spanIn R B) : Desingularization.LogRegularModels.spanIn R A ⊆ Desingularization.LogRegularModels.spanIn R B :=
  fun _ hx => Submodule.span_le.2 h hx

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : Desingularization.LogRegularModels.spanIn R A ⊆ Desingularization.LogRegularModels.spanIn S A := by
  intro x hx; rw [← spanIn_spanIn_of_le h]; exact subset_spanIn S _ hx

theorem mul_mem_spanIn {R : Subalgebra k K} {A : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R A) :
    r * x ∈ Desingularization.LogRegularModels.spanIn R A := by
  have := Submodule.smul_mem (Submodule.span R A) (⟨r, hr⟩ : R) (show x ∈ Submodule.span R A from hx)
  show r * x ∈ Submodule.span R A
  simpa [Subalgebra.smul_def] using this

theorem spanIn_subset_of_subset {R : Subalgebra k K} {A : Set K} (hA : A ⊆ R) : Desingularization.LogRegularModels.spanIn R A ⊆ R :=
  fun x hx => mem_of_mem_span_of_subset hA x hx

theorem le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := (hB.spec_iff.1 h).2.1

theorem isLocalSubalgebra_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : IsLocalSubalgebra R := (hB.spec_iff.1 h).1

theorem mem_spec_away_iff (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K} {f : K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hf : f ∈ A) (h0 : f ≠ 0)
    {R : Subalgebra k K} : R ∈ Desingularization.LogRegularModels.spec (away A f) ↔ R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.IsUnitIn R f := by
  rw [(hB.away_chart hA hf h0).2]; exact Iff.rfl

def IsLocallyGeneratedBy (chart : Subalgebra k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (P : K → Prop) (f : K) : Prop :=
  f ∈ chart ∧ f ≠ 0 ∧ P f ∧ ∃ S : Set K, S ⊆ away chart f ∧ (∀ s ∈ S, P s) ∧ ∀ R ∈ Desingularization.LogRegularModels.spec (away chart f), J R = Desingularization.LogRegularModels.spanIn R S

theorem exists_pow_mul_mem_on_spec_away (hB : SubalgebraSpectrumProperties k) {chart : Subalgebra k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {P : K → Prop} (hA0 : Desingularization.LogRegularModels.IsAffineChart chart)
    {f0 f : K} {S0 : Set K} (hf0 : f0 ∈ chart) (hf00 : f0 ≠ 0)
    (hS0 : ∀ R ∈ Desingularization.LogRegularModels.spec (away chart f0), J R = Desingularization.LogRegularModels.spanIn R S0) (hf : IsLocallyGeneratedBy chart J P f) {s : K} (hs : s ∈ S0) :
    ∃ n : ℕ, ∀ R ∈ Desingularization.LogRegularModels.spec (away chart f), f0 ^ n * s ∈ J R := by
  obtain ⟨hfA, hf0', -, Sf, -, -, hJf⟩ := hf
  have hB1 := hB.away_chart hA0 hfA hf0'
  have hf0B : f0 ∈ away chart f := GradingProperties.le_away chart f hf0
  have hsC : s ∈ Desingularization.LogRegularModels.spanIn (away (away chart f) f0) Sf := by
    rw [hB.span_local]
    intro R hR
    rw [mem_spec_away_iff hB hB1.1 hf0B hf00] at hR
    obtain ⟨hRB, hRu⟩ := hR
    have hRB' := (mem_spec_away_iff hB hA0 hfA hf0').1 hRB
    have hR0 : R ∈ Desingularization.LogRegularModels.spec (away chart f0) := (mem_spec_away_iff hB hA0 hf0 hf00).2 ⟨hRB'.1, hRu⟩
    rw [← hJf R hRB, hS0 R hR0]
    exact subset_spanIn _ _ hs
  obtain ⟨n, hn⟩ := (hB.span_away hf0B hf00).1 hsC
  refine ⟨n, fun R hR => ?_⟩
  rw [hJf R hR]
  exact spanIn_subset_spanIn_of_le (le_of_mem_spec hB hR) Sf hn

theorem pow_mul_mem_of_le {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hJ : ∃ S, J R = Desingularization.LogRegularModels.spanIn R S) {f s : K} (hf : f ∈ R)
    {n m : ℕ} (hnm : n ≤ m) (h : f ^ n * s ∈ J R) : f ^ m * s ∈ J R := by
  obtain ⟨S, hS⟩ := hJ
  rw [hS] at h ⊢
  have : f ^ m * s = f ^ (m - n) * (f ^ n * s) := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]
  rw [this]; exact mul_mem_spanIn (R.pow_mem hf _) h

theorem exists_pow_mul_mem_sections_of_finite_cover (hB : SubalgebraSpectrumProperties k) {chart : Subalgebra k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {P : K → Prop} (hA0 : Desingularization.LogRegularModels.IsAffineChart chart)
    {T : Set K} (hT : T.Finite) (hTg : ∀ f ∈ T, IsLocallyGeneratedBy chart J P f) (hcov : ∀ R ∈ Desingularization.LogRegularModels.spec chart, ∃ f ∈ T, Desingularization.LogRegularModels.IsUnitIn R f)
    {f0 : K} {S0 : Set K} (hf0 : f0 ∈ chart) (hf00 : f0 ≠ 0) (hS0a : S0 ⊆ away chart f0)
    (hS0 : ∀ R ∈ Desingularization.LogRegularModels.spec (away chart f0), J R = Desingularization.LogRegularModels.spanIn R S0) {s : K} (hs : s ∈ S0) :
    ∃ N : ℕ, f0 ^ N * s ∈ sections chart J := by
  have hev : ∀ f ∈ T, ∀ᶠ n in Filter.atTop, ∀ R ∈ Desingularization.LogRegularModels.spec (away chart f), f0 ^ n * s ∈ J R := by
    intro f hf
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_on_spec_away hB hA0 hf0 hf00 hS0 (hTg f hf) hs
    obtain ⟨hfA, hf0', -, Sf, -, -, hJf⟩ := hTg f hf
    refine Filter.eventually_atTop.2 ⟨n, fun m hm R hR => ?_⟩
    exact pow_mul_mem_of_le ⟨Sf, hJf R hR⟩ (le_of_mem_spec hB ((mem_spec_away_iff hB hA0 hfA hf0').1 hR).1 hf0) hm (hn R hR)
  have hA : ∀ᶠ n in Filter.atTop, f0 ^ n * s ∈ chart := by
    obtain ⟨n, hn⟩ := (hB.mem_away hf0 hf00).1 (hS0a hs)
    refine Filter.eventually_atTop.2 ⟨n, fun m hm => ?_⟩
    have : f0 ^ m * s = f0 ^ (m - n) * (f0 ^ n * s) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    rw [this]; exact chart.mul_mem (chart.pow_mem hf0 _) hn
  obtain ⟨N, hN1, hN2⟩ := (hA.and ((Filter.eventually_all_finite hT).2 hev)).exists
  refine ⟨N, hN1, fun R hR => ?_⟩
  obtain ⟨f, hfT, hfu⟩ := hcov R hR
  obtain ⟨hfA, hf0', -⟩ := hTg f hfT
  exact hN2 f hfT R ((mem_spec_away_iff hB hA0 hfA hf0').2 ⟨hR, hfu⟩)

theorem eq_spanIn_sections_of_isLocallyGeneratedBy (hB : SubalgebraSpectrumProperties k) {chart : Subalgebra k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {P : K → Prop} (hA0 : Desingularization.LogRegularModels.IsAffineChart chart)
    (hP : ∀ a b, P a → P b → P (a * b)) (hP1 : P 1)
    (hloc : ∀ R ∈ Desingularization.LogRegularModels.spec chart, ∃ f, Desingularization.LogRegularModels.IsUnitIn R f ∧ IsLocallyGeneratedBy chart J P f) :
    ∀ R ∈ Desingularization.LogRegularModels.spec chart, J R = Desingularization.LogRegularModels.spanIn R {x | x ∈ sections chart J ∧ P x} := by
  obtain ⟨T, hTsub, hT, hTc⟩ := hB.qc hA0 (show {f | IsLocallyGeneratedBy chart J P f} ⊆ chart from fun f hf => hf.1)
  have hcov : ∀ R ∈ Desingularization.LogRegularModels.spec chart, ∃ f ∈ T, Desingularization.LogRegularModels.IsUnitIn R f := fun R hR => hTc R hR (by
    obtain ⟨f, hu, hf⟩ := hloc R hR; exact ⟨f, hf, hu⟩)
  intro R hR
  obtain ⟨f0, hu, hf0⟩ := hloc R hR
  obtain ⟨hf0A, hf00, hPf0, S0, hS0a, hPS0, hS0⟩ := hf0
  have hpow : ∀ n : ℕ, P (f0 ^ n) := fun n => by
    induction n with
    | zero => simpa using hP1
    | succ n ih => rw [pow_succ]; exact hP _ _ ih hPf0
  have hR0 : R ∈ Desingularization.LogRegularModels.spec (away chart f0) := (mem_spec_away_iff hB hA0 hf0A hf00).2 ⟨hR, hu⟩
  rw [hS0 R hR0]
  apply subset_antisymm
  · apply spanIn_subset_spanIn_of_subset
    intro s hs
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_sections_of_finite_cover hB hA0 hT (fun f hf => hTsub hf) hcov hf0A hf00 hS0a hS0 hs
    have hmem : f0 ^ N * s ∈ Desingularization.LogRegularModels.spanIn R {x | x ∈ sections chart J ∧ P x} :=
      subset_spanIn _ _ ⟨hN, hP _ _ (hpow N) (hPS0 s hs)⟩
    have : s = (f0⁻¹) ^ N * (f0 ^ N * s) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hf00, one_pow, one_mul]
    rw [this]; exact mul_mem_spanIn (R.pow_mem hu.2.2 _) hmem
  · apply spanIn_subset_spanIn_of_subset
    rintro x ⟨hx, -⟩
    rw [← hS0 R hR0]; exact hx.2 R hR

theorem dominates_trans {S R' R : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates S R') (h2 : Desingularization.LogRegularModels.Dominates R' R) : Desingularization.LogRegularModels.Dominates S R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem pow_mem_of_mem_span_of_forall_pow_mem (R' : Subalgebra k K) (N : Submodule R' K) {X : Set K}
    (hX : ∀ x ∈ X, x ∈ R' ∧ ∃ n : ℕ, x ^ n ∈ N) :
    ∀ x ∈ Submodule.span R' X, x ∈ R' ∧ ∃ n : ℕ, x ^ n ∈ N := by
  let I : Ideal R' := Submodule.comap (Algebra.linearMap R' K) N
  have hI : ∀ (a : R') (n : ℕ), a ^ n ∈ I ↔ (a : K) ^ n ∈ N := fun a n => by
    show (algebraMap R' K) (a ^ n) ∈ N ↔ _
    rw [map_pow]; rfl
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => exact ⟨zero_mem _, 1, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨hx, m, hm⟩ := a
    obtain ⟨hy, n, hn⟩ := b
    refine ⟨add_mem hx hy, m + n, ?_⟩
    have := Ideal.add_pow_mem_of_pow_mem_of_le (I := I) (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
      ((hI _ _).2 hm) ((hI _ _).2 hn) (Nat.le_succ _)
    rw [hI] at this; simpa using this
  | smul r x _ a =>
    obtain ⟨hx, n, hn⟩ := a
    refine ⟨mul_mem r.2 hx, n, ?_⟩
    have := N.smul_mem (r ^ n) hn
    rw [Subalgebra.smul_def, smul_eq_mul] at this ⊢
    rw [mul_pow]; simpa using this

theorem mulIdeal_eq_span_mul (X Y : Desingularization.LogRegularModels.IdealSheaf k K) (S : Subalgebra k K) :
    mulIdeal X Y S = ((Submodule.span S (X S) * Submodule.span S (Y S) : Submodule S K) : Set K) := by
  rw [← span_mulIdeal (le_refl S) X Y]
  unfold mulIdeal Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

theorem addIdeal_eq_span_sup (X Y : Desingularization.LogRegularModels.IdealSheaf k K) (S : Subalgebra k K) :
    addIdeal X Y S = ((Submodule.span S (X S) ⊔ Submodule.span S (Y S) : Submodule S K) : Set K) := by
  rw [← span_addIdeal (le_refl S) X Y]
  unfold addIdeal Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

end Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves
