import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.NormalVariety
import Desingularization.SemistableReduction.LogChartAlgebra.CoherentIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.BirationalCobordism.Saturation
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_composition_bounded (n : ℕ) : ∀ d e : ℕ, e ≤ n * d → ∃ a : Fin d → ℕ, (∀ l, a l ≤ n) ∧ ∑ l, a l = e := by
  intro d
  induction d with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ d ih =>
    intro e he
    obtain ⟨c, hcn, hce, hrest⟩ : ∃ c, c ≤ n ∧ c ≤ e ∧ e - c ≤ n * d := by
      rcases le_total e n with h | h
      · exact ⟨e, h, le_rfl, by omega⟩
      · refine ⟨n, le_rfl, h, ?_⟩
        rw [Nat.mul_succ] at he
        omega
    obtain ⟨a, ha, hs⟩ := ih (e - c) hrest
    refine ⟨Fin.cons c a, ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ (fun i => ?_) l
      · simpa using hcn
      · simpa using ha i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hs]
      omega

theorem span_subset_span_of_le {A R : Subalgebra k K} (h : A ≤ R) (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn A S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy =>
    have hc : ((c : A) : K) ∈ R := h c.2
    have hcy : c • y = (⟨(c : K), hc⟩ : R) • y := rfl
    rw [hcy]
    exact Submodule.smul_mem _ _ hy

theorem mul_mem_span {A : Subalgebra k K} {S : Set K} {c x : K} (hc : c ∈ A) (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn A S) :
    c * x ∈ _root_.Desingularization.LogRegularModels.spanIn A S := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  have hcx : c * x = (⟨c, hc⟩ : A) • x := rfl
  rw [hcx]
  exact Submodule.smul_mem _ _ hx

theorem span_subset_of_subset {A : Subalgebra k K} {S : Set K} (hS : S ⊆ A) : _root_.Desingularization.LogRegularModels.spanIn A S ⊆ A := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact A.zero_mem
  | add y z _ _ hy hz => exact A.add_mem hy hz
  | smul c y _ hy => exact A.mul_mem c.2 hy

theorem le_of_mem_spec (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  simp only [_root_.Desingularization.LogRegularModels.spec, Set.mem_ofPred_eq] at h
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

private theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R S :=
  Submodule.subset_span h

private theorem spanIn_subset_spanIn {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ _root_.Desingularization.LogRegularModels.spanIn R Y) :
    _root_.Desingularization.LogRegularModels.spanIn R X ⊆ _root_.Desingularization.LogRegularModels.spanIn R Y :=
  fun _ hx => (Submodule.span_le (p := Submodule.span R Y)).mpr h hx

private theorem isCoherentIdeal_inter_of_spectrum (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k)
    {Y : _root_.Desingularization.LogRegularModels.Model k K} {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hIi : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y J) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (fun R => I R ∩ J R) := by
  intro A hA hAY
  obtain ⟨S₁, hS₁f, hS₁A, ⟨f₁, hf₁S, hf₁⟩, hS₁⟩ := hIi A hA hAY
  obtain ⟨S₂, hS₂f, hS₂A, ⟨f₂, hf₂S, hf₂⟩, hS₂⟩ := hJ A hA hAY
  have hN : IsNoetherianRing A := (hB.chart hA).1
  have hMA : _root_.Desingularization.LogRegularModels.spanIn A S₁ ∩ _root_.Desingularization.LogRegularModels.spanIn A S₂ ⊆ A := fun x hx => span_subset_of_subset hS₁A hx.1
  obtain ⟨T, hTM, hTf, hTspan⟩ := hB.fin_span hN hMA
  have hM : _root_.Desingularization.LogRegularModels.spanIn A (_root_.Desingularization.LogRegularModels.spanIn A S₁ ∩ _root_.Desingularization.LogRegularModels.spanIn A S₂) = _root_.Desingularization.LogRegularModels.spanIn A S₁ ∩ _root_.Desingularization.LogRegularModels.spanIn A S₂ := by
    simp only [_root_.Desingularization.LogRegularModels.spanIn]
    rw [← Submodule.coe_inf, Submodule.span_eq]
  have hprod : f₁ * f₂ ∈ _root_.Desingularization.LogRegularModels.spanIn A S₁ ∩ _root_.Desingularization.LogRegularModels.spanIn A S₂ := by
    refine ⟨?_, mul_mem_span (hS₁A hf₁S) (mem_spanIn_of_mem hf₂S)⟩
    rw [mul_comm]
    exact mul_mem_span (hS₂A hf₂S) (mem_spanIn_of_mem hf₁S)
  have hTM' : insert (f₁ * f₂) T ⊆ _root_.Desingularization.LogRegularModels.spanIn A S₁ ∩ _root_.Desingularization.LogRegularModels.spanIn A S₂ := by
    rintro y (rfl | hy)
    · exact hprod
    · exact hTM hy
  refine ⟨insert (f₁ * f₂) T, Set.Finite.insert _ hTf, fun y hy => hMA (hTM' hy),
    ⟨f₁ * f₂, Set.mem_insert _ _, mul_ne_zero hf₁ hf₂⟩, ?_⟩
  intro R hR
  have hAR : A ≤ R := le_of_mem_spec hB hR
  have hloc := (hB.spec_iff.mp hR).2
  show I R ∩ J R = _
  rw [hS₁ R hR, hS₂ R hR]
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨b₁, hb₁A, hb₁u, hb₁⟩ := (hB.span_loc hloc).mp h1
    obtain ⟨b₂, hb₂A, hb₂u, hb₂⟩ := (hB.span_loc hloc).mp h2
    have hu₁ := (hB.isU_iff (⟨b₁, hAR hb₁A⟩ : R)).mp hb₁u
    have hu₂ := (hB.isU_iff (⟨b₂, hAR hb₂A⟩ : R)).mp hb₂u
    refine (hB.span_loc hloc).mpr ⟨b₁ * b₂, A.mul_mem hb₁A hb₂A,
      (hB.isU_iff (⟨b₁ * b₂, R.mul_mem (hAR hb₁A) (hAR hb₂A)⟩ : R)).mpr (hu₁.mul hu₂), ?_⟩
    have hx : b₁ * b₂ * x ∈ _root_.Desingularization.LogRegularModels.spanIn A S₁ ∩ _root_.Desingularization.LogRegularModels.spanIn A S₂ := by
      constructor
      · have h' := mul_mem_span hb₂A hb₁
        rwa [show b₂ * (b₁ * x) = b₁ * b₂ * x by ring] at h'
      · have h' := mul_mem_span hb₁A hb₂
        rwa [show b₁ * (b₂ * x) = b₁ * b₂ * x by ring] at h'
    rw [← hM, ← hTspan] at hx
    exact spanIn_subset_spanIn (fun y hy => mem_spanIn_of_mem (Set.mem_insert_of_mem _ hy)) hx
  · intro hx
    have hsub : insert (f₁ * f₂) T ⊆ _root_.Desingularization.LogRegularModels.spanIn R S₁ ∩ _root_.Desingularization.LogRegularModels.spanIn R S₂ := fun y hy =>
      ⟨span_subset_span_of_le hAR S₁ (hTM' hy).1, span_subset_span_of_le hAR S₂ (hTM' hy).2⟩
    exact ⟨spanIn_subset_spanIn (fun y hy => (hsub hy).1) hx, spanIn_subset_spanIn (fun y hy => (hsub hy).2) hx⟩

theorem isCoherentIdeal_inter (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) {Y : _root_.Desingularization.LogRegularModels.Model k K} {I J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hIi : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y J) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (fun R => I R ∩ J R) := by
  exact isCoherentIdeal_inter_of_spectrum hB hIi hJ

private theorem mul_mem_spanIn_of_forall {R : Subalgebra k K} {X Y Z : Set K} {x y : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R X) (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R Y) (h : ∀ a ∈ X, ∀ b ∈ Y, a * b ∈ _root_.Desingularization.LogRegularModels.spanIn R Z) :
    x * y ∈ _root_.Desingularization.LogRegularModels.spanIn R Z := by
  have hxy : x * y ∈ Submodule.span R X * Submodule.span R Y := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hxy
  refine (Submodule.span_le (p := Submodule.span R Z)).mpr ?_ hxy
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hz
  exact h a ha b hb

theorem prod_mem_span_prod {R : Subalgebra k K} {d : ℕ} (T : Fin d → Set K) (g : Fin d → K)
    (hg : ∀ l, g l ∈ _root_.Desingularization.LogRegularModels.spanIn R (T l)) :
    ∏ l, g l ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ t : Fin d → K, (∀ l, t l ∈ T l) ∧ f = ∏ l, t l} := by
  induction d with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact mem_spanIn_of_mem ⟨Fin.elim0, fun l => l.elim0, by simp⟩
  | succ d ih =>
    rw [Fin.prod_univ_succ]
    have hr := ih (fun l => T l.succ) (fun l => g l.succ) (fun l => hg l.succ)
    refine mul_mem_spanIn_of_forall (hg 0) hr ?_
    rintro a ha b ⟨t, ht, rfl⟩
    refine mem_spanIn_of_mem ⟨Fin.cons a t, ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ (fun i => ?_) l
      · simpa using ha
      · simpa using ht i
    · rw [Fin.prod_cons]

private theorem isCoherentIdeal_coefficientPower_of_coherent {Y : _root_.Desingularization.LogRegularModels.Model k K}
    {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hE : ∀ a, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (E a)) (n d e : ℕ) (he : e ≤ n * d) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (coefficientPower E n d e) := by
  intro A hA hAY
  choose S hSf hSA hSne hS using fun a => hE a A hA hAY
  choose f hfS hf0 using hSne
  obtain ⟨a₀, ha₀, hs₀⟩ := exists_composition_bounded n d e he
  have hTf : Set.Finite {x : K | ∃ a : Fin d → ℕ, (∀ l, a l ≤ n) ∧ ∑ l, a l = e ∧
      ∃ t : Fin d → K, (∀ l, t l ∈ S (a l)) ∧ x = ∏ l, t l} := by
    refine (Set.finite_iUnion (fun b : Fin d → Fin (n + 1) =>
      (Set.Finite.pi (fun l => hSf (b l : ℕ))).image (fun t : Fin d → K => ∏ l, t l))).subset ?_
    rintro x ⟨a, ha, -, t, ht, rfl⟩
    exact Set.mem_iUnion.mpr ⟨fun l => ⟨a l, Nat.lt_succ_of_le (ha l)⟩, t, Set.mem_univ_pi.mpr ht, rfl⟩
  refine ⟨_, hTf, ?_, ⟨∏ l, f (a₀ l), ⟨a₀, ha₀, hs₀, fun l => f (a₀ l), fun l => hfS _, rfl⟩,
    Finset.prod_ne_zero_iff.mpr (fun l _ => hf0 _)⟩, ?_⟩
  · rintro x ⟨a, -, -, t, ht, rfl⟩
    exact prod_mem (fun l _ => hSA _ (ht l))
  · intro R hR
    unfold coefficientPower
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn
      rintro x ⟨a, ha, hs, g, hg, rfl⟩
      have hg' : ∀ l, g l ∈ _root_.Desingularization.LogRegularModels.spanIn R (S (a l)) := fun l => by
        rw [← hS (a l) R hR]
        exact hg l
      refine spanIn_subset_spanIn ?_ (prod_mem_span_prod (fun l => S (a l)) g hg')
      rintro y ⟨t, ht, rfl⟩
      exact mem_spanIn_of_mem ⟨a, ha, hs, t, ht, rfl⟩
    · apply spanIn_subset_spanIn
      rintro x ⟨a, ha, hs, t, ht, rfl⟩
      refine mem_spanIn_of_mem ⟨a, ha, hs, t, fun l => ?_, rfl⟩
      rw [hS (a l) R hR]
      exact mem_spanIn_of_mem (ht l)

theorem isCoherentIdeal_weightedPower (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) {Y : _root_.Desingularization.LogRegularModels.Model k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hE : ∀ a, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (E a)) (n d e : ℕ) (he : e ≤ n * d) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (coefficientPower E n d e) := by
  exact isCoherentIdeal_coefficientPower_of_coherent hE n d e he

theorem one_mem_pow {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ I R) (N : ℕ) :
    (1 : K) ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I N R := by
  have h1 : (1 : K) ∈ Submodule.span R (I R) := Submodule.subset_span h
  have hpow := Submodule.pow_mem_pow (M := Submodule.span R (I R)) h1 N
  rw [one_pow] at hpow
  exact hpow

end

variable (k : Type u) [Field k]

theorem weightedPowersCoherentOffBoundary {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L) :
    WeightedPowersCoherentOffBoundary k F Y I a₀ b₀ J0 Jinf D := by
  unfold WeightedPowersCoherentOffBoundary
  intro hC d e _ he
  have hcoh : ∀ a, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) a) := fun a =>
    isCoherentIdeal_inter_of_spectrum (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
      (hC.ideal_at_zero a) (hC.ideal_at_infinity (a₀ + b₀ + 1 - a))
  refine ⟨isCoherentIdeal_coefficientPower_of_coherent hcoh _ d e he, ?_⟩
  unfold Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem
  intro R hR h1
  obtain ⟨N, hN⟩ := hC.cosupport
  have hp : (1 : K) ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I N R := one_mem_pow h1 N
  have hJ0 : ∀ a, (1 : K) ∈ J0 a R := by
    intro a
    induction a with
    | zero => exact (hN R hR).1 hp
    | succ a ih => exact hC.monomial_at_zero a R hR ih
  have hJinf : ∀ b, (1 : K) ∈ Jinf b R := by
    intro b
    induction b with
    | zero => exact (hN R hR).2 hp
    | succ b ih => exact hC.monomial_at_infinity b R hR ih
  obtain ⟨a, ha, hs⟩ := exists_composition_bounded (a₀ + b₀ + 1) d e he
  unfold coefficientPower
  exact mem_spanIn_of_mem ⟨a, ha, hs, fun _ => 1,
    fun l => (show (1 : K) ∈ J0 (a l) R ∩ Jinf (a₀ + b₀ + 1 - a l) R from ⟨hJ0 _, hJinf _⟩), by simp⟩

end Desingularization.WeakFactorization.BirationalCobordism.Saturation
