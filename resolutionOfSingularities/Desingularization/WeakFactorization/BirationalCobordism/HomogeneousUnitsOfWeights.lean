import Desingularization.WeakFactorization.BirationalCobordism.WeightsOfWeightedPowers
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {M : Type u} [Field M] [Algebra k M]

theorem span_subset {A : Subalgebra k M} {S : Set M} (hS : S ⊆ A) : _root_.Desingularization.LogRegularModels.spanIn A S ⊆ A := by
  intro x hx
  have hx' : x ∈ Submodule.span A S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact A.zero_mem
  | add y w _ _ hy hw => exact A.add_mem hy hw
  | smul r y _ hy =>
    rw [Subalgebra.smul_def]
    exact A.mul_mem r.2 hy

theorem span_mono_subalgebra {A R : Subalgebra k M} (h : A ≤ R) (S : Set M) : _root_.Desingularization.LogRegularModels.spanIn A S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S := by
  intro x hx
  have hx' : x ∈ Submodule.span A S := hx
  show x ∈ Submodule.span R S
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y w _ _ hy hw => exact Submodule.add_mem _ hy hw
  | smul r y _ hy =>
    have hr : r • y = (⟨(r : M), h r.2⟩ : R) • y := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [hr]
    exact Submodule.smul_mem _ _ hy

end

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {F : GradedExtension k K L}
  {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

private theorem exists_mul_mem_of_mem_localizationAt' {V : Subalgebra k K} {p : Ideal V} (hp : p.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt V p) :
    ∃ u : V, u ∉ p ∧ (u : K) * x ∈ V := by
  have h1 : (1 : V) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨w, hw, rfl⟩
    · exact ⟨1, h1, by simpa using hy⟩
    · by_cases hw0 : (w : K) = 0
      · exfalso
        apply hw
        have : w = 0 := Subtype.ext hw0
        rw [this]
        exact p.zero_mem
      · exact ⟨w, hw, by rw [mul_inv_cancel₀ hw0]; exact V.one_mem⟩
  | algebraMap r => exact ⟨1, h1, by simpa using V.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨w, hw, hwy⟩ := hy
    refine ⟨u * w, fun hm => (hp.mem_or_mem hm).elim hu hw, ?_⟩
    have he : ((u * w : V) : K) * (x + y) = (w : K) * ((u : K) * x) + (u : K) * ((w : K) * y) := by
      push_cast; ring
    rw [he]
    exact V.add_mem (V.mul_mem w.2 hux) (V.mul_mem u.2 hwy)
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨w, hw, hwy⟩ := hy
    refine ⟨u * w, fun hm => (hp.mem_or_mem hm).elim hu hw, ?_⟩
    have he : ((u * w : V) : K) * (x * y) = ((u : K) * x) * ((w : K) * y) := by
      push_cast; ring
    rw [he]
    exact V.mul_mem hux hwy

private theorem exists_mul_mem_span_of_mem_span_localizationAt {V : Subalgebra k K} {p : Ideal V} (hp : p.IsPrime)
    {S : Set K} {x : K} (hx : x ∈ Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt V p) S) :
    ∃ u : V, u ∉ p ∧ (u : K) * x ∈ Submodule.span V S := by
  have h1 : (1 : V) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, h1, by simpa using (Submodule.subset_span hy : y ∈ Submodule.span V S)⟩
  | zero => exact ⟨1, h1, by simpa using Submodule.zero_mem (Submodule.span V S)⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨w, hw, hwy⟩ := hy
    refine ⟨u * w, fun hm => (hp.mem_or_mem hm).elim hu hw, ?_⟩
    have he : ((u * w : V) : K) * (x + y) = w • ((u : K) * x) + u • ((w : K) * y) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]; push_cast; ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hux) (Submodule.smul_mem _ _ hwy)
  | smul r y _ hy =>
    obtain ⟨u, hu, huy⟩ := hy
    obtain ⟨w, hw, hwr⟩ := exists_mul_mem_of_mem_localizationAt' hp r.2
    refine ⟨w * u, fun hm => (hp.mem_or_mem hm).elim hw hu, ?_⟩
    have he : ((w * u : V) : K) * (r • y) = (⟨(w : K) * r, hwr⟩ : V) • ((u : K) * y) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]; push_cast; ring
    rw [he]
    exact Submodule.smul_mem _ _ huy

theorem exists_unit_mul_mem_sections (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {R0 : Subalgebra k K} (hR0 : R0 ∈ _root_.Desingularization.LogRegularModels.spec V) {n b : ℕ} {g : K}
    (hg : g ∈ interpolatedIdeals J0 Jinf n b R0) : ∃ c ∈ V, _root_.Desingularization.LogRegularModels.IsUnitIn R0 c ∧ c * g ∈ sections V (interpolatedIdeals J0 Jinf n b) := by
  have hR0' := hR0
  obtain ⟨p, hp, hpe⟩ := hR0'
  have hVR : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, V ≤ R := by
    intro R hR x hx
    obtain ⟨q, _, rfl⟩ := hR
    exact Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨S, -, hSV, -, hS⟩ := hH.ideal_at_zero b V hV hVY
  obtain ⟨T, -, hTV, -, hT⟩ := hH.ideal_at_infinity (n - b) V hV hVY
  have hg2 : g ∈ J0 b R0 ∩ Jinf (n - b) R0 := hg
  have hgS : g ∈ Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt V p) S := by
    have := hg2.1
    rw [hS R0 hR0, hpe] at this
    exact this
  have hgT : g ∈ Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt V p) T := by
    have := hg2.2
    rw [hT R0 hR0, hpe] at this
    exact this
  obtain ⟨u1, hu1, h1⟩ := exists_mul_mem_span_of_mem_span_localizationAt hp hgS
  obtain ⟨u2, hu2, h2⟩ := exists_mul_mem_span_of_mem_span_localizationAt hp hgT
  have hu : u1 * u2 ∉ p := fun hm => (hp.mem_or_mem hm).elim hu1 hu2
  have hne : ((u1 * u2 : V) : K) ≠ 0 := by
    intro h0
    apply hu
    have : u1 * u2 = 0 := Subtype.ext h0
    rw [this]
    exact p.zero_mem
  refine ⟨((u1 * u2 : V) : K), (u1 * u2).2, ⟨hVR R0 hR0 (u1 * u2).2, hne, ?_⟩, ?_⟩
  · rw [hpe]
    exact Algebra.subset_adjoin (Or.inr ⟨u1 * u2, hu, rfl⟩)
  · have hcS : ((u1 * u2 : V) : K) * g ∈ Submodule.span V S := by
      have he : ((u1 * u2 : V) : K) * g = u2 • ((u1 : K) * g) := by
        rw [Subalgebra.smul_def]; push_cast; ring
      rw [he]
      exact Submodule.smul_mem _ _ h1
    have hcT : ((u1 * u2 : V) : K) * g ∈ Submodule.span V T := by
      have he : ((u1 * u2 : V) : K) * g = u1 • ((u2 : K) * g) := by
        rw [Subalgebra.smul_def]; push_cast; ring
      rw [he]
      exact Submodule.smul_mem _ _ h2
    refine ⟨span_subset hSV hcS, fun R hR => ?_⟩
    show _ ∈ J0 b R ∩ Jinf (n - b) R
    rw [hS R hR, hT R hR]
    exact ⟨span_mono_subalgebra (hVR R hR) S hcS, span_mono_subalgebra (hVR R hR) T hcT⟩

theorem exists_homogeneous_unit_of_mem_weights (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) {a d e : ℕ}
    (hd : 0 < d) (he : e = a * d) {A : Subalgebra k L}
    (hA : A ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) {R : Subalgebra k L}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) {b : ℕ} (hb : b ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R) :
    ∃ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ f ∈ F.homogeneousPart (((b : ℤ) - a) * d) := by
  obtain ⟨V, hV, hVY, h, hprod, rfl⟩ := hA
  obtain ⟨hbn, R0, hR0Y, hoR, g', hg'E, hg'0, hext⟩ := hb
  have hRloc := isLocal_of_mem_spec hR
  obtain ⟨-, -, hspec⟩ := hD hH V hV hVY d e hd h hprod
  have hRb := hR
  rw [hspec] at hRb
  obtain ⟨-, ⟨R1, hR1V, hoR1⟩, hpow⟩ := hRb
  have hR01 : R0 = R1 := liesOver_unique F.embedding hH.is_variety hR0Y (hVY hR1V) hRloc hoR hoR1
  subst hR01
  obtain ⟨c, hcV, hcu, hcs⟩ := exists_unit_mul_mem_sections hH hV hVY hR1V hg'E
  obtain ⟨aa, haa, hsum, gg, hgg, hgg0, hh⟩ := hprod
  have hz : F.gradingElement ≠ 0 := parameter_ne_zero F
  
  have hic : _root_.Desingularization.LogRegularModels.IsUnitIn R (F.embedding c) := by
    refine ⟨map_mem_of_liesOver F.embedding hoR hcu.1, (map_ne_zero F.embedding).mpr hcu.2.1, ?_⟩
    rw [← map_inv₀]
    exact map_mem_of_liesOver F.embedding hoR hcu.2.2
  have hext' : extendedIdeal F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R =
      _root_.Desingularization.LogRegularModels.spanIn R {F.embedding (c * g') * F.gradingElement ^ b} := by
    rw [hext]
    exact span_singleton_eq_of_isUnitIn_mul hic (by rw [map_mul]; ring)
  have hpow' := homogenizedIdeal_pow_eq_span hext' d
  rw [hpow'] at hpow
  set γ := F.embedding (c * g') * F.gradingElement ^ b with hγ
  have hγ0 : γ ≠ 0 := by
    refine mul_ne_zero ((map_ne_zero F.embedding).mpr (mul_ne_zero hcu.2.1 hg'0)) (pow_ne_zero _ hz)
  have hhmem : h ∈ _root_.Desingularization.LogRegularModels.spanIn R {γ ^ d} := by
    rw [hpow]; exact Submodule.subset_span rfl
  have hγmem : γ ^ d ∈ _root_.Desingularization.LogRegularModels.spanIn R {h} := by
    rw [← hpow]; exact Submodule.subset_span rfl
  obtain ⟨r, hr, hhr⟩ := mem_span_singleton_iff_exists.mp hhmem
  obtain ⟨r', hr', hγr⟩ := mem_span_singleton_iff_exists.mp hγmem
  have hγd0 : γ ^ d ≠ 0 := pow_ne_zero _ hγ0
  have hrr : r' * r = 1 := by
    have : γ ^ d = (r' * r) * γ ^ d := by
      calc γ ^ d = r' * h := hγr
        _ = r' * (r * γ ^ d) := by rw [← hhr]
        _ = (r' * r) * γ ^ d := by ring
    have h2 : (r' * r - 1) * γ ^ d = 0 := by rw [sub_mul, ← this]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hγd0)
  have hh0 : h ≠ 0 := by
    intro h0
    apply hγd0
    rw [hγr, h0, mul_zero]
  have hf : γ ^ d / h = r' := by
    rw [hγr, mul_div_assoc, div_self hh0, mul_one]
  refine ⟨γ ^ d / h, ?_, ?_, ?_⟩
  · apply le_normalize
    apply Algebra.subset_adjoin
    refine Or.inr ⟨γ ^ d, ⟨b * d, Nat.mul_le_mul_right d hbn, (c * g') ^ d, ⟨V.pow_mem hcs.1 d, fun R' hR' => ?_⟩, ?_⟩, rfl⟩
    · apply Submodule.subset_span
      refine ⟨fun _ => b, fun _ => hbn, ?_, fun _ => c * g', fun _ => hcs.2 R' hR', ?_⟩
      · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      · simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [hγ, mul_pow, ← pow_mul, map_pow]
  · rw [hf]
    refine ⟨hr', ?_, ?_⟩
    · intro h0; rw [h0, zero_mul] at hrr; exact zero_ne_one hrr
    · have : r'⁻¹ = r := inv_eq_of_mul_eq_one_right hrr
      rw [this]; exact hr
  · rw [GradedExtension.homogeneousPart.eq_1, F.mem_grading_iff]
    refine ⟨(c * g') ^ d / ∏ l, gg l, ?_⟩
    have hhe : h = F.embedding (∏ l, gg l) * F.gradingElement ^ (a * d) := by
      rw [hh, prod_map_mul_pow_eq, hsum, he]
    have hzp : F.gradingElement ^ (((b : ℤ) - a) * d) = F.gradingElement ^ (b * d) / F.gradingElement ^ (a * d) := by
      rw [sub_mul, zpow_sub₀ hz]
      norm_cast
    rw [hzp, hhe, hγ, map_div₀, map_pow, mul_pow, ← pow_mul]
    ring

end

end Desingularization.WeakFactorization.BirationalCobordism
