import Desingularization.WeakFactorization.Cobordism.DegreeCharts.RatiosAndLocalization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Cobordism.DegreeCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem div_mem_of_mem_spanIn {R T : Subalgebra k L} (hRT : R ≤ T) {G : Set L} {c : L} (hG : ∀ t ∈ G, t / c ∈ T) {f : L}
    (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R G) : f / c ∈ T := by
  have hf' : f ∈ Submodule.span R G := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_div]; exact T.add_mem hx hy
  | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact T.mul_mem (hRT r.2) hx

theorem monomial_ratio_neg_exponent (p X G : L) (hp : p ≠ 0) (hG : G ≠ 0) (n a b : ℕ) (hb : b ≤ n) (ha : a ≤ n) :
    X * p ^ ((-1 : ℤ) * (b : ℤ)) / (G * p ^ ((-1 : ℤ) * ((n - a : ℕ) : ℤ))) = X * p ^ (n - b) / (G * p ^ a) := by
  have key : p ^ ((-1 : ℤ) * (b : ℤ)) * p ^ a = p ^ (n - b) * p ^ ((-1 : ℤ) * ((n - a : ℕ) : ℤ)) := by
    rw [← zpow_natCast p a, ← zpow_natCast p (n - b), ← zpow_add₀ hp, ← zpow_add₀ hp]
    congr 1
    rw [Nat.cast_sub hb, Nat.cast_sub ha]
    ring
  rw [div_eq_div_iff (mul_ne_zero hG (zpow_ne_zero _ hp)) (mul_ne_zero hG (pow_ne_zero _ hp))]
  calc X * p ^ ((-1 : ℤ) * (b : ℤ)) * (G * p ^ a)
      = X * G * (p ^ ((-1 : ℤ) * (b : ℤ)) * p ^ a) := by ring
    _ = X * G * (p ^ (n - b) * p ^ ((-1 : ℤ) * ((n - a : ℕ) : ℤ))) := by rw [key]
    _ = X * p ^ (n - b) * (G * p ^ ((-1 : ℤ) * ((n - a : ℕ) : ℤ))) := by ring

theorem zpow_neg_mul_split (p : L) (hp : p ≠ 0) (b b₀ : ℕ) (hb : b₀ ≤ b) :
    p ^ ((-1 : ℤ) * (b : ℤ)) = p ^ ((-1 : ℤ) * (b₀ : ℤ)) * (p⁻¹) ^ (b - b₀) := by
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hp]
  congr 1
  rw [Nat.cast_sub hb]
  ring

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem pow_ideal_eq_spanIn_singleton (H : _root_.Desingularization.WeakFactorization.BirationalCobordism.CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {d : ℕ} (hd : 0 < d) (a : Fin d → ℕ) (ha : ∀ l, a l ≤ a₀ + b₀ + 1) (g : Fin d → K)
    (hg : ∀ l, g l ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l))) (hg0 : ∀ l, g l ≠ 0) {R' : Subalgebra k L}
    (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R')
    (hA0 : degreeChart F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) ≤ R')
    {R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec V) (o : _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver F.embedding R' R) :
    Desingularization.SemistableReduction.BallPresentations.powIdeal (_root_.Desingularization.WeakFactorization.BirationalCobordism.extendedIdeal F.embedding F.gradingElement Y (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1)) d R' =
      _root_.Desingularization.LogRegularModels.spanIn R' {∏ l, (F.embedding (g l) * F.gradingElement ^ a l)} := by
  have hz : F.gradingElement ≠ 0 := fun h0 => F.transcendental (h0 ▸ isAlgebraic_zero)
  have hl0 : ∀ l, F.embedding (g l) * F.gradingElement ^ a l ≠ 0 :=
    fun l => mul_ne_zero ((map_ne_zero _).2 (hg0 l)) (pow_ne_zero _ hz)
  have hratio : ∀ {c : ℕ}, c ≤ a₀ + b₀ + 1 → ∀ {x : K},
      x ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R →
      ∀ l, F.embedding x * F.gradingElement ^ c / (F.embedding (g l) * F.gradingElement ^ a l) ∈ R' :=
    fun hc _ hx l => ratio_mem_of_degreeChart_le H hV hVY a ha g hg hg0 l hR hA0 o.1 hc hx
  have hgR : ∀ l, g l ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l) R :=
    fun l => (hg l).2 R hR
  obtain ⟨l₀, -⟩ : ∃ l : Fin d, True := ⟨⟨0, hd⟩, trivial⟩
  have hspan : Submodule.span R' (_root_.Desingularization.WeakFactorization.BirationalCobordism.extendedIdeal F.embedding F.gradingElement Y (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R') =
      R' ∙ (F.embedding (g l₀) * F.gradingElement ^ a l₀) := by
    show Submodule.span R' ((Submodule.span R' _ : Submodule R' L) : Set L) = _
    rw [Submodule.span_eq]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f ⟨c, hc, R₁, hR₁, o₁, x, hx, rfl⟩
      have hc' : c ≤ a₀ + b₀ + 1 := hc
      obtain rfl := base_unique H.is_variety F.embedding hloc (hVY hR) hR₁ o o₁
      show _ ∈ _root_.Desingularization.LogRegularModels.spanIn R' {_}
      rw [mem_spanIn_singleton_iff (hl0 l₀), one_mul, zpow_natCast]
      exact hratio hc' hx l₀
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      apply Submodule.subset_span
      exact ⟨a l₀, ha l₀, R, hVY hR, o, g l₀, hgR l₀, by rw [one_mul, zpow_natCast]⟩
  have r1 : (F.embedding (g l₀) * F.gradingElement ^ a l₀) ^ d / ∏ l, (F.embedding (g l) * F.gradingElement ^ a l) ∈ R' := by
    rw [← Fin.prod_const d, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => hratio (ha l₀) (hgR l₀) l
  have r2 : (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) / (F.embedding (g l₀) * F.gradingElement ^ a l₀) ^ d ∈ R' := by
    rw [← Fin.prod_const d, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => hratio (ha l) (hgR l) l₀
  show ((Submodule.span R' _ ^ d : Submodule R' L) : Set L) = _
  rw [hspan, span_singleton_pow]
  exact spanIn_singleton_eq_of_ratios (pow_ne_zero _ (hl0 l₀)) (Finset.prod_ne_zero_iff.2 fun l _ => hl0 l) r1 r2

theorem degreeChart_le {V : Subalgebra k K} (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {d : ℕ} {R' : Subalgebra k L} {R : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec V) (o : _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver F.embedding R' R) {h : L} (hh : h ≠ 0)
    (hP : Desingularization.SemistableReduction.BallPresentations.powIdeal (_root_.Desingularization.WeakFactorization.BirationalCobordism.extendedIdeal F.embedding F.gradingElement Y (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1)) d R' = _root_.Desingularization.LogRegularModels.spanIn R' {h}) :
    degreeChart F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d h ≤ R' := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨f, hf, rfl⟩)
  · obtain ⟨p, -, rfl⟩ := hR
    have hVR : V ≤ _root_.Desingularization.LogRegularModels.localizationAt V p :=
      fun y hy => Algebra.subset_adjoin (Or.inl hy)
    exact o.1 (Subalgebra.map_mono hVR hx)
  · have hmem := mem_pow_of_mem_homogeneousPart (F := F) (Y := Y) (a₀ := a₀) (b₀ := b₀) hVY hR o hf
    rw [hP] at hmem
    exact (mem_spanIn_singleton_iff hh).1 hmem

theorem parameter_or_inv_mem_degreeChart (H : _root_.Desingularization.WeakFactorization.BirationalCobordism.CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {d : ℕ} (hd : 0 < d)
    (a : Fin d → ℕ) (ha : ∀ l, a l ≤ a₀ + b₀ + 1) (g : Fin d → K)
    (hg : ∀ l, g l ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l))) (hg0 : ∀ l, g l ≠ 0) :
    F.gradingElement ∈ degreeChart F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) ∨
    F.gradingElement⁻¹ ∈ degreeChart F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) := by
  have hz : F.gradingElement ≠ 0 := fun h0 => F.transcendental (h0 ▸ isAlgebraic_zero)
  obtain ⟨l₀, -⟩ : ∃ l : Fin d, True := ⟨⟨0, hd⟩, trivial⟩
  have hgi : F.embedding (g l₀) ≠ 0 := (map_ne_zero _).2 (hg0 l₀)
  have hsec := hg l₀
  by_cases hle : a l₀ ≤ a₀
  · left
    have hc : a l₀ + 1 ≤ a₀ + b₀ + 1 := by omega
    have hs : g l₀ ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V
        (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l₀ + 1)) := by
      refine ⟨hsec.1, fun R hR => ?_⟩
      have h1 := hsec.2 R hR
      have hRY := hVY hR
      simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals, Set.mem_inter_iff] at h1 ⊢
      refine ⟨ideals_mono H.monomial_at_zero (Nat.le_succ _) hRY h1.1, ?_⟩
      rw [H.generates_at_infinity (a₀ + b₀ + 1 - (a l₀ + 1)) (by omega) R hRY]
      rw [H.generates_at_infinity (a₀ + b₀ + 1 - a l₀) (by omega) R hRY] at h1
      exact h1.2
    have := ratio_mem_degreeChart F.embedding hz V _ (a₀ + b₀ + 1) d a ha g hg hg0 l₀ hc hs
    convert this using 1
    rw [eq_div_iff (mul_ne_zero hgi (pow_ne_zero _ hz)), pow_succ]
    ring
  · right
    have hc : a l₀ - 1 ≤ a₀ + b₀ + 1 := by have := ha l₀; omega
    have hs : g l₀ ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V
        (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l₀ - 1)) := by
      refine ⟨hsec.1, fun R hR => ?_⟩
      have h1 := hsec.2 R hR
      have hRY := hVY hR
      simp only [_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals, Set.mem_inter_iff] at h1 ⊢
      refine ⟨?_, ideals_mono H.monomial_at_infinity (show a₀ + b₀ + 1 - a l₀ ≤ a₀ + b₀ + 1 - (a l₀ - 1) by omega) hRY h1.2⟩
      rw [H.generates_at_zero (a l₀ - 1) (by omega) R hRY]
      rw [H.generates_at_zero (a l₀) (by omega) R hRY] at h1
      exact h1.1
    have := ratio_mem_degreeChart F.embedding hz V _ (a₀ + b₀ + 1) d a ha g hg hg0 l₀ hc hs
    convert this using 1
    have e : F.gradingElement ^ a l₀ = F.gradingElement ^ (a l₀ - 1) * F.gradingElement := by
      rw [← pow_succ]; congr 1; omega
    rw [eq_div_iff (mul_ne_zero hgi (pow_ne_zero _ hz)), e]
    field_simp

end
end Desingularization.WeakFactorization.Cobordism.DegreeCharts
