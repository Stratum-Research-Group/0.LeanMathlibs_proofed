import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_div {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact isUnitIn_mul hx (isUnitIn_inv hy)

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_of_isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R x := by
  refine ⟨hx, left_ne_zero_of_mul h.2.1, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm y, mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul h.2.1), mul_one]
  rw [this]; exact R.mul_mem hy h.2.2

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {u s : K} (hu : u ∈ R) (hs : s ∈ S) :
    u * s ∈ span R S := by
  have : (⟨u, hu⟩ : R) • s = u * s := rfl
  rw [span, SetLike.mem_coe, ← this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hs)

def unitFace (R : Subalgebra vk.integer K) {r m : ℕ} (e : Fin r → Kˣ) (t : Fin m → Fin r → kˣ) : Set (k × (Fin r → ℤ)) :=
  {q | q ∈ polytopeMonoid vk t ∧ q.1 ≠ 0 ∧ IsUnitIn R (monomialTerm e q)}

section
variable {R : Subalgebra vk.integer K} {r m r' m' : ℕ} {e : Fin r → Kˣ} {t : Fin m → Fin r → kˣ}
  {φ : (Fin r → ℤ) →+ (Fin r' → ℤ)} {b : Fin r' → Fin r → ℤ} {t' : Fin m' → Fin r' → kˣ}

theorem mul_mem_unitFace_iff (htR : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ R) : ∀ q ∈ polytopeMonoid vk t, ∀ q' ∈ polytopeMonoid vk t, q.1 ≠ 0 → q'.1 ≠ 0 →
    (((q.1 * q'.1, q.2 + q'.2) : k × (Fin r → ℤ)) ∈ unitFace R e t ↔ q ∈ unitFace R e t ∧ q' ∈ unitFace R e t) := by
  intro q hq q' hq' h0 h0'
  constructor
  · rintro ⟨-, -, hu⟩
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul] at hu
    exact ⟨⟨hq, h0, isUnitIn_of_isUnitIn_mul (htR q hq) (htR q' hq') hu⟩,
      ⟨hq', h0', isUnitIn_of_isUnitIn_mul (htR q' hq') (htR q hq) (by rw [mul_comm]; exact hu)⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hq hq', mul_ne_zero h0 h0', by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]; exact isUnitIn_mul h.2.2 h'.2.2⟩

theorem exists_monomialTerm_eq_mul_unitFace (hP1 : ∀ q' : k × (Fin r' → ℤ), q' ∈ polytopeMonoid vk t' ↔
      ∃ f ∈ unitFace R e t, ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t)
    {q' : k × (Fin r' → ℤ)} (hq' : q' ∈ polytopeMonoid vk t') :
    ∃ f ∈ unitFace R e t, ∃ z ∈ polytopeMonoid vk t, z = ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∧
      monomialTerm e z = monomialTerm (fun j => ∏ i, e i ^ b j i) q' * monomialTerm e f := by
  obtain ⟨f, hf, hz⟩ := (hP1 q').1 hq'
  refine ⟨f, hf, _, hz, rfl, ?_⟩
  rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_prod_zpow]
  exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul e (q'.1, ∑ j, q'.2 j • b j) f

theorem monomialTerm_mem_of_mem_polytopeMonoid (htR : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ R) (hP1 : ∀ q' : k × (Fin r' → ℤ), q' ∈ polytopeMonoid vk t' ↔
      ∃ f ∈ unitFace R e t, ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t)
    {q' : k × (Fin r' → ℤ)} (hq' : q' ∈ polytopeMonoid vk t') : monomialTerm (fun j => ∏ i, e i ^ b j i) q' ∈ R := by
  obtain ⟨f, hf, z, hz, -, hzt⟩ := exists_monomialTerm_eq_mul_unitFace hP1 hq'
  have h : monomialTerm (fun j => ∏ i, e i ^ b j i) q' = monomialTerm e z * (monomialTerm e f)⁻¹ := by
    rw [hzt, mul_assoc, mul_inv_cancel₀ hf.2.2.2.1, mul_one]
  rw [h]; exact R.mul_mem (htR z hz) hf.2.2.2.2

theorem isUnitIn_monomialTerm_of_inv_neg_mem (htR : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ R) (hP1 : ∀ q' : k × (Fin r' → ℤ), q' ∈ polytopeMonoid vk t' ↔
      ∃ f ∈ unitFace R e t, ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t)
    {q' : k × (Fin r' → ℤ)} (hq' : q' ∈ polytopeMonoid vk t') (h0 : q'.1 ≠ 0) (hinv : (q'.1⁻¹, -q'.2) ∈ polytopeMonoid vk t') :
    IsUnitIn R (monomialTerm (fun j => ∏ i, e i ^ b j i) q') :=
  ⟨monomialTerm_mem_of_mem_polytopeMonoid htR hP1 hq', Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero _ h0, by rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_inv]; exact monomialTerm_mem_of_mem_polytopeMonoid htR hP1 hinv⟩

theorem inv_neg_mem_polytopeMonoid_of_isUnitIn (hP1 : ∀ q' : k × (Fin r' → ℤ), q' ∈ polytopeMonoid vk t' ↔
      ∃ f ∈ unitFace R e t, ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t)
    {q' : k × (Fin r' → ℤ)} (hq' : q' ∈ polytopeMonoid vk t') (h0 : q'.1 ≠ 0) (hU : IsUnitIn R (monomialTerm (fun j => ∏ i, e i ^ b j i) q')) :
    (q'.1⁻¹, -q'.2) ∈ polytopeMonoid vk t' := by
  obtain ⟨f, hf, z, hz, hzdef, hzt⟩ := exists_monomialTerm_eq_mul_unitFace hP1 hq'
  have hzF : z ∈ unitFace R e t :=
    ⟨hz, by rw [hzdef]; exact mul_ne_zero h0 hf.2.1, by rw [hzt]; exact isUnitIn_mul hU hf.2.2⟩
  refine (hP1 _).2 ⟨z, hzF, ?_⟩
  have e1 : ((q'.1⁻¹ * z.1, ∑ j, (-q'.2) j • b j + z.2) : k × (Fin r → ℤ)) = f := by
    rw [hzdef]
    refine Prod.ext ?_ ?_
    · show q'.1⁻¹ * (q'.1 * f.1) = f.1
      rw [inv_mul_cancel_left₀ h0]
    · show ∑ j, (-q'.2) j • b j + (∑ j, q'.2 j • b j + f.2) = f.2
      simp [neg_smul, Finset.sum_neg_distrib]
  show ((q'.1⁻¹ * z.1, ∑ j, (-q'.2) j • b j + z.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t
  rw [e1]; exact hf.1

theorem exponent_eq_zero_of_inv_neg_mem (htR : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ R) (hb : ∀ j, φ (b j) = Pi.single j 1) (hP1 : ∀ q' : k × (Fin r' → ℤ), q' ∈ polytopeMonoid vk t' ↔
      ∃ f ∈ unitFace R e t, ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t)
    (hP2 : ∀ f ∈ unitFace R e t, φ f.2 = 0)
    {q' : k × (Fin r' → ℤ)} (hq' : q' ∈ polytopeMonoid vk t') (h0 : q'.1 ≠ 0) (hinv : (q'.1⁻¹, -q'.2) ∈ polytopeMonoid vk t') : q'.2 = 0 := by
  have hU := isUnitIn_monomialTerm_of_inv_neg_mem htR hP1 hq' h0 hinv
  obtain ⟨f, hf, z, hz, hzdef, hzt⟩ := exists_monomialTerm_eq_mul_unitFace hP1 hq'
  have hzF : z ∈ unitFace R e t :=
    ⟨hz, by rw [hzdef]; exact mul_ne_zero h0 hf.2.1, by rw [hzt]; exact isUnitIn_mul hU hf.2.2⟩
  have h2 := hP2 z hzF
  rw [hzdef] at h2
  have h3 : φ (∑ j, q'.2 j • b j + f.2) = 0 := h2
  rw [map_add, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.apply_sum_smul_eq_of_section φ b hb, hP2 f hf, add_zero] at h3
  exact h3

theorem exists_monomialTerm_mul_eq_of_unitFace (hb : ∀ j, φ (b j) = Pi.single j 1) (hP1 : ∀ q' : k × (Fin r' → ℤ), q' ∈ polytopeMonoid vk t' ↔
      ∃ f ∈ unitFace R e t, ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t)
    (hP3 : ∀ a, φ a = 0 → ∃ f₁ ∈ unitFace R e t, ∃ f₂ ∈ unitFace R e t, a = f₁.2 - f₂.2) (q : k × (Fin r → ℤ)) :
    ∃ f₁ ∈ unitFace R e t, ∃ f₂ ∈ unitFace R e t,
      monomialTerm (fun j => ∏ i, e i ^ b j i) (q.1 * f₂.1 / f₁.1, φ q.2) * monomialTerm e f₁ = monomialTerm e q * monomialTerm e f₂ ∧
      (q ∈ polytopeMonoid vk t → ((q.1 * f₂.1 / f₁.1, φ q.2) : k × (Fin r' → ℤ)) ∈ polytopeMonoid vk t') := by
  have h0 : φ (q.2 - ∑ j, φ q.2 j • b j) = 0 := by rw [map_sub, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.apply_sum_smul_eq_of_section φ b hb, sub_self]
  obtain ⟨f₁, hf₁, f₂, hf₂, he⟩ := hP3 _ h0
  have hpair : ((q.1 * f₂.1 / f₁.1 * f₁.1, ∑ j, φ q.2 j • b j + f₁.2) : k × (Fin r → ℤ)) = (q.1 * f₂.1, q.2 + f₂.2) := by
    refine Prod.ext (div_mul_cancel₀ _ hf₁.2.1) ?_
    show ∑ j, φ q.2 j • b j + f₁.2 = q.2 + f₂.2
    rw [sub_eq_sub_iff_add_eq_add.1 he, add_comm]
  refine ⟨f₁, hf₁, f₂, hf₂, ?_, fun hq => (hP1 _).2 ⟨f₁, hf₁, ?_⟩⟩
  · rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_prod_zpow, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]
    exact congrArg (monomialTerm e) hpair
  · show ((q.1 * f₂.1 / f₁.1 * f₁.1, ∑ j, φ q.2 j • b j + f₁.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t
    rw [hpair]; exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hq hf₂.1

theorem span_subset_of_subset_span {S T : Set K} (h : S ⊆ span R T) : span R S ⊆ span R T :=
  SetLike.coe_subset_coe.2 (Submodule.span_le.2 h)

theorem span_nonunit_monomialTerms_eq (htR : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ R) (hb : ∀ j, φ (b j) = Pi.single j 1) (hP1 : ∀ q' : k × (Fin r' → ℤ), q' ∈ polytopeMonoid vk t' ↔
      ∃ f ∈ unitFace R e t, ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t)
    (hP3 : ∀ a, φ a = 0 → ∃ f₁ ∈ unitFace R e t, ∃ f₂ ∈ unitFace R e t, a = f₁.2 - f₂.2) (Y : Set K) :
    span R ({f | ∃ q ∈ polytopeMonoid vk t, ¬ IsUnitIn R (monomialTerm e q) ∧ f = monomialTerm e q} ∪ Y) =
      span R ({f | ∃ q ∈ polytopeMonoid vk t', q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk t' ∧ f = monomialTerm (fun j => ∏ i, e i ^ b j i) q} ∪ Y) := by
  apply Set.Subset.antisymm
  · refine span_subset_of_subset_span ?_
    rintro s (⟨q, hq, hnu, rfl⟩ | hs)
    · by_cases h0 : q.1 = 0
      · rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_eq_zero e h0]; exact Submodule.zero_mem _
      · obtain ⟨f₁, hf₁, f₂, hf₂, hte, hmem⟩ := exists_monomialTerm_mul_eq_of_unitFace hb hP1 hP3 q
        have hq' := hmem hq
        have hne : q.1 * f₂.1 / f₁.1 ≠ 0 := div_ne_zero (mul_ne_zero h0 hf₂.2.1) hf₁.2.1
        have heq : monomialTerm e q = (monomialTerm e f₁ * (monomialTerm e f₂)⁻¹) * monomialTerm (fun j => ∏ i, e i ^ b j i) (q.1 * f₂.1 / f₁.1, φ q.2) := by
          rw [mul_right_comm, mul_comm (monomialTerm e f₁), hte, mul_assoc, mul_inv_cancel₀ hf₂.2.2.2.1, mul_one]
        have hnot : ((q.1 * f₂.1 / f₁.1)⁻¹, -φ q.2) ∉ polytopeMonoid vk t' := by
          intro hinv
          apply hnu
          have hU := isUnitIn_monomialTerm_of_inv_neg_mem htR hP1 hq' hne hinv
          rw [heq]; exact isUnitIn_mul (isUnitIn_mul hf₁.2.2 (isUnitIn_inv hf₂.2.2)) hU
        rw [heq]
        exact mul_mem_span (R.mul_mem hf₁.2.2.1 hf₂.2.2.2.2) (Or.inl ⟨_, hq', hne, hnot, rfl⟩)
    · exact Submodule.subset_span (Or.inr hs)
  · refine span_subset_of_subset_span ?_
    rintro s (⟨q', hq', h0, hninv, rfl⟩ | hs)
    · obtain ⟨f, hf, z, hz, -, hzt⟩ := exists_monomialTerm_eq_mul_unitFace hP1 hq'
      have heq : monomialTerm (fun j => ∏ i, e i ^ b j i) q' = (monomialTerm e f)⁻¹ * monomialTerm e z := by
        rw [hzt, mul_comm (monomialTerm (fun j => ∏ i, e i ^ b j i) q'), inv_mul_cancel_left₀ hf.2.2.2.1]
      have hnu : ¬ IsUnitIn R (monomialTerm e z) := by
        intro hU
        apply hninv
        refine inv_neg_mem_polytopeMonoid_of_isUnitIn hP1 hq' h0 ?_
        rw [heq]; exact isUnitIn_mul (isUnitIn_inv hf.2.2) hU
      rw [heq]
      exact mul_mem_span hf.2.2.2.2 (Or.inl ⟨z, hz, hnu, rfl⟩)
    · exact Submodule.subset_span (Or.inr hs)

end

theorem radical_subset_of_pow_mem_span {R : Subalgebra vk.integer K} {x y : K} {N : ℕ} (h : x ^ N ∈ span R {y}) :
    radical R {x} ⊆ radical R {y} := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n * N, ?_⟩
  change f ^ n ∈ Submodule.span R {x} at hn
  change x ^ N ∈ Submodule.span R {y} at h
  change f ^ (n * N) ∈ Submodule.span R {y}
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1 hn
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 h
  refine Submodule.mem_span_singleton.2 ⟨w ^ N * u, ?_⟩
  have hw' : (w : K) * x = f ^ n := hw
  have hu' : (u : K) * y = x ^ N := hu
  show ((w ^ N * u : R) : K) * y = f ^ (n * N)
  rw [pow_mul, ← hw', mul_pow, ← hu', Subalgebra.coe_mul, Subalgebra.coe_pow, mul_assoc]

theorem algebraMap_mem_of_isUnitIn {R : Subalgebra vk.integer K} {c₀ : k} (hc1 : vk c₀ < 1) (hcU : IsUnitIn R (algebraMap k K c₀)) (a : k) :
    algebraMap k K a ∈ R := by
  obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_pow_mul_mem_polytopeMonoid_of_valuation_lt_one hc1 (fun (_ : Fin 1) (_ : Fin 0) => (1 : kˣ)) (a, 0)
  have hc : vk (c₀ ^ n * a) ≤ 1 := by simpa using hn 0
  have he : algebraMap k K a = algebraMap k K (c₀ ^ n * a) * ((algebraMap k K c₀)⁻¹) ^ n := by
    rw [map_mul, map_pow, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hcU.2.1, one_pow, one_mul]
  rw [he]
  exact R.mul_mem (R.algebraMap_mem (⟨_, hc⟩ : vk.integer)) (R.pow_mem hcU.2.2 n)

def ExistsParametersWithUnitJacobian {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K)
  (A : Subalgebra vk.integer K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K)
  (W : Fin d → K) (a₀ : k × (Fin r → ℤ)), IsLogChart π A e Q y W a₀ → ∀ (p : Ideal A), p.IsPrime →
  ∀ (r' : ℕ) (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r' → Fin r → ℤ),
  Function.Surjective φ → (∀ j, φ (b j) = Pi.single j 1) →
  (∀ q ∈ Q, q.1 ≠ 0 → IsUnitIn (localizationAt A p) (monomialTerm e q) → φ q.2 = 0) →
  (∀ a, φ a = 0 → ∃ c₀ : k, c₀ ≠ 0 ∧ IsUnitIn (localizationAt A p) (monomialTerm e (c₀, a))) →
  ∃ (c' d' : ℕ) (y' : Fin c' → K) (W' : Fin d' → K), (∀ j, y' j ∈ localizationAt A p) ∧ (∀ j, W' j ∈ localizationAt A p) ∧
    nonunitsIn (localizationAt A p) = span (localizationAt A p)
      ({f | ∃ q ∈ Q, ¬ IsUnitIn (localizationAt A p) (monomialTerm e q) ∧ f = monomialTerm e q} ∪ Set.range y') ∧
    IsResidueTranscendenceBasis (localizationAt A p) W' ∧
    (∀ f ∈ localizationAt A p, ∃ q : MvPolynomial (Option (Fin d')) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f W') q ∈ nonunitsIn (localizationAt A p) ∧
      IsUnitIn (localizationAt A p) (MvPolynomial.aeval (fun o => Option.elim o f W') (MvPolynomial.pderiv none q))) ∧
    Algebra.trdeg k K = (r + c + d : ℕ) ∧
    ∃ h : (Fin r ⊕ Fin c ⊕ Fin d) ≃ (Fin r' ⊕ Fin c' ⊕ Fin d'),
      ∀ τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K, IsTaylorMap (k := k) e y W 1 τ →
        IsUnitIn (localizationAt A p) (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1)
          (reparametrizedCoordinates τ (fun j => ∏ i, e i ^ b j i) y' W' i)))

theorem radical_monomialTerm_eq_radical_uniformizer {R : Subalgebra vk.integer K} {r m : ℕ} {e : Fin r → Kˣ} {t : Fin m → Fin r → kˣ}
    (htR : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ R) {a₀ : k × (Fin r → ℤ)} (ha₀0 : a₀.1 ≠ 0)
    (hord : ∀ q ∈ polytopeMonoid vk t, q.1 ≠ 0 → ∃ n : ℕ, (a₀.1 ^ n / q.1, n • a₀.2 - q.2) ∈ polytopeMonoid vk t) :
    radical R {monomialTerm e a₀} = radical R {algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)} := by
  have hϖ0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)
  have hϖ1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)
  apply Set.Subset.antisymm
  · obtain ⟨n, hn⟩ := hord (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, 0) (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hϖ1.le) hϖ0
    refine radical_subset_of_pow_mem_span (N := n) ?_
    have h2 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul e (a₀.1 ^ n / Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, n • a₀.2 - 0) (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, 0)
    have h3 : ((a₀.1 ^ n / Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk * Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, n • a₀.2 - 0 + 0) : k × (Fin r → ℤ)) = (a₀.1 ^ n, n • a₀.2) := by
      rw [div_mul_cancel₀ _ hϖ0, sub_zero, add_zero]
    have h4 : monomialTerm e a₀ ^ n = monomialTerm e (a₀.1 ^ n / Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, n • a₀.2 - 0) * algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) := by
      rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_pow, ← h3, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)]; exact h2
    rw [h4]
    exact mul_mem_span (htR _ hn) rfl
  · obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_uniformizer_pow_mul_mem_polytopeMonoid (vk := vk) t (a₀.1⁻¹, -a₀.2)
    refine radical_subset_of_pow_mem_span (N := n) ?_
    have h2 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * a₀.1⁻¹, -a₀.2) a₀
    have h3 : ((Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * a₀.1⁻¹ * a₀.1, -a₀.2 + a₀.2) : k × (Fin r → ℤ)) = (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n, 0) := by
      rw [inv_mul_cancel_right₀ ha₀0, neg_add_cancel]
    have h4 : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n = monomialTerm e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n * a₀.1⁻¹, -a₀.2) * monomialTerm e a₀ := by
      rw [← map_pow, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const e, ← h3]; exact h2
    rw [h4]
    exact mul_mem_span (htR _ hn) rfl

theorem exists_logCoordinates_localizationAt (hC : ExistsParametersWithUnitJacobian vk) {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} {r c d m : ℕ} {e : Fin r → Kˣ}
    {t : Fin m → Fin r → kˣ} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hL : IsLogChart π A e (polytopeMonoid vk t) y W a₀) (p : Ideal A) (hp : p.IsPrime) {r' m' : ℕ}
    (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r' → Fin r → ℤ) (t' : Fin m' → Fin r' → kˣ)
    (hsurj : Function.Surjective φ) (hb : ∀ j, φ (b j) = Pi.single j 1)
    (hhor : m' = 0 → r' = 0 ∧ ∃ c₀ : k, vk c₀ < 1 ∧ (c₀, (0 : Fin r → ℤ)) ∈ unitFace (localizationAt A p) e t)
    (hP1 : ∀ q' : k × (Fin r' → ℤ), q' ∈ polytopeMonoid vk t' ↔
      ∃ f ∈ unitFace (localizationAt A p) e t, ((q'.1 * f.1, ∑ j, q'.2 j • b j + f.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t)
    (hP2 : ∀ f ∈ unitFace (localizationAt A p) e t, φ f.2 = 0)
    (hP3 : ∀ a, φ a = 0 → ∃ f₁ ∈ unitFace (localizationAt A p) e t, ∃ f₂ ∈ unitFace (localizationAt A p) e t, a = f₁.2 - f₂.2)
    (Φ : ∀ (r' m' : ℕ), (Fin m' → Fin r' → kˣ) → Prop) (hΦ : Φ r' m' t') :
    ∃ C : LogCoordinates (localizationAt A p) (π (localizationAt A p)), Φ C.r C.m C.t := by
  have hL' := hL
  obtain ⟨-, -, ⟨hPA, -⟩, -, ha₀, ha₀0, hord, hrad⟩ := hL'
  have hAR : A ≤ localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have htR : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ localizationAt A p := fun q hq =>
    hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))))
  have hker : ∀ q ∈ polytopeMonoid vk t, q.1 ≠ 0 → IsUnitIn (localizationAt A p) (monomialTerm e q) → φ q.2 = 0 :=
    fun q hq h0 hu => hP2 q ⟨hq, h0, hu⟩
  have hker2 : ∀ a, φ a = 0 → ∃ c₀ : k, c₀ ≠ 0 ∧ IsUnitIn (localizationAt A p) (monomialTerm e (c₀, a)) := by
    intro a h0
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hP3 a h0
    exact ⟨f₁.1 / f₂.1, div_ne_zero hf₁.2.1 hf₂.2.1, by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_div]; exact isUnitIn_div hf₁.2.2 hf₂.2.2⟩
  obtain ⟨c', d', y', W', hy', hW', hmax, hres, hsep, hdim, h, -⟩ :=
    hC K π A r c d e _ y W a₀ hL p hp r' φ b hsurj hb hker hker2
  have hcard : r' + c' + d' = r + c + d := by
    have := Fintype.card_congr h; simp at this; omega
  refine ⟨LogCoordinates.mk r' c' d' m' (fun j => ∏ i, e i ^ b j i) t' y' W' ?_
      (fun q hq h0 hinv => exponent_eq_zero_of_inv_neg_mem htR hb hP1 hP2 hq h0 hinv)
      (hmax.trans (span_nonunit_monomialTerms_eq htR hb hP1 hP3 _)) hres hsep (by rw [hdim, hcard])
      ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk), Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk),
        (hrad _ ⟨p, hp, rfl⟩).trans (radical_monomialTerm_eq_radical_uniformizer htR ha₀0 hord)⟩, hΦ⟩
  intro h0
  obtain ⟨hr, c₀, hc1, hcF⟩ := hhor h0
  have hcU : IsUnitIn (localizationAt A p) (algebraMap k K c₀) := by
    have := hcF.2.2; rwa [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const] at this
  exact ⟨hr, algebraMap_mem_of_isUnitIn hc1 hcU⟩

theorem pointsOfLogChartGood_of_existsParametersWithUnitJacobian (hM5 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.FaceCutOutByVertices.{u}) (hT : LogChartTaylorExistsUnique vk) (hC : ExistsParametersWithUnitJacobian vk) : PointsOfLogChartGood vk := by
  intro K _ _ π A r c d e Q y W a₀ hL R hR
  obtain ⟨p, hp, rfl⟩ := hR
  have hL' := hL
  obtain ⟨-, ⟨m, t, -, rfl⟩, ⟨hPA, -⟩, -, ha₀, ha₀0, hord, hrad⟩ := hL'
  have hAR : A ≤ localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have htR : ∀ q ∈ polytopeMonoid vk t, monomialTerm e q ∈ localizationAt A p := fun q hq =>
    hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))))
  obtain ⟨r', m', φ, b, t', hsurj, hb, hhor, hP1, hP2, hP3⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_quotient_polytopeMonoid_by_face hM5 t (unitFace (localizationAt A p) e t) (fun f hf => ⟨hf.1, hf.2.1⟩)
      ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, one_ne_zero, by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const, map_one]; exact isUnitIn_one _⟩ (mul_mem_unitFace_iff htR)
  have hker : ∀ q ∈ polytopeMonoid vk t, q.1 ≠ 0 → IsUnitIn (localizationAt A p) (monomialTerm e q) → φ q.2 = 0 :=
    fun q hq h0 hu => hP2 q ⟨hq, h0, hu⟩
  have hker2 : ∀ a, φ a = 0 → ∃ c₀ : k, c₀ ≠ 0 ∧ IsUnitIn (localizationAt A p) (monomialTerm e (c₀, a)) := by
    intro a h0
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hP3 a h0
    exact ⟨f₁.1 / f₂.1, div_ne_zero hf₁.2.1 hf₂.2.1, by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_div]; exact isUnitIn_div hf₁.2.2 hf₂.2.2⟩
  obtain ⟨c', d', y', W', hy', hW', hmax, hres, hsep, hdim, h, hdet⟩ :=
    hC K π A r c d e _ y W a₀ hL p hp r' φ b hsurj hb hker hker2
  have hcard : r' + c' + d' = r + c + d := by
    have := Fintype.card_congr h; simp at this; omega
  have hϖ0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)
  have hϖ1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)
  have hbdry := radical_monomialTerm_eq_radical_uniformizer (R := localizationAt A p) (e := e) htR ha₀0 hord
  refine ⟨LogCoordinates.mk r' c' d' m' (fun j => ∏ i, e i ^ b j i) t' y' W' ?_
      (fun q hq h0 hinv => exponent_eq_zero_of_inv_neg_mem htR hb hP1 hP2 hq h0 hinv)
      (hmax.trans (span_nonunit_monomialTerms_eq htR hb hP1 hP3 _)) hres hsep (by rw [hdim, hcard])
      ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, hϖ0, hϖ1, (hrad _ ⟨p, hp, rfl⟩).trans hbdry⟩, φ, hsurj, ?_, ?_, hker, hker2, ?_,
      exists_isReparametrization_of_isUnitIn_det hT hL p b y' W' hy' hW' h hdet⟩
  · intro h0
    obtain ⟨hr, c₀, hc1, hcF⟩ := hhor h0
    have hcU : IsUnitIn (localizationAt A p) (algebraMap k K c₀) := by
      have := hcF.2.2; rwa [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const] at this
    exact ⟨hr, algebraMap_mem_of_isUnitIn hc1 hcU⟩
  · intro q hq h0
    obtain ⟨f₁, hf₁, f₂, hf₂, hte, hmem⟩ := exists_monomialTerm_mul_eq_of_unitFace hb hP1 hP3 q
    have hne : q.1 * f₂.1 / f₁.1 ≠ 0 := div_ne_zero (mul_ne_zero h0 hf₂.2.1) hf₁.2.1
    refine ⟨(q.1 * f₂.1 / f₁.1, φ q.2), hmem hq, hne, rfl, ?_⟩
    show IsUnitIn _ (monomialTerm e q / monomialTerm (fun j => ∏ i, e i ^ b j i) (q.1 * f₂.1 / f₁.1, φ q.2))
    rw [(div_eq_div_iff (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero _ hne) hf₂.2.2.2.1).2 (by rw [mul_comm (monomialTerm e f₁), hte])]
    exact isUnitIn_div hf₁.2.2 hf₂.2.2
  · intro q' hq' h0
    obtain ⟨f, hf, z, hz, hzdef, hzt⟩ := exists_monomialTerm_eq_mul_unitFace hP1 hq'
    have hz0 : z.1 ≠ 0 := by rw [hzdef]; exact mul_ne_zero h0 hf.2.1
    refine ⟨z, hz, f, hf.1, hz0, hf.2.1, hf.2.2, ?_⟩
    show IsUnitIn _ (monomialTerm (fun j => ∏ i, e i ^ b j i) q' * monomialTerm e f / monomialTerm e z)
    rw [← hzt, div_self (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero _ hz0)]
    exact isUnitIn_one _
  · intro a
    obtain ⟨f₁, hf₁, f₂, hf₂, hte, -⟩ := exists_monomialTerm_mul_eq_of_unitFace hb hP1 hP3 ((1 : k), a)
    have hne : (1 : k) * f₂.1 / f₁.1 ≠ 0 := div_ne_zero (mul_ne_zero one_ne_zero hf₂.2.1) hf₁.2.1
    have hm1 : monomialTerm e ((1 : k), a) = laurentMonomial e a := by
      show algebraMap k K 1 * laurentMonomial e a = laurentMonomial e a
      rw [map_one, one_mul]
    rw [hm1] at hte
    refine ⟨(1 : k) * f₂.1 / f₁.1, hne, ?_⟩
    show IsUnitIn _ (laurentMonomial e a / monomialTerm (fun j => ∏ i, e i ^ b j i) ((1 : k) * f₂.1 / f₁.1, φ a))
    rw [(div_eq_div_iff (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero _ hne) hf₂.2.2.2.1).2 (by rw [mul_comm (monomialTerm e f₁)]; exact hte.symm)]
    exact isUnitIn_div hf₁.2.2 hf₂.2.2
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
