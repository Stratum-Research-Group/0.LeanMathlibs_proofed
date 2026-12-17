import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionLocalUniformization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def awaySubalgebra (S : Subalgebra k K) (b : K) (hb : b ∈ S) : Subalgebra k K where
  carrier := {f | ∃ m : ℕ, b ^ m * f ∈ S}
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', ?_⟩
    have : b ^ (m + m') * (x * y) = (b ^ m * x) * (b ^ m' * y) := by ring
    rw [this]; exact S.mul_mem hm hm'
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', ?_⟩
    have : b ^ (m + m') * (x + y) = b ^ m' * (b ^ m * x) + b ^ m * (b ^ m' * y) := by ring
    rw [this]
    exact S.add_mem (S.mul_mem (S.pow_mem hb _) hm) (S.mul_mem (S.pow_mem hb _) hm')
  algebraMap_mem' := fun r => ⟨0, by rw [pow_zero, one_mul]; exact S.algebraMap_mem r⟩

theorem exists_mul_mem_of_finset (S : Subalgebra k K) (hS : IsFractionSubalgebra S) (s : Finset K) :
    ∃ b ∈ S, b ≠ 0 ∧ ∀ g ∈ s, b * g ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, one_ne_zero, fun g hg => absurd hg (Finset.notMem_empty g)⟩
  | insert x s _ ih =>
    obtain ⟨b, hb, hb0, hbs⟩ := ih
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hS x
    refine ⟨b * q, S.mul_mem hb hq, mul_ne_zero hb0 hq0, fun g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · have : b * q * (p / q) = b * p := by field_simp
      rw [this]; exact S.mul_mem hb hp
    · have : b * q * g = q * (b * g) := by ring
      rw [this]; exact S.mul_mem hq (hbs g hg)

theorem exists_pow_mul_mem_of_fg (A S : Subalgebra k K) (hA : A.FG) (hS : IsFractionSubalgebra S) :
    ∃ b ∈ S, b ≠ 0 ∧ ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S := by
  obtain ⟨s, rfl⟩ := hA
  obtain ⟨b, hb, hb0, hbs⟩ := exists_mul_mem_of_finset S hS s
  refine ⟨b, hb, hb0, fun f hf => ?_⟩
  have hle : Algebra.adjoin k (s : Set K) ≤ awaySubalgebra S b hb :=
    Algebra.adjoin_le fun g hg => ⟨1, by rw [pow_one]; exact hbs g hg⟩
  exact hle hf

variable {η : SeminormPoint k K}

theorem isMonomial_mul (C : LogRegularLocalRing η) {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨a, ha1, ha2, ha3⟩ := hf
  obtain ⟨b, hb1, hb2, hb3⟩ := hg
  have hx : ∀ i, C.x i ≠ 0 := C.x_ne
  have hprod : (∏ i, C.x i ^ (a i + b i)) = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ b i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _
  have hPa : (∏ i, C.x i ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)
  have hPb : (∏ i, C.x i ^ b i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)
  have he : f * g / ∏ i, C.x i ^ (a + b) i = (f / ∏ i, C.x i ^ a i) * (g / ∏ i, C.x i ^ b i) := by
    simp only [Pi.add_apply]; rw [hprod]; field_simp
  refine ⟨a + b, ?_, ?_, ?_⟩ <;> rw [he]
  · exact C.R.mul_mem ha1 hb1
  · exact mul_ne_zero ha2 hb2
  · rw [mul_inv]; exact C.R.mul_mem ha3 hb3

theorem isMonomial_pow (C : LogRegularLocalRing η) {f : K} (hf : C.IsMonomial f) (m : ℕ) : C.IsMonomial (f ^ m) := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [pow_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, div_one]
    exact ⟨C.R.one_mem, one_ne_zero, by rw [inv_one]; exact C.R.one_mem⟩
  | succ m ih => rw [pow_succ]; exact isMonomial_mul C ih hf

theorem hasMonomialDenominators_of_isMonomial_denominator (C : LogRegularLocalRing η) {A S : Subalgebra k K} (hA : C.HasMonomialDenominators A) (hSR : S ≤ C.R) {b : K} (hb : b ∈ S)
    (hbM : C.IsMonomial b) (hbA : ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S) : C.HasMonomialDenominators S := by
  refine ⟨hSR, fun f hf => ?_⟩
  obtain ⟨c, hc, hcM, hfc⟩ := hA.2 f hf
  obtain ⟨m₁, hm₁⟩ := hbA c hc
  obtain ⟨m₂, hm₂⟩ := hbA _ hfc
  have hup : ∀ {x : K} {m : ℕ}, b ^ m * x ∈ S → ∀ m', m ≤ m' → b ^ m' * x ∈ S := by
    intro x m hx m' hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, mul_comm (b ^ m), mul_assoc]; exact S.mul_mem (S.pow_mem hb _) hx
  refine ⟨b ^ (m₁ + m₂) * c, hup hm₁ _ (Nat.le_add_right _ _), isMonomial_mul C (isMonomial_pow C hbM _) hcM, ?_⟩
  have : f * (b ^ (m₁ + m₂) * c) = b ^ (m₁ + m₂) * (f * c) := by ring
  rw [this]; exact hup hm₂ _ (Nat.le_add_left _ _)

section
variable {η : SeminormPoint k K} {K' : Type u} [Field K'] [Algebra k K'] {s : ℕ}
theorem isUnitIn_of_toFun_eq_one {R : Subalgebra k K} (hc : η.HasCenterOn R) {f : K} (hf : f ∈ R) (h1 : η.v f = 1) : IsUnitIn R f := by
  by_contra h
  have := ((hc.2 f hf).2).2 h
  rw [h1] at this; exact lt_irrefl _ this

theorem hasCenter_comap {η' : SeminormPoint k K'} {i : K →ₐ[k] K'} (hr : BallAppending.IsRestriction i η' η) {R' : Subalgebra k K'}
    (hc : η'.HasCenterOn R') : η.HasCenterOn (R'.comap i) := by
  have hU : ∀ f, IsUnitIn (R'.comap i) f ↔ IsUnitIn R' (i f) := by
    intro f
    simp only [IsUnitIn, Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero_iff i i.injective]
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hc.1 hf
  · rw [hU, hr.2]; exact hc.2 (i f) hf

theorem pow_mul_mem_adjoin_of_pow_mul_mem {i : K →ₐ[k] K'} {v : Fin s → K'} {A S : Subalgebra k K} {b : K} (hb : b ∈ S)
    (hbA : ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S) :
    ∀ f ∈ Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v), ∃ m : ℕ,
      (i b) ^ m * f ∈ Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v) := by
  set S' := Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)
  have hb' : i b ∈ S' := Algebra.subset_adjoin (Or.inl ⟨b, hb, rfl⟩)
  have hle : Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v) ≤ awaySubalgebra S' (i b) hb' := by
    refine Algebra.adjoin_le ?_
    rintro y (⟨f, hf, rfl⟩ | ⟨c, rfl⟩)
    · obtain ⟨m, hm⟩ := hbA f hf
      exact ⟨m, by rw [← map_pow, ← map_mul]; exact Algebra.subset_adjoin (Or.inl ⟨_, hm, rfl⟩)⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)⟩
  exact fun f hf => hle hf

theorem isConstantCoeffSection_of_isExtensionFixing {σ : Type} {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) {α : K → MvPowerSeries σ K}
    (hα : BallFamilies.IsConstantCoeffSection α) (α' : BallFamilies.PowerSeriesHom k K' σ) (hE : IsExtensionFixing i v α α') : BallFamilies.IsConstantCoeffSection α' := by
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
  have hi : ∀ f, constantCoeff (α' (i f)) = i f := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, hE.1, coeff_zero_eq_constantCoeff_apply, hα]
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, rfl⟩ | ⟨b, rfl⟩
    · exact hi f
    · rw [hE.2, constantCoeff_C]
  | algebraMap c => rw [← i.commutes]; exact hi _
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | inv x _ hx =>
    have := map_inv₀ ((constantCoeff : MvPowerSeries σ K' →+* K').comp (α' : K' →+* MvPowerSeries σ K')) x
    exact this.trans (congrArg _ hx)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
