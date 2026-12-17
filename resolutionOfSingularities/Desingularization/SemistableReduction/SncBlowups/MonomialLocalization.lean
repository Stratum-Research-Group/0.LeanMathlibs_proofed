import Desingularization.SemistableReduction.SncBlowups.MonomialElements
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_C {σ : Type} {Z : Subalgebra k K} {a : K} (ha : a ∈ Z) : HasCoeffsIn (Z : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact Z.zero_mem

theorem hasCoeffsIn_mul {σ : Type} {Z : Subalgebra k K} {a b : MvPowerSeries σ K} (ha : HasCoeffsIn (Z : Set K) a)
    (hb : HasCoeffsIn (Z : Set K) b) : HasCoeffsIn (Z : Set K) (a * b) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun q _ => Subalgebra.mul_mem _ (ha _) (hb _)

def seriesCoeffSubalgebra {σ : Type} (Z : Subalgebra k K) (τ : SeriesAlgHom k K σ) : Subalgebra k K where
  carrier := {f | HasCoeffsIn (Z : Set K) (τ f)}
  mul_mem' := by
    intro a b ha hb; simp only [Set.mem_setOf_eq, map_mul]; exact hasCoeffsIn_mul ha hb
  add_mem' := by
    intro a b ha hb d; simp only [Set.mem_setOf_eq, map_add]; exact Z.add_mem (ha d) (hb d)
  algebraMap_mem' := by
    intro c; simp only [Set.mem_setOf_eq, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    exact hasCoeffsIn_C (Z.algebraMap_mem c)

theorem mem_seriesCoeffSubalgebra {σ : Type} {Z : Subalgebra k K} {τ : SeriesAlgHom k K σ} {f : K} : f ∈ seriesCoeffSubalgebra Z τ ↔ HasCoeffsIn (Z : Set K) (τ f) :=
  Iff.rfl

theorem inv_mem_seriesCoeffSubalgebra (hS : CoeffSpanProperties k) {σ : Type} {Z : Subalgebra k K} {τ : SeriesAlgHom k K σ} (hτ : IsDeformation τ) {f : K}
    (hf : f ∈ seriesCoeffSubalgebra Z τ) (hu : Desingularization.LogRegularModels.IsUnitIn Z f) : f⁻¹ ∈ seriesCoeffSubalgebra Z τ := by
  have h := hS.coefIn_inv (R := Z) (F := τ f) hf (by rw [hτ f]; exact hu)
  have h1 : τ f * τ f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one]
  have e : τ f⁻¹ = (τ f)⁻¹ := by
    calc τ f⁻¹ = (τ f)⁻¹ * (τ f * τ f⁻¹) := by rw [← mul_assoc, mul_comm (τ f)⁻¹, h.2, one_mul]
      _ = (τ f)⁻¹ := by rw [h1, mul_one]
  show HasCoeffsIn (Z : Set K) (τ f⁻¹)
  rw [e]
  exact h.1

theorem le_of_mem_spec_of_inv_mem (hB : SubalgebraSpectrumProperties k) {D R Z T : Subalgebra k K} (hRsp : R ∈ Desingularization.LogRegularModels.spec D) (hRZ : R ≤ Z) (hDT : D ≤ T)
    (hinv : ∀ f ∈ T, Desingularization.LogRegularModels.IsUnitIn Z f → f⁻¹ ∈ T) : R ≤ T := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := ((hB.spec_iff).1 hRsp).2.2 x hx
  rw [div_eq_mul_inv]
  exact T.mul_mem (hDT ha) (hinv b (hDT hb) (isUnitIn_of_le hRZ hbu))

section
variable (hR : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η)

def monomialLocalization (B : Subalgebra k K) : Subalgebra k K where
  carrier := {g | ∃ β ∈ B, C.IsMonomial β ∧ g * β ∈ B}
  mul_mem' := by
    rintro a b ⟨β₁, h₁, m₁, e₁⟩ ⟨β₂, h₂, m₂, e₂⟩
    refine ⟨β₁ * β₂, B.mul_mem h₁ h₂, isMonomial_mul hR C m₁ m₂, ?_⟩
    have : a * b * (β₁ * β₂) = (a * β₁) * (b * β₂) := by ring
    rw [this]; exact B.mul_mem e₁ e₂
  add_mem' := by
    rintro a b ⟨β₁, h₁, m₁, e₁⟩ ⟨β₂, h₂, m₂, e₂⟩
    refine ⟨β₁ * β₂, B.mul_mem h₁ h₂, isMonomial_mul hR C m₁ m₂, ?_⟩
    have : (a + b) * (β₁ * β₂) = (a * β₁) * β₂ + (b * β₂) * β₁ := by ring
    rw [this]; exact B.add_mem (B.mul_mem e₁ h₂) (B.mul_mem e₂ h₁)
  algebraMap_mem' := by
    intro c; exact ⟨1, B.one_mem, isMonomial_of_isUnitIn C (isUnitIn_one _), by rw [mul_one]; exact B.algebraMap_mem c⟩

theorem inv_mem_monomialLocalization (B : Subalgebra k K) {f : K} (hf : f ∈ monomialLocalization hR C B) (hu : Desingularization.LogRegularModels.IsUnitIn C.R f) : f⁻¹ ∈ monomialLocalization hR C B := by
  obtain ⟨β, hβ, mβ, e⟩ := hf
  refine ⟨f * β, e, isMonomial_unit_mul C hu mβ, ?_⟩
  rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  exact hβ

theorem hasMonomialDenominators_of_le {B R : Subalgebra k K} (hRg : R ≤ monomialLocalization hR C B) (hden : C.HasMonomialDenominators R) (hBC : B ≤ C.R) : C.HasMonomialDenominators B := by
  refine ⟨hBC, fun f hf => ?_⟩
  obtain ⟨b₁, hb₁, m₁, e₁⟩ := hden.2 f hf
  obtain ⟨β₂, h₂, m₂, e₂⟩ := hRg hb₁
  obtain ⟨β₁, h₁, mβ₁, e₃⟩ := hRg e₁
  refine ⟨b₁ * β₂ * β₁, B.mul_mem e₂ h₁, isMonomial_mul hR C (isMonomial_mul hR C m₁ m₂) mβ₁, ?_⟩
  have : f * (b₁ * β₂ * β₁) = f * b₁ * β₁ * β₂ := by ring
  rw [this]
  exact B.mul_mem e₃ h₂
end

theorem isUnitIn_prod_zpow {R : Subalgebra k K} {ι : Type} (s : Finset ι) (y : ι → K) (a : ι → ℤ) (h : ∀ l ∈ s, Desingularization.LogRegularModels.IsUnitIn R (y l)) :
    Desingularization.LogRegularModels.IsUnitIn R (∏ l ∈ s, y l ^ a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one _
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact isUnitIn_mul (isUnitIn_zpow (h b (Finset.mem_insert_self b s)) _) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem isUnitIn_of_isMonomial {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) {Z : Subalgebra k K} (hle : C.R ≤ Z) (hx : ∀ l, Desingularization.LogRegularModels.IsUnitIn Z (C.x l)) {b : K}
    (hb : C.IsMonomial b) : Desingularization.LogRegularModels.IsUnitIn Z b := by
  obtain ⟨a, ha⟩ := hb
  have e : b = (b / ∏ i, C.x i ^ a i) * ∏ i, C.x i ^ a i := (div_mul_cancel₀ _ (prod_monomialCoord_zpow_ne_zero C a)).symm
  rw [e]
  exact isUnitIn_mul (isUnitIn_of_le hle ha) (isUnitIn_prod_zpow _ _ _ fun l _ => hx l)

theorem le_away (z : Subalgebra k K) (p : K) : z ≤ away z p := fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (z : Subalgebra k K) (p : K) : p⁻¹ ∈ away z p := Algebra.subset_adjoin (Or.inr rfl)

theorem isUnitIn_away_of_mem_monomials {z : Subalgebra k K} {p m : K} (hp0 : p ≠ 0) (hm : m ∈ Desingularization.LogRegularModels.monomials (Cubes.principalIdeal p) z) : Desingularization.LogRegularModels.IsUnitIn (away z p) m := by
  obtain ⟨hmz, hm0, hsub⟩ := hm
  have hp : p ∈ Cubes.principalIdeal p z := Submodule.subset_span (Set.mem_singleton p)
  obtain ⟨_, n, hn⟩ := hsub hp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show p ^ n ∈ Submodule.span z {m} from hn)
  simp only [Subalgebra.smul_def, smul_eq_mul] at hc
  refine ⟨le_away z p hmz, hm0, ?_⟩
  have e : m⁻¹ = (c : K) * p⁻¹ ^ n := by
    have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp0
    have hc0 : (c : K) ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hc
      exact hpn hc.symm
    rw [inv_pow, ← hc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [e]
  exact (away z p).mul_mem (le_away z p c.2) ((away z p).pow_mem (inv_mem_away z p) n)

theorem mem_monomials_of_eq_mul {z : Subalgebra k K} {p m c : K} (hm : m ∈ z) (hm0 : m ≠ 0) (hc : c ∈ z) (e : p = m * c) :
    m ∈ Desingularization.LogRegularModels.monomials (Cubes.principalIdeal p) z := by
  refine ⟨hm, hm0, fun f hf => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span z {p} from hf)
  rw [Subalgebra.smul_def, e]
  refine ⟨z.mul_mem a.2 (z.mul_mem hm hc), 1, ?_⟩
  rw [pow_one]
  show _ ∈ Submodule.span z {m}
  refine Submodule.mem_span_singleton.2 ⟨a * ⟨c, hc⟩, ?_⟩
  rw [Subalgebra.smul_def]
  push_cast
  ring
end Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
