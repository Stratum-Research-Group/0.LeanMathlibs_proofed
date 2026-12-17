import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MonomialsAndUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_C {σ : Type} {Z : Subalgebra vk.integer K} {a : K} (ha : a ∈ Z) : HasCoeffsIn (Z : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_C]; split_ifs
  · exact ha
  · exact Z.zero_mem

theorem hasCoeffsIn_mul {σ : Type} {Z : Subalgebra vk.integer K} {a b : MvPowerSeries σ K} (ha : HasCoeffsIn (Z : Set K) a)
    (hb : HasCoeffsIn (Z : Set K) b) : HasCoeffsIn (Z : Set K) (a * b) := by
  classical
  intro d; rw [coeff_mul]; exact Subalgebra.sum_mem _ fun q _ => Subalgebra.mul_mem _ (ha _) (hb _)

def expansionCoeffSubalgebra {σ : Type} (Z : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) : Subalgebra vk.integer K where
  carrier := {f | HasCoeffsIn (Z : Set K) (τ f)}
  mul_mem' := by
    intro a b ha hb; simp only [Set.mem_setOf_eq, map_mul]; exact hasCoeffsIn_mul ha hb
  add_mem' := by
    intro a b ha hb d; simp only [Set.mem_setOf_eq, map_add]; exact Z.add_mem (ha d) (hb d)
  algebraMap_mem' := by
    intro c
    show HasCoeffsIn (Z : Set K) (τ (algebraMap vk.integer K c))
    rw [IsScalarTower.algebraMap_apply vk.integer k K c, AlgHom.commutes, MvPowerSeries.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply vk.integer k K c]
    exact hasCoeffsIn_C (Z.algebraMap_mem c)

theorem mem_expansionCoeffSubalgebra {σ : Type} {Z : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {f : K} : f ∈ expansionCoeffSubalgebra Z τ ↔ HasCoeffsIn (Z : Set K) (τ f) :=
  Iff.rfl

theorem inv_mem_expansionCoeffSubalgebra (hS : CoeffSpanProperties vk) {σ : Type} {Z : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} (hτ : IsDeformationMap τ) {f : K}
    (hf : f ∈ expansionCoeffSubalgebra Z τ) (hu : IsUnitIn Z f) : f⁻¹ ∈ expansionCoeffSubalgebra Z τ := by
  have h := hS.coefIn_inv (R := Z) (F := τ f) hf (by rw [hτ f]; exact hu)
  have h1 : τ f * τ f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one]
  have e : τ f⁻¹ = (τ f)⁻¹ := by
    calc τ f⁻¹ = (τ f)⁻¹ * (τ f * τ f⁻¹) := by rw [← mul_assoc, mul_comm (τ f)⁻¹, h.2, one_mul]
      _ = (τ f)⁻¹ := by rw [h1, mul_one]
  show HasCoeffsIn (Z : Set K) (τ f⁻¹)
  rw [e]; exact h.1

theorem le_of_mem_spec_of_forall_inv_mem (hB : SpecLocalizationProperties vk) {D R Z T : Subalgebra vk.integer K} (hRsp : R ∈ spec D) (hRZ : R ≤ Z) (hDT : D ≤ T)
    (hinv : ∀ f ∈ T, IsUnitIn Z f → f⁻¹ ∈ T) : R ≤ T := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := ((hB.spec_iff).1 hRsp).2.2 x hx
  rw [div_eq_mul_inv]
  exact T.mul_mem (hDT ha) (hinv b (hDT hb) (isUnitIn_of_le hRZ hbu))

section
variable (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (C : FramedSemistableRing η)

def monomialColonSubalgebra (B : Subalgebra vk.integer K) : Subalgebra vk.integer K where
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

theorem inv_mem_monomialColonSubalgebra (B : Subalgebra vk.integer K) {f : K} (hf : f ∈ monomialColonSubalgebra hR C B) (hu : IsUnitIn C.R f) : f⁻¹ ∈ monomialColonSubalgebra hR C B := by
  obtain ⟨β, hβ, mβ, e⟩ := hf
  refine ⟨f * β, e, isMonomial_mul_of_isUnitIn C hu mβ, ?_⟩
  rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]; exact hβ

theorem hasMonomialDenominators_of_le {B R : Subalgebra vk.integer K} (hRg : R ≤ monomialColonSubalgebra hR C B) (hden : C.HasMonomialDenominators R) (hBC : B ≤ C.R) : C.HasMonomialDenominators B := by
  refine ⟨hBC, fun f hf => ?_⟩
  obtain ⟨b₁, hb₁, m₁, e₁⟩ := hden.2 f hf
  obtain ⟨β₂, h₂, m₂, e₂⟩ := hRg hb₁
  obtain ⟨β₁, h₁, mβ₁, e₃⟩ := hRg e₁
  refine ⟨b₁ * β₂ * β₁, B.mul_mem e₂ h₁, isMonomial_mul hR C (isMonomial_mul hR C m₁ m₂) mβ₁, ?_⟩
  have : f * (b₁ * β₂ * β₁) = f * b₁ * β₁ * β₂ := by ring
  rw [this]; exact B.mul_mem e₃ h₂
end

theorem isUnitIn_prod_zpow {R : Subalgebra vk.integer K} {ι : Type} (s : Finset ι) (y : ι → K) (a : ι → ℤ) (h : ∀ l ∈ s, IsUnitIn R (y l)) :
    IsUnitIn R (∏ l ∈ s, y l ^ a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one _
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact isUnitIn_mul (isUnitIn_zpow (h b (Finset.mem_insert_self b s)) _) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem isUnitIn_of_isMonomial {η : SeminormPoint vk K} (C : FramedSemistableRing η) {Z : Subalgebra vk.integer K} (hle : C.R ≤ Z)
    (hc : ∀ γ : k, γ ≠ 0 → IsUnitIn Z (algebraMap k K γ)) (hx : ∀ l, IsUnitIn Z (C.x l)) (hx' : ∀ j, IsUnitIn Z (C.x' j)) {b : K}
    (hb : C.IsMonomial b) : IsUnitIn Z b := by
  obtain ⟨γ, a, b', hγ, ha⟩ := hb
  have e : b = (b / (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b' j)) *
      (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b' j) := (div_mul_cancel₀ _ (algebraMap_mul_prod_zpow_ne_zero C hγ a b')).symm
  rw [e]
  exact isUnitIn_mul (isUnitIn_of_le hle ha) (isUnitIn_mul (isUnitIn_mul (hc γ hγ) (isUnitIn_prod_zpow _ _ _ fun l _ => hx l)) (isUnitIn_prod_zpow _ _ _ fun l _ => hx' l))

theorem algebraMap_mem_of_valuation_le_one (R : Subalgebra vk.integer K) {γ : k} (h : vk γ ≤ 1) : algebraMap k K γ ∈ R := by
  have e : algebraMap k K γ = algebraMap vk.integer K ⟨γ, h⟩ := (IsScalarTower.algebraMap_apply vk.integer k K ⟨γ, h⟩).symm
  rw [e]; exact R.algebraMap_mem _

theorem frameCoord_mem_nonunitsIn {η : SeminormPoint vk K} (C : FramedSemistableRing η) (j : Fin C.s) : C.x' j ∈ nonunitsIn C.R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

theorem isUnitIn_of_isMonomial_of_forall_mem (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (C : FramedSemistableRing η) {Z : Subalgebra vk.integer K} (hle : C.R ≤ Z)
    (h : ∀ m ∈ C.R, C.IsMonomial m → IsUnitIn Z m) {b : K} (hb : C.IsMonomial b) : IsUnitIn Z b := by
  refine isUnitIn_of_isMonomial C hle (fun γ hγ => ?_) (fun l => h _ ((hR.mon C).1 l).1 (isMonomial_boundaryCoord C l))
    (fun j => h _ (frameCoord_mem_nonunitsIn C j).1 (isMonomial_frameCoord C j)) hb
  rcases le_total (vk γ) 1 with h1 | h1
  · exact h _ (algebraMap_mem_of_valuation_le_one _ h1) (isMonomial_algebraMap C hγ)
  · have h2 : vk γ⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
    have h3 := isUnitIn_inv (h _ (algebraMap_mem_of_valuation_le_one _ h2) (isMonomial_algebraMap C (inv_ne_zero hγ)))
    rwa [map_inv₀, inv_inv] at h3

theorem le_away (z : Subalgebra vk.integer K) (p : K) : z ≤ away z p := fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (z : Subalgebra vk.integer K) (p : K) : p⁻¹ ∈ away z p := Algebra.subset_adjoin (Or.inr rfl)

theorem isUnitIn_away_of_mem_monomials {z : Subalgebra vk.integer K} {p m : K} (hp0 : p ≠ 0) (hm : m ∈ monomials (CubeTowers.principalIdeal p) z) : IsUnitIn (away z p) m := by
  obtain ⟨hmz, hm0, hsub⟩ := hm
  have hp : p ∈ CubeTowers.principalIdeal p z := Submodule.subset_span (Set.mem_singleton p)
  obtain ⟨_, n, hn⟩ := hsub hp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show p ^ n ∈ Submodule.span z {m} from hn)
  simp only [Subalgebra.smul_def, smul_eq_mul] at hc
  refine ⟨le_away z p hmz, hm0, ?_⟩
  have e : m⁻¹ = (c : K) * p⁻¹ ^ n := by
    have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp0
    have hc0 : (c : K) ≠ 0 := by rintro h; rw [h, zero_mul] at hc; exact hpn hc.symm
    rw [inv_pow, ← hc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [e]; exact (away z p).mul_mem (le_away z p c.2) ((away z p).pow_mem (inv_mem_away z p) n)

theorem mem_monomials_of_eq_mul {z : Subalgebra vk.integer K} {p m c : K} (hm : m ∈ z) (hm0 : m ≠ 0) (hc : c ∈ z) (e : p = m * c) :
    m ∈ monomials (CubeTowers.principalIdeal p) z := by
  refine ⟨hm, hm0, fun f hf => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span z {p} from hf)
  rw [Subalgebra.smul_def, e]
  refine ⟨z.mul_mem a.2 (z.mul_mem hm hc), 1, ?_⟩
  rw [pow_one]
  show _ ∈ Submodule.span z {m}
  refine Submodule.mem_span_singleton.2 ⟨a * ⟨c, hc⟩, ?_⟩
  rw [Subalgebra.smul_def]; push_cast; ring
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra
