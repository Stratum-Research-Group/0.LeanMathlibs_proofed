import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TorusSeries
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.HomogeneousSeriesExpansion
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {σ : Type}

def CoeffsMem (S : Set K) (F : MvPowerSeries σ K) : Prop := ∀ d, coeff d F ∈ S
def PreservesCoeffs (τ : K → MvPowerSeries σ K) (S : Set K) : Prop := ∀ f ∈ S, CoeffsMem S (τ f)
def ConstantCoeffEqSelf (τ : K → MvPowerSeries σ K) : Prop := ∀ f, constantCoeff (τ f) = f
def EqConstMulUnitSeries (S : Set K) (τ : K → MvPowerSeries σ K) (m : K) : Prop :=
  ∃ u, CoeffsMem S u ∧ constantCoeff u = 1 ∧ τ m = C m * u

theorem coeffsMem_mul {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : CoeffsMem (R : Set K) F)
    (hG : CoeffsMem (R : Set K) G) : CoeffsMem (R : Set K) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem coeffsMem_mul_spanIn {R : Subalgebra k K} {T : Set K} {F G : MvPowerSeries σ K} (hF : CoeffsMem (R : Set K) F)
    (hG : CoeffsMem (spanIn R T) G) : CoeffsMem (spanIn R T) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  have e : coeff p.1 F * coeff p.2 G = (⟨_, hF p.1⟩ : R) • coeff p.2 G := rfl
  rw [e]
  exact Submodule.smul_mem _ _ (hG p.2)

theorem coeffsMem_C {R : Subalgebra k K} {a : K} (ha : a ∈ R) : CoeffsMem (R : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact R.zero_mem

theorem coeffsMem_pow {R : Subalgebra k K} {F : MvPowerSeries σ K} (hF : CoeffsMem (R : Set K) F) (n : ℕ) :
    CoeffsMem (R : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← map_one C]; exact coeffsMem_C R.one_mem
  | succ n ih => rw [pow_succ]; exact coeffsMem_mul ih hF

theorem mem_spanIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} {x : K} (hx : x ∈ spanIn R S) :
    x ∈ spanIn ξ S := by
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span ξ S
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y y' _ _ hy hy' => exact Submodule.add_mem _ hy hy'
  | smul a y _ hy => exact Submodule.smul_mem _ (⟨a, h a.2⟩ : ξ) hy

theorem exists_coeffsMem_inv_mul_eq_one {R : Subalgebra k K} {F : MvPowerSeries σ K} (hF : CoeffsMem (R : Set K) F)
    (hc : IsUnitIn R (constantCoeff F)) : ∃ H : MvPowerSeries σ K, CoeffsMem (R : Set K) H ∧ H * F = 1 := by
  let FR : MvPowerSeries σ R := fun d => ⟨coeff d F, hF d⟩
  have hmap : MvPowerSeries.map (R.val : R →+* K) FR = F := by ext d; rw [coeff_map]; rfl
  have h0 : ((constantCoeff FR : R) : K) = constantCoeff F := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]; rfl
  have hu : IsUnit FR := by
    refine isUnit_iff_constantCoeff.mpr ?_
    have hc0 : constantCoeff F ≠ 0 := hc.2.1
    refine ⟨⟨constantCoeff FR, ⟨(constantCoeff F)⁻¹, hc.2.2⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext; simp only [MulMemClass.coe_mul, OneMemClass.coe_one, h0]
      exact mul_inv_cancel₀ hc0
    · apply Subtype.ext; simp only [MulMemClass.coe_mul, OneMemClass.coe_one, h0]
      exact inv_mul_cancel₀ hc0
  obtain ⟨v, hv⟩ := hu
  refine ⟨MvPowerSeries.map (R.val : R →+* K) ((v⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R),
    fun d => by rw [coeff_map]; exact (coeff d _ : R).2, ?_⟩
  rw [← hmap, ← hv, ← map_mul, Units.inv_mul, map_one]

theorem preservesCoeffs_of_isLocalizationOf (τ : K →ₐ[k] MvPowerSeries σ K) {A R : Subalgebra k K} (hτ : ConstantCoeffEqSelf τ) (hk : PreservesCoeffs τ A)
    (hl : IsLocalizationOf A R) : PreservesCoeffs τ R := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hl.2 x hx
  have hb0 : b ≠ 0 := hbU.2.1
  have hbR : CoeffsMem (R : Set K) (τ b) := fun d => hl.1 (hk b hb d)
  have hc : IsUnitIn R (constantCoeff (τ b)) := by rw [hτ b]; exact hbU
  obtain ⟨H, hH, hHb⟩ := exists_coeffsMem_inv_mul_eq_one hbR hc
  have h1 : τ b⁻¹ * τ b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
  have e : τ b⁻¹ = H := by
    calc τ b⁻¹ = τ b⁻¹ * (τ b * H) := by rw [mul_comm (τ b), hHb, mul_one]
      _ = H := by rw [← mul_assoc, h1, one_mul]
  rw [div_eq_mul_inv, map_mul, e]
  exact coeffsMem_mul (fun d => hl.1 (hk a ha d)) hH

theorem coeffsMem_spanIn_of_mem_spanIn (τ : K →ₐ[k] MvPowerSeries σ K) {R : Subalgebra k K} {S T : Set K} (hR : PreservesCoeffs τ R)
    (hS : ∀ f ∈ S, CoeffsMem (spanIn R T) (τ f)) : ∀ f ∈ spanIn R S, CoeffsMem (spanIn R T) (τ f) := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul a x _ hx => change CoeffsMem _ (τ ((a : K) * x)); rw [map_mul]; exact coeffsMem_mul_spanIn (hR _ a.2) hx

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.HomogeneousSeriesExpansion
