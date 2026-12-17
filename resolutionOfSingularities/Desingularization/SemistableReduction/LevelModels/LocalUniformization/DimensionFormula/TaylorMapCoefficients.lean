import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LinearCoeffDerivation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasCoeffsIn_mul {σ : Type} (R : Subalgebra vk.integer K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem (fun p _ => R.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_sub {σ : Type} (R : Subalgebra vk.integer K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F - G) := fun d => by
  rw [map_sub]; exact R.sub_mem (hF d) (hG d)

theorem hasCoeffsIn_C {σ : Type} (R : Subalgebra vk.integer K) {x : K} (hx : x ∈ R) :
    HasCoeffsIn (R : Set K) (C x : MvPowerSeries σ K) := fun d => by
  classical
  rw [coeff_C]; split_ifs
  · exact hx
  · exact R.zero_mem

theorem hasCoeffsIn_of_mul_eq_one {σ : Type} (R : Subalgebra vk.integer K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hu : (constantCoeff F)⁻¹ ∈ R) (hFG : F * G = 1) : HasCoeffsIn (R : Set K) G := by
  classical
  have hF0 : constantCoeff F ≠ 0 := by
    intro h0; have := congrArg constantCoeff hFG; simp [h0] at this
  have key : ∀ n : ℕ, ∀ d : σ →₀ ℕ, d.degree = n → coeff d G ∈ R := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro d hd
    have hcd := congrArg (coeff d) hFG
    rw [coeff_mul, coeff_one] at hcd
    rw [← Finset.add_sum_erase _ _ (by simp : ((0 : σ →₀ ℕ), d) ∈ Finset.HasAntidiagonal.antidiagonal d)] at hcd
    simp only [coeff_zero_eq_constantCoeff_apply] at hcd
    have hrest : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase ((0 : σ →₀ ℕ), d), coeff p.1 F * coeff p.2 G) ∈ R := by
      refine R.sum_mem (fun p hp => R.mul_mem (hF _) ?_)
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨hp2, hp1⟩ := hp
      have h1 : p.1 ≠ 0 := by
        intro h; apply hp2; ext1
        · exact h
        · simp [← hp1, h]
      refine ih p.2.degree ?_ p.2 rfl
      rw [← hd, ← hp1, map_add]
      have : p.1.degree ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
      omega
    have : coeff d G = (constantCoeff F)⁻¹ * ((if d = 0 then 1 else 0) -
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase ((0 : σ →₀ ℕ), d), coeff p.1 F * coeff p.2 G) := by
      rw [← hcd]; field_simp; ring
    rw [this]
    refine R.mul_mem hu (R.sub_mem ?_ hrest)
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  intro d
  exact key _ d rfl

theorem hasCoeffsIn_mono {σ : Type} {R R' : Subalgebra vk.integer K} (h : R ≤ R') {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (R' : Set K) F := fun d => h (hF d)

theorem hasCoeffsIn_localizationAt (A : Subalgebra vk.integer K) (p : Ideal A) [p.IsPrime] {σ : Type}
    (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hA : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f)) : ∀ f ∈ localizationAt A p, HasCoeffsIn (localizationAt A p : Set K) (τ f) := by
  have hle : A ≤ localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  intro f hf
  unfold localizationAt at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact hasCoeffsIn_mono hle (hA x hx)
    · have hb0 : (b : K) ≠ 0 := by
        intro h0; apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]; exact p.zero_mem
      refine hasCoeffsIn_of_mul_eq_one (localizationAt A p) (F := τ b) (hasCoeffsIn_mono hle (hA b b.2)) ?_ ?_
      · rw [h0]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      · rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  | algebraMap c =>
    rw [IsScalarTower.algebraMap_apply (↥vk.integer) k K, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    exact hasCoeffsIn_C _ (Subalgebra.algebraMap_mem _ c)
  | add x y _ _ hx hy => rw [map_add]; intro d; rw [map_add]; exact Subalgebra.add_mem _ (hx d) (hy d)
  | mul x y _ _ hx hy => rw [map_mul]; exact hasCoeffsIn_mul _ hx hy

def integralFactorSubgroup {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) : Subgroup Kˣ where
  carrier := {x | ∃ G : MvPowerSeries σ ℤ, constantCoeff G = 1 ∧
    τ (x : K) = C (x : K) * MvPowerSeries.map (Int.castRingHom K) G}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨G, hG, hx⟩ ⟨H, hH, hy⟩
    refine ⟨G * H, by simp [hG, hH], ?_⟩
    rw [Units.val_mul, map_mul, hx, hy, map_mul, map_mul]; ring
  inv_mem' := by
    rintro x ⟨G, hG, hx⟩
    refine ⟨MvPowerSeries.invOfUnit G 1, by simp [MvPowerSeries.constantCoeff_invOfUnit], ?_⟩
    have h1 : G * MvPowerSeries.invOfUnit G 1 = 1 := MvPowerSeries.mul_invOfUnit G 1 (by simp [hG])
    have h2 : τ ((x⁻¹ : Kˣ) : K) * τ (x : K) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h3 : (C ((x⁻¹ : Kˣ) : K) * MvPowerSeries.map (Int.castRingHom K) (MvPowerSeries.invOfUnit G 1)) *
        τ (x : K) = 1 := by
      rw [hx, show ∀ a b c d : MvPowerSeries σ K, a * b * (c * d) = (a * c) * (d * b) by intros; ring,
        ← map_mul, ← map_mul, h1, Units.inv_mul, map_one, map_one, one_mul]
    have hu : IsUnit (τ (x : K)) := IsUnit.of_mul_eq_one (τ ((x⁻¹ : Kˣ) : K)) (by rw [mul_comm]; exact h2)
    exact (hu.mul_left_inj).1 (h2.trans h3.symm)

theorem prod_zpow_mem_integralFactorSubgroup {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ)
    (b : Fin r → ℤ) : (∏ i, e i ^ b i : Kˣ) ∈ integralFactorSubgroup τ := by
  refine Subgroup.prod_mem _ (fun i _ => Subgroup.zpow_mem _ ?_ _)
  refine ⟨1 + X (Sum.inl i), by simp, ?_⟩
  rw [hτ.2.1 i]; simp

theorem hasCoeffsIn_apply_mul_C_inv_sub_one {σ : Type} (R : Subalgebra vk.integer K) (τ : K →ₐ[k] MvPowerSeries σ K) {x : Kˣ}
    (hx : x ∈ integralFactorSubgroup τ) : HasCoeffsIn (R : Set K) (τ (x : K) * C ((x : K)⁻¹) - 1) := by
  obtain ⟨G, -, hG⟩ := hx
  rw [hG, show C (x : K) * MvPowerSeries.map (Int.castRingHom K) G * C ((x : K)⁻¹) =
    MvPowerSeries.map (Int.castRingHom K) G * (C ((x : K) * (x : K)⁻¹)) by rw [map_mul]; ring,
    mul_inv_cancel₀ x.ne_zero, map_one, mul_one, ← map_one (MvPowerSeries.map (Int.castRingHom K)), ← map_sub]
  intro d
  rw [MvPowerSeries.coeff_map]
  exact intCast_mem R _

theorem hasCoeffsIn_taylorMap_of_isLogChart (hT : LogChartTaylorExistsUnique vk) {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hL : IsLogChart π A e Q y W a₀) {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K}
    (hτ : IsTaylorMap (k := k) e y W 1 τ) : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f) := by
  obtain ⟨hex, huniq⟩ := hT K π A r c d e Q y W a₀ hL
  obtain ⟨τ₀, h₀, hA⟩ := hex 1
  have : τ = τ₀ := huniq τ τ₀ hτ.1 h₀.1 (fun i => by rw [hτ.2.1, h₀.2.1]) (fun i => by rw [hτ.2.2.1, h₀.2.2.1])
    (fun i => by rw [hτ.2.2.2, h₀.2.2.2])
  rw [this]; exact hA A.one_mem

theorem exists_isReparametrization_of_isUnitIn_det (hT : LogChartTaylorExistsUnique vk) {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hL : IsLogChart π A e Q y W a₀) (p : Ideal A) [p.IsPrime] {r' c' d' : ℕ} (b : Fin r' → Fin r → ℤ)
    (y' : Fin c' → K) (W' : Fin d' → K) (hy' : ∀ j, y' j ∈ localizationAt A p) (hW' : ∀ j, W' j ∈ localizationAt A p)
    (h : (Fin r ⊕ Fin c ⊕ Fin d) ≃ (Fin r' ⊕ Fin c' ⊕ Fin d'))
    (hdet : ∀ τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K, IsTaylorMap (k := k) e y W 1 τ →
      IsUnitIn (localizationAt A p) (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1)
        (reparametrizedCoordinates τ (fun j => ∏ i, e i ^ b j i) y' W' i)))) :
    ∀ τ τ', IsTaylorMap (k := k) e y W 1 τ → IsTaylorMap (k := k) (fun j => ∏ i, e i ^ b j i) y' W' 1 τ' →
      ∃ cc : (Fin r' ⊕ Fin c' ⊕ Fin d') → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K,
        IsReparametrization (localizationAt A p) cc ∧ ∀ f, τ f = subst cc (τ' f) := by
  intro τ τ' hτ hτ'
  have hd := hdet τ hτ
  refine ⟨reparametrizedCoordinates τ (fun j => ∏ i, e i ^ b j i) y' W', ⟨fun i => ⟨?_, constantCoeff_reparametrizedCoordinates _ _ _ _ hτ.1 i⟩, h, hd⟩, ?_⟩
  · have hR := hasCoeffsIn_localizationAt A p τ hτ.1 (hasCoeffsIn_taylorMap_of_isLogChart hT hL hτ)
    rcases i with j | j | j
    · exact hasCoeffsIn_apply_mul_C_inv_sub_one _ τ (prod_zpow_mem_integralFactorSubgroup hτ (b j))
    · exact hasCoeffsIn_sub _ (hR _ (hy' j)) (hasCoeffsIn_C _ (hy' j))
    · exact hasCoeffsIn_sub _ (hR _ (hW' j)) (hasCoeffsIn_C _ (hW' j))
  · exact apply_eq_subst_reparametrizedCoordinates _ y' W' τ τ' hτ.1 hτ' (derivation_eq_zero_of_det_ne_zero hL hτ _ y' W' h hd.2.1)
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
