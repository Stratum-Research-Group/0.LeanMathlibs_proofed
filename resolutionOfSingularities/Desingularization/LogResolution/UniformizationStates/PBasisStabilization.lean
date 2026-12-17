import Desingularization.LogResolution.UniformizationStates.SeparableStabilization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {σ : Type}

theorem algHom_ext_of_isPBasis {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ} (τ : Fin n → K) (hτ : IsPBasis τ)
    (ψ₁ ψ₂ : K →ₐ[k] MvPowerSeries σ P)
    (h0 : ∀ g, constantCoeff (ψ₁ g) = constantCoeff (ψ₂ g)) (hτ1 : ∀ i, ψ₁ (τ i) = ψ₂ (τ i)) :
    ψ₁ = ψ₂ := by
  classical
  have hp : p.Prime := Fact.out
  have hK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hP : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hC : CharP (MvPowerSeries σ P) p :=
    charP_of_injective_algebraMap (R := P) (MvPowerSeries.C_injective (σ := σ) (R := P)) p
  have hq : p = ringExpChar K := (ringExpChar.eq K p).symm
  have hτpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ := by subst hq; exact hτ
  let J : ℕ → Ideal (MvPowerSeries σ P) := fun j => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.orderGeIdeal σ P (p ^ j)
  have hmem : ∀ j f, f ∈ J j ↔ ((p ^ j : ℕ) : ℕ∞) ≤ f.order := fun _ _ => Iff.rfl
  have hJp : ∀ j, ∀ x ∈ J j, x ^ p ∈ J (j+1) := by
    intro j x hx; rw [hmem] at hx ⊢
    refine le_trans ?_ (MvPowerSeries.le_order_pow p)
    calc ((p ^ (j+1) : ℕ) : ℕ∞) = p • ((p ^ j : ℕ) : ℕ∞) := by rw [nsmul_eq_mul]; push_cast; ring
      _ ≤ p • x.order := nsmul_le_nsmul_right hx p
  have haus : ∀ x, (∀ j, x ∈ J j) → x = 0 := by
    intro x hx
    rw [← MvPowerSeries.order_eq_top_iff]
    by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have h1 := hx m
    rw [hmem, ← hm] at h1
    have : m < p ^ m := Nat.lt_pow_self hp.one_lt
    exact absurd (by exact_mod_cast h1) (not_le.mpr this)
  have hJ0 : ∀ f, f ∈ J 0 ↔ MvPowerSeries.constantCoeff f = 0 := by
    intro f; rw [hmem]; simpa using MvPowerSeries.one_le_order_iff_constCoeff_eq_zero
  have key := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHom_eq_of_filtration (p := p) hτpb J hJp haus ψ₁.toRingHom ψ₂.toRingHom
    (fun i => hτ1 i) (fun x => by rw [hJ0, map_sub]; exact sub_eq_zero.mpr (h0 x))
  exact AlgHom.coe_ringHom_injective key

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {n : ℕ}

theorem mapArc_eq_taylorExpansionSubst_of_isPBasis {p : ℕ} [Fact p.Prime] [CharP k p] (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (hsep : IsPBasis τ)
    (hTc : ∀ g, constantCoeff (T g) = g) (hT : ∀ i, T (τ i) = C (τ i) + X i)
    (hφ0 : ∀ g, PowerSeries.coeff 0 (φ g) = η g) (h : P ≃ₐ[k] P) (hfix : ∀ g, h (η g) = η g) :
    mapArc h φ = taylorExpansionSubst φ T (fun i => mapArc h φ (τ i) - φ (τ i)) (constantCoeff_mapArc_sub_eq_zero η φ hφ0 h hfix τ) := by
  have hδ := constantCoeff_mapArc_sub_eq_zero η φ hφ0 h hfix τ
  have ha := hasSubst_taylorSubstData _ hδ
  apply algHom_ext_of_isPBasis (p := p) τ hsep
  · intro g
    rw [taylorExpansionSubst_apply, constantCoeff_subst_of_constantCoeff_eq_zero ha (constantCoeff_taylorSubstData _ hδ), constantCoeff_eq_coeff_zero, mapArc_apply,
      PowerSeries.coeff_map, hφ0]
    erw [hfix]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorExpansion]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.some_zero]
    rw [hφ0, coeff_zero_eq_constantCoeff_apply, hTc]
  · intro i
    rw [taylorExpansionSubst_apply, taylorExpansion_basis_eq φ T τ hT i, ← coe_substAlgHom ha, map_add, coe_substAlgHom, subst_taylorSubstData_ofPowerSeriesNone _ hδ, subst_X ha]
    simp [taylorSubstData]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {n : ℕ}

theorem isStabilizedWithin_of_isPBasis {p : ℕ} [Fact p.Prime] [CharP k p] (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) (hΛ : 0 < Λ)
    (hφ0 : ∀ g, PowerSeries.coeff 0 (φ g) = η g)
    (hG : ∀ x m, ‖PowerSeries.coeff m (φ x)‖ * Λ ^ m ≤ ‖η x‖)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K)
    (hsep : IsPBasis τ)
    (hTc : ∀ g, constantCoeff (T g) = g) (hT : ∀ i, T (τ i) = C (τ i) + X i)
    (c₁ c' : ℝ) (hc' : 0 ≤ c') (hc1 : 0 ≤ c₁) (hc : c₁ ^ 2 * c' ≤ 1)
    (hTay : ∀ g (I : Fin n →₀ ℕ),
      ‖η (coeff I (T g))‖ * ∏ i, ‖η (τ i)‖ ^ I i ≤ c₁ ^ (2 * I.degree) * ‖η g‖)
    (h : P ≃ₐ[k] P) (hfix : ∀ g, h (η g) = η g)
    (hd : ∀ i m, ‖h (PowerSeries.coeff m (φ (τ i))) - PowerSeries.coeff m (φ (τ i))‖ * Λ ^ m ≤
      c' * ‖η (τ i)‖) :
    IsStabilizedWithin η φ Λ h (c₁ ^ 2 * c') := by
  classical
  intro g m
  have hδ := constantCoeff_mapArc_sub_eq_zero η φ hφ0 h hfix τ
  set δ : Fin n → PowerSeries P := fun i => mapArc h φ (τ i) - φ (τ i) with hδdef
  have h00 : ∀ i, constantCoeff ((fun _ : Fin n => (0 : PowerSeries P)) i) = 0 := fun _ => map_zero _
  have ha := hasSubst_taylorSubstData δ hδ
  have ha0 := hasSubst_taylorSubstData _ h00
  have e1 : mapArc h φ g = subst (taylorSubstData δ) (taylorExpansion φ T g) := by
    rw [mapArc_eq_taylorExpansionSubst_of_isPBasis (p := p) η φ T τ hsep hTc hT hφ0 h hfix, taylorExpansionSubst_apply]
  have hmap : mapArc (AlgEquiv.refl) φ = φ := by
    refine AlgHom.ext fun x => ?_
    rw [mapArc_apply]; ext j; simp
  have e0 : φ g = subst (taylorSubstData (fun _ : Fin n => (0 : PowerSeries P))) (taylorExpansion φ T g) := by
    have := congrArg (fun ψ : K →ₐ[k] PowerSeries P => ψ g)
      (mapArc_eq_taylorExpansionSubst_of_isPBasis (p := p) η φ T τ hsep hTc hT hφ0 AlgEquiv.refl (fun _ => rfl))
    simp only [taylorExpansionSubst_apply, hmap, sub_self] at this
    exact this
  set e : Unit →₀ ℕ := Finsupp.single () m
  have hce : ∀ F : PowerSeries P, PowerSeries.coeff m F = coeff e F := fun F => by
    rw [PowerSeries.coeff_def (s := e) (by simp [e])]
  have hdiff : h (PowerSeries.coeff m (φ g)) - PowerSeries.coeff m (φ g) =
      ∑ᶠ d, (coeff d (taylorExpansion φ T g) • coeff e (d.prod fun s j => taylorSubstData δ s ^ j) -
        coeff d (taylorExpansion φ T g) • coeff e (d.prod fun s j => taylorSubstData (fun _ : Fin n => (0 : PowerSeries P)) s ^ j)) := by
    rw [finsum_sub_distrib (coeff_subst_finite ha _ e) (coeff_subst_finite ha0 _ e), ← coeff_subst ha,
      ← coeff_subst ha0, ← e1, ← e0, ← hce, ← hce, mapArc_apply, PowerSeries.coeff_map]
    rfl
  rw [hdiff]
  have hnn : 0 ≤ c₁ ^ 2 * c' * ‖η g‖ := by positivity
  have hfin : (Function.support fun d : Option (Fin n) →₀ ℕ =>
      coeff d (taylorExpansion φ T g) • coeff e (d.prod fun s j => taylorSubstData δ s ^ j) -
        coeff d (taylorExpansion φ T g) • coeff e (d.prod fun s j => taylorSubstData (fun _ : Fin n => (0 : PowerSeries P)) s ^ j)).Finite :=
    ((coeff_subst_finite ha (taylorExpansion φ T g) e).union (coeff_subst_finite ha0 (taylorExpansion φ T g) e)).subset
      (Function.support_sub _ _)
  have hGδ : ∀ i, IsGaussBoundedBy Λ (δ i) (c' * ‖η (τ i)‖) := fun i j => by
    simp only [δ, map_sub, mapArc_apply, PowerSeries.coeff_map]
    exact hd i j
  rw [← le_div_iff₀ (pow_pos hΛ m)]
  refine norm_finsum_le hfin (div_nonneg hnn (pow_pos hΛ m).le) fun d => ?_
  rw [le_div_iff₀ (pow_pos hΛ m), ← smul_sub, smul_eq_mul, norm_mul]
  by_cases hI : d.some = 0
  · have hds : ∀ i, d (some i) = 0 := fun i => by
      simpa [Finsupp.some_apply] using congrArg (fun f => f i) hI
    have : d.prod (fun s j => taylorSubstData δ s ^ j) =
        d.prod (fun s j => taylorSubstData (fun _ : Fin n => (0 : PowerSeries P)) s ^ j) := by
      rw [prod_taylorSubstData_pow, prod_taylorSubstData_pow]; simp [hds]
    rw [this, sub_self, norm_zero, mul_zero, zero_mul]; exact hnn
  · obtain ⟨i₀, hi₀⟩ : ∃ i, d (some i) ≠ 0 := by
      by_contra hc; push Not at hc
      exact hI (Finsupp.ext fun i => by simpa [Finsupp.some_apply] using hc i)
    have hz : d.prod (fun s j => taylorSubstData (fun _ : Fin n => (0 : PowerSeries P)) s ^ j) = 0 := by
      rw [prod_taylorSubstData_pow, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
    rw [hz, map_zero, sub_zero, coeff_taylorExpansion, ← hce]
    set x := coeff d.some (T g)
    set I := d.some
    have A1 := hG x (d none)
    have A2 : IsGaussBoundedBy Λ (d.prod fun s j => taylorSubstData δ s ^ j)
        (Λ ^ d none * ∏ i, (c' * ‖η (τ i)‖) ^ d (some i)) := by
      rw [prod_taylorSubstData_pow]
      exact isGaussBoundedBy_mul hΛ (isGaussBoundedBy_pow hΛ (isGaussBoundedBy_X hΛ) hΛ.le _)
        (isGaussBoundedBy_prod hΛ _ _ _ (fun i _ => isGaussBoundedBy_pow hΛ (hGδ i) (by positivity) _) (fun i _ => by positivity))
        (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
    have A2m := A2 m
    have A3 := hTay g I
    have hQ : ∏ i, (c' * ‖η (τ i)‖) ^ d (some i) = c' ^ I.degree * ∏ i, ‖η (τ i)‖ ^ I i := by
      rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow]; rfl
    have hD : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]; intro h0
      exact hI ((Finsupp.degree_eq_zero_iff _).mp h0)
    set a := ‖PowerSeries.coeff (d none) (φ x)‖
    set b := ‖PowerSeries.coeff m (d.prod fun s j => taylorSubstData δ s ^ j)‖
    set R := ∏ i, ‖η (τ i)‖ ^ I i
    have hR : 0 ≤ R := Finset.prod_nonneg fun i _ => by positivity
    have ha0 : 0 ≤ a := norm_nonneg _
    rw [hQ] at A2m
    have hL : 0 < Λ ^ d none := pow_pos hΛ _
    calc a * b * Λ ^ m = a * (b * Λ ^ m) := by ring
      _ ≤ a * (Λ ^ d none * (c' ^ I.degree * R)) := mul_le_mul_of_nonneg_left A2m ha0
      _ = (a * Λ ^ d none) * (c' ^ I.degree * R) := by ring
      _ ≤ ‖η x‖ * (c' ^ I.degree * R) := mul_le_mul_of_nonneg_right A1 (by positivity)
      _ = c' ^ I.degree * (‖η x‖ * R) := by ring
      _ ≤ c' ^ I.degree * (c₁ ^ (2 * I.degree) * ‖η g‖) := mul_le_mul_of_nonneg_left A3 (by positivity)
      _ = (c₁ ^ 2 * c') ^ I.degree * ‖η g‖ := by rw [pow_mul, mul_pow]; ring
      _ ≤ (c₁ ^ 2 * c') ^ 1 * ‖η g‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hc hD) (norm_nonneg _)
      _ = c₁ ^ 2 * c' * ‖η g‖ := by ring

end

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion
