import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogMonomialNonunit
import Desingularization.LogResolution.LogChartAlgebra.UnitsWithCoeffsIn
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

namespace MonomialFormTaylor
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeffsIn_spanIn_mul {σ : Type} {R : Subalgebra k K} {S : Set K} {F G : MvPowerSeries σ K}
    (hF : CoeffsIn (R : Set K) F) (hG : CoeffsIn (Desingularization.LogRegularModels.spanIn R S) G) : CoeffsIn (Desingularization.LogRegularModels.spanIn R S) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  show _ ∈ Submodule.span R S
  refine Submodule.sum_mem _ fun p _ => ?_
  have : coeff p.1 F * coeff p.2 G = (⟨coeff p.1 F, hF p.1⟩ : R) • coeff p.2 G := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [this]
  exact Submodule.smul_mem _ _ (hG p.2)

theorem exists_unit_one_add_X_coeffsIn_inv (R : Subalgebra k K) {σ : Type} (j : σ) :
    ∃ u : (MvPowerSeries σ K)ˣ, (u : MvPowerSeries σ K) = 1 + X j ∧ CoeffsIn (R : Set K) (u : MvPowerSeries σ K) ∧
      CoeffsIn (R : Set K) ((u⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) := by
  have hu : IsUnit (1 + X j : MvPowerSeries σ R) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp
  let f : MvPowerSeries σ R →+* MvPowerSeries σ K := MvPowerSeries.map (algebraMap R K)
  refine ⟨Units.map f.toMonoidHom hu.unit, ?_, ?_, ?_⟩
  · rw [Units.coe_map, IsUnit.unit_spec]
    simp [f, map_add, map_one, MvPowerSeries.map_X]
  · rw [Units.coe_map]; exact ContentUnits.coeffsIn_map R _
  · rw [Units.coe_map_inv]; exact ContentUnits.coeffsIn_map R _

theorem exists_coeffsIn_map_laurentMonomial_eq_mul (R : Subalgebra k K) {σ : Type} {r : ℕ} (τ : K →+* MvPowerSeries σ K) (e : Fin r → Kˣ)
    (j : Fin r → σ) (hτ : ∀ i, τ (e i) = C (e i : K) * (1 + X (j i))) (a : Fin r → ℤ) :
    ∃ U, CoeffsIn (R : Set K) U ∧ τ (laurentMonomial e a) = C (laurentMonomial e a) * U := by
  choose W hWv hW1 hW2 using fun i => exists_unit_one_add_X_coeffsIn_inv (σ := σ) R (j i)
  let φ : Kˣ →* (MvPowerSeries σ K)ˣ := Units.map τ.toMonoidHom
  let ψ : Kˣ →* (MvPowerSeries σ K)ˣ := Units.map (C : K →+* MvPowerSeries σ K).toMonoidHom
  have hφ : ∀ i, φ (e i) = ψ (e i) * W i := by
    intro i; ext1; simp [φ, ψ, hτ, hWv]
  refine ⟨((∏ i, W i ^ a i : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K), ?_, ?_⟩
  · exact (Subgroup.prod_mem _ fun i _ =>
      Subgroup.zpow_mem _ (show W i ∈ UnitsWithCoeffs.unitsWithCoeffsIn R σ from ⟨hW1 i, hW2 i⟩) _).1
  · have h1 : τ (laurentMonomial e a) = ((φ (∏ i, e i ^ a i)) : MvPowerSeries σ K) := rfl
    have h2 : C (laurentMonomial e a) = ((ψ (∏ i, e i ^ a i)) : MvPowerSeries σ K) := rfl
    rw [h1, h2, ← Units.val_mul, map_prod, map_prod]
    congr 1
    simp_rw [map_zpow, hφ, mul_zpow]; rw [Finset.prod_mul_distrib]

theorem coeffsIn_spanIn_self_of_mem_radical (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) {R : Subalgebra k K} (hR : IsPoint R) {σ : Type}
    (τ : K →+* MvPowerSeries σ K) (g m : K) (hτ0 : ∀ f, constantCoeff (τ f) = f)
    (hτR : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f)) (hg0 : g ≠ 0) (hgτ : CoeffsIn (Desingularization.LogRegularModels.spanIn R {g}) (τ g))
    (hmR : m ∈ R) (hm0 : m ≠ 0) (hgm : g ∈ Desingularization.LogRegularModels.radical R {m}) : CoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ m) := by
  obtain ⟨-, hRn, -, hRnoeth, -⟩ := hB.pt hR
  have := hRnoeth
  obtain ⟨n, hn⟩ := hgm.2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  have hrm : (r : K) * m = g ^ n := by rw [← hr, Subalgebra.smul_def, smul_eq_mul]
  have hr0 : (r : K) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hrm; exact pow_ne_zero n hg0 hrm.symm
  have hUR : CoeffsIn (R : Set K) (C g⁻¹ * τ g) := by
    intro d; obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hgτ d)
    rw [coeff_C_mul, ← hs, Subalgebra.smul_def, smul_eq_mul, mul_comm (s : K) g, ← mul_assoc,
      inv_mul_cancel₀ hg0, one_mul]
    exact s.2
  have hτg : τ g = C g * (C g⁻¹ * τ g) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]
  have e1 : m * (r : K) = g ^ n := by rw [mul_comm]; exact hrm
  have hab : τ m * τ (r : K) = C (m * (r : K)) * (C g⁻¹ * τ g) ^ n := by
    rw [e1, ← map_mul τ, e1, map_pow]
    conv_lhs => rw [hτg]
    rw [mul_pow, ← map_pow]
  have hx : ∀ d, coeff d (τ m) / m ∈ R := by
    intro d
    apply hRn
    refine hB.normal_val.mpr fun O hO hRO => ?_
    exact ContentUnits.coeff_div_constantCoeff_mem_of_isValuationSubalgebra hB hO hRO (hτR m hmR) (hτR _ r.2) (ContentUnits.coeffsIn_pow R hUR n) (hτ0 m) (hτ0 _)
      hm0 hr0 hab d
  intro d
  show _ ∈ Submodule.span R {m}
  refine Submodule.mem_span_singleton.mpr ⟨⟨_, hx d⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul]
  exact div_mul_cancel₀ _ hm0

theorem mem_radical_singleton_of_radical_eq {R : Subalgebra k K} {πR : Set K} {g m : K} (hg : g ∈ R)
    (hb : Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {g}) (hm : πR ⊆ Desingularization.LogRegularModels.radical R {m}) : g ∈ Desingularization.LogRegularModels.radical R {m} := by
  have h1 : g ∈ Desingularization.LogRegularModels.radical R πR := by
    rw [hb]; exact ⟨hg, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := h1
  have h2 : g ^ n ∈ Desingularization.LogRegularModels.radical R {m} := MonomialForms.spanIn_radical_singleton_subset R m (Submodule.span_mono hm hn)
  obtain ⟨-, l, hl⟩ := h2
  exact ⟨hg, n * l, by rw [pow_mul]; exact hl⟩

theorem coeffsIn_spanIn_of_forall_mem {R : Subalgebra k K} {σ : Type} (τ : K →+* MvPowerSeries σ K)
    (hR : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f)) {T : Set K} (hT : ∀ m ∈ T, CoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ m)) :
    ∀ f ∈ Desingularization.LogRegularModels.spanIn R T, CoeffsIn (Desingularization.LogRegularModels.spanIn R T) (τ f) := by
  intro f hf
  change f ∈ Submodule.span R T at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    intro d; exact Submodule.span_mono (Set.singleton_subset_iff.2 hx) (hT x hx d)
  | zero => intro d; rw [map_zero, map_zero]; exact (Submodule.span R T).zero_mem
  | add x y _ _ hx hy =>
    intro d; rw [map_add, map_add]; exact (Submodule.span R T).add_mem (hx d) (hy d)
  | smul a x _ hx =>
    show CoeffsIn _ (τ ((a : K) * x))
    rw [map_mul]
    exact coeffsIn_spanIn_mul (hR _ a.2) hx

theorem coeffsIn_taylorMap_of_mem (hTP : TaylorMapExistsUnique k) {R : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hpt : IsPoint R) (c : LogCoordinatesFFinite R (π R))
    (τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : IsLogTaylorShape c 1 τ) : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ₀, h00, hτ₀, hk⟩ := (hTP K π R hpt c).1 1
  have e : τ = τ₀ := (hTP K π R hpt c).2 τ τ₀ h0 h00 (fun i => by rw [hτ.1 i, hτ₀.1 i])
    (fun i => by rw [hτ.2.1 i, hτ₀.2.1 i]) (fun i => by rw [hτ.2.2 i, hτ₀.2.2 i])
  subst e; exact hk R.one_mem

theorem coeffsIn_spanIn_taylor_of_mem_monomials (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) {R : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hpt : IsPoint R)
    (c : LogCoordinatesFFinite R (π R)) (τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hτ : IsLogTaylorShape c 1 τ) (hR : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f))
    {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) : CoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ m) := by
  obtain ⟨a₀, ha₀, -, hb⟩ := c.bdry
  have hg : laurentMonomial c.e a₀ ∈ R := LaurentMonomialNonUnits.laurentMonomial_mem_of_mem_monoid c ha₀
  obtain ⟨U, hU, hτg⟩ := exists_coeffsIn_map_laurentMonomial_eq_mul R τ.toRingHom c.e Sum.inl
    (fun i => by show τ _ = _; rw [hτ.1 i, map_one, one_mul]) a₀
  have hτg' : τ (laurentMonomial c.e a₀) = C (laurentMonomial c.e a₀) * U := hτg
  have hcg : CoeffsIn (Desingularization.LogRegularModels.spanIn R {laurentMonomial c.e a₀}) (τ (laurentMonomial c.e a₀)) := by
    rw [hτg', mul_comm]; exact coeffsIn_spanIn_mul hU (UnitsWithCoeffs.coeffsIn_C_spanIn R _)
  exact coeffsIn_spanIn_self_of_mem_radical hB hpt τ.toRingHom (laurentMonomial c.e a₀) m h0 hR (LaurentMonomialNonUnits.laurentMonomial_ne_zero c.e a₀) hcg hm.1 hm.2.1
    (mem_radical_singleton_of_radical_eq hg hb hm.2.2)

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_mem_isUnitIn_div_of_mem_spanIn {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {m : K} (hm : m ≠ 0) {S : Set K}
    (hS : S ⊆ Desingularization.LogRegularModels.spanIn R {m}) (hmS : m ∈ Desingularization.LogRegularModels.spanIn R S) : ∃ s ∈ S, Desingularization.LogRegularModels.IsUnitIn R (m / s) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨P, hP⟩ : ∃ P : Submodule R K, (P : Set K) = Desingularization.LogRegularModels.nonUnits R := ⟨Submodule.span R _, C.maxl.symm⟩
  let N : Submodule R K := P.map (LinearMap.mulLeft R m)
  have hSN : S ⊆ (N : Set K) := by
    intro s hs
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hS hs)
    rw [Subalgebra.smul_def, smul_eq_mul] at ht
    have htR : (t : K) ∈ R := t.2
    by_cases hu : Desingularization.LogRegularModels.IsUnitIn R (t : K)
    · exfalso
      apply hno s hs
      have ht0 : (t : K) ≠ 0 := hu.2.1
      have : m / s = (t : K)⁻¹ := by rw [← ht]; field_simp
      rw [this]
      exact ⟨hu.2.2, inv_ne_zero ht0, by rw [inv_inv]; exact htR⟩
    · have htP : (t : K) ∈ (P : Set K) := by rw [hP]; exact ⟨htR, hu⟩
      exact ⟨t, htP, by simp [LinearMap.mulLeft_apply, ← ht, mul_comm]⟩
  have hmN : m ∈ N := by
    have : Submodule.span R S ≤ N := Submodule.span_le.2 hSN
    exact this hmS
  obtain ⟨t, htP, htm⟩ := hmN
  simp only [LinearMap.mulLeft_apply] at htm
  have ht1 : t = 1 := by
    have : m * t = m * 1 := by rw [mul_one]; exact htm
    exact mul_left_cancel₀ hm this
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.nonUnits R := by rw [← hP, ← ht1]; exact htP
  exact h1.2 (isUnitIn_one R)

end MonomialFormTaylor
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
