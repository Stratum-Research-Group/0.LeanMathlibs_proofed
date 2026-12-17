import Desingularization.SemistableReduction.SeriesFamilies.LexLowestCoeff
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.NormalizationPreservesCoeffs
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem mem_spanIn_of_le {R O : Subalgebra k K} (hRO : R ≤ O) {S : Set K} {x : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    x ∈ Desingularization.LogRegularModels.spanIn O S := by
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span O S
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have := Submodule.smul_mem (Submodule.span O S) (⟨r, hRO r.2⟩ : O) hy
    rw [Subalgebra.smul_def, smul_eq_mul] at this ⊢
    exact this

theorem hasCoeffsIn_C_inv_pow_mul_of_mem_span_pow {R O : Subalgebra k K} (τ : SeriesAlgHom k K σ) {I : Set K} {g : K}
    (hk : ∀ r ∈ R, HasCoeffsIn (O : Set K) (τ r)) (hI : ∀ i ∈ I, HasCoeffsIn (O : Set K) (C g⁻¹ * τ i)) :
    ∀ (j : ℕ), ∀ y ∈ ((Submodule.span R I) ^ j : Submodule R K), HasCoeffsIn (O : Set K) (C (g⁻¹ ^ j) * τ y) := by
  have h1 : ∀ y ∈ Submodule.span R I, HasCoeffsIn (O : Set K) (C g⁻¹ * τ y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hI x hx
    | zero => intro d; simp
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact hasCoeffsIn_add (O := O.toSubring) hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_left_comm]
      exact hasCoeffsIn_mul (O := O.toSubring) (hk r r.2) hx
  intro j
  induction j with
  | zero =>
    intro y hy
    rw [pow_zero, Submodule.mem_one] at hy
    obtain ⟨r, rfl⟩ := hy
    rw [pow_zero, map_one, one_mul]
    exact hk _ r.2
  | succ j ih =>
    intro y hy
    rw [Submodule.pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun m hm n hn => ?_) (fun x y hx hy => ?_)
    · have : C (g⁻¹ ^ (j + 1)) * τ (m * n) = (C (g⁻¹ ^ j) * τ m) * (C g⁻¹ * τ n) := by
        rw [map_mul, pow_succ, map_mul]; ring
      rw [this]; exact hasCoeffsIn_mul (O := O.toSubring) (ih m hm) (h1 n hn)
    · rw [map_add, mul_add]; exact hasCoeffsIn_add (O := O.toSubring) hx hy

theorem exists_forall_coeff_mem_spanIn_coeff (hB : SubalgebraSpectrumProperties k) {R O : Subalgebra k K} (hR : IsNoetherianRing R) (hRO : R ≤ O) (hO : IsValuationSubalgebra O)
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) : ∃ e0, ∀ d, coeff d F ∈ Desingularization.LogRegularModels.spanIn O {coeff e0 F} := by
  obtain ⟨-, -, hOp⟩ := hB.val hO
  obtain ⟨T, hTS, hTfin, hTspan⟩ := hB.fin_span (S := Set.range fun d => coeff d F) hR
    (by rintro _ ⟨d, rfl⟩; exact hF d)
  obtain ⟨b, hb, hbspan⟩ := hOp (insert (coeff 0 F) T) (hTfin.insert _) ⟨_, Set.mem_insert _ _⟩
  have hbc : ∃ e0, b = coeff e0 F := by
    rcases hb with rfl | hb
    · exact ⟨0, rfl⟩
    · obtain ⟨e, he⟩ := hTS hb; exact ⟨e, he.symm⟩
  obtain ⟨e0, rfl⟩ := hbc
  refine ⟨e0, fun d => ?_⟩
  rw [← hbspan]
  have h1 : coeff d F ∈ Desingularization.LogRegularModels.spanIn R T := by
    rw [hTspan]; exact Submodule.subset_span ⟨d, rfl⟩
  exact Submodule.span_mono (Set.subset_insert _ _) (mem_spanIn_of_le hRO h1)

theorem mem_span_nonUnits_iff (hB : SubalgebraSpectrumProperties k) {O : Subalgebra k K} (hO : IsLocalSubalgebra O) (y : K) :
    y ∈ Submodule.span O (Desingularization.LogRegularModels.nonUnits O) ↔ y ∈ Desingularization.LogRegularModels.nonUnits O := by
  have := hB.nonU_add hO
  change ((Submodule.span O (Desingularization.LogRegularModels.nonUnits O) : Set K)) = Desingularization.LogRegularModels.nonUnits O at this
  rw [← SetLike.mem_coe, this]

theorem not_pow_eq_of_coeffs_nonUnits (hB : SubalgebraSpectrumProperties k) [Finite σ] {O : Subalgebra k K} (hO : IsLocalSubalgebra O) {H : MvPowerSeries σ K}
    (hH : HasCoeffsIn (O : Set K) H) (e0 : σ →₀ ℕ) (he0 : Desingularization.LogRegularModels.IsUnitIn O (coeff e0 H)) (n : ℕ) (Y : MvPowerSeries σ K)
    (hY : ∀ d, coeff d Y ∈ Desingularization.LogRegularModels.nonUnits O) (heq : H ^ n = Y) : False := by
  classical
  letI : LinearOrder σ := LinearOrder.lift' (Finite.equivFin σ) (Finite.equivFin σ).injective
  have wf : WellFounded (fun a b : σ →₀ ℕ => toLex a < toLex b) :=
    InvImage.wf toLex (Finsupp.Lex.wellFoundedLT_of_finite (α := σ) (N := ℕ))
  let NS := Submodule.span O (Desingularization.LogRegularModels.nonUnits O)
  let M : AddSubmonoid K := NS.toAddSubmonoid
  have hMm : ∀ y, y ∈ M ↔ y ∈ Desingularization.LogRegularModels.nonUnits O := mem_span_nonUnits_iff hB hO
  have hM : ∀ x ∈ O.toSubring, ∀ y ∈ M, x * y ∈ M := by
    intro x hx y hy
    have := Submodule.smul_mem NS (⟨x, hx⟩ : O) hy
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  obtain ⟨e, he, hmin⟩ := wf.has_min {d | coeff d H ∉ Desingularization.LogRegularModels.nonUnits O} ⟨e0, fun h => h.2 he0⟩
  have hlow : ∀ e', toLex e' < toLex e → coeff e' H ∈ M := by
    intro e' he'
    rw [hMm]; by_contra hc; exact hmin e' hc he'
  obtain ⟨-, m, hm, hmeq⟩ := coeff_pow_of_lex_lowest O.toSubring M hM hH e hlow n
  have hu : Desingularization.LogRegularModels.IsUnitIn O (coeff e H) := by
    by_contra hc; exact he ⟨hH e, hc⟩
  have hc : coeff (n • e) (H ^ n) ∈ M := by rw [hMm, heq]; exact hY _
  have hun : coeff e H ^ n ∈ M := by
    have : coeff e H ^ n = coeff (n • e) (H ^ n) - m := by rw [hmeq]; ring
    rw [this]; exact NS.sub_mem hc hm
  rw [hMm] at hun
  apply hun.2
  refine ⟨O.pow_mem hu.1 n, pow_ne_zero _ hu.2.1, ?_⟩
  rw [← inv_pow]; exact O.pow_mem hu.2.2 n

end
end Desingularization.SemistableReduction.BallFamilies.NormalizationPreservesCoeffs
