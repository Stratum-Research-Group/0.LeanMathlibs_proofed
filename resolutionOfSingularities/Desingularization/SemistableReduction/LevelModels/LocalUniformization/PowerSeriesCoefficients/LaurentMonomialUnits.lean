import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialRatioSubgroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  (unitsSubgroup R).mul_mem (x := Units.mk0 x hx.2.1) (y := Units.mk0 y hy.2.1) hx hy
theorem isUnitIn_inv {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩
theorem isUnitIn_div {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact isUnitIn_mul hx (isUnitIn_inv hy)

noncomputable def laurentMonomialUnit {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i
theorem laurentMonomial_eq_laurentMonomialUnit {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a = (laurentMonomialUnit e a : K) := rfl
theorem laurentMonomialUnit_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : laurentMonomialUnit e (Pi.single i 1) = e i := by
  unfold laurentMonomialUnit
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem isUnitIn_one {R : Subalgebra vk.integer K} : IsUnitIn R (1 : K) := ⟨one_mem R, one_ne_zero, by rw [inv_one]; exact one_mem R⟩
theorem isUnitIn_zpow {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) (n : ℤ) : IsUnitIn R (x ^ n) := by
  have := (unitsSubgroup R).zpow_mem (x := Units.mk0 x hx.2.1) hx n
  change IsUnitIn R ((Units.mk0 x hx.2.1 ^ n : Kˣ) : K) at this
  rwa [Units.val_zpow_eq_zpow_val, Units.val_mk0] at this
theorem isUnitIn_prod {R : Subalgebra vk.integer K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsUnitIn R) (fun _ _ ha hb => isUnitIn_mul ha hb) isUnitIn_one h

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom vk K σ} {z ξ : Subalgebra vk.integer K} {π : IdealSheaf vk K}

theorem Hypotheses.exists_logCoordinates (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) (hQ : TermMemMonomialsAndNonUnitIff vk) (hC : ContractionFinitelyGenerated vk) (hL : MapsFieldOfDefinitionToPowerSeries vk ⇑τ)
    (hc0 : ∃ c : k, c ≠ 0 ∧ vk c < 1 ∧ algebraMap k K c ∈ π z)
    (hcM : ∀ b : k, b ≠ 0 → vk b ≤ 1 → algebraMap k K b ∈ monomials π z) (H : Hypotheses τ z ξ π)
    (c : LogCoordinates ξ (π ξ)) : ∃ e' : Fin c.r → Kˣ, (∀ q ∈ c.monoid, q.1 ≠ 0 → monomialTerm e' q ∈ monomials π z ∧
      IsUnitIn ξ (monomialTerm c.e q / monomialTerm e' q) ∧ (IsUnitIn ξ (monomialTerm c.e q) ↔ IsUnitIn z (monomialTerm e' q))) ∧
      ∀ i, IsUnitIn ξ ((e' i : K) / c.e i) := by
  classical
  have hψ : ∀ q, q ∈ c.monoid → q.1 ≠ 0 → ∃ m' ∈ monomials π z, IsUnitIn ξ (monomialTerm c.e q / m') ∧ (IsUnitIn ξ (monomialTerm c.e q) ↔ IsUnitIn z m') :=
    fun q hq h0 => H.exists_mem_monomials_isUnitIn_div hB hA hK hC hL hc0 (hQ K π ξ (H.isPoint_larger hB) (H.ideal_larger_subset hB) c q hq h0).1
  choose! ψ hψm hψu hψi using hψ
  have hψ0 : ∀ q, q ∈ c.monoid → q.1 ≠ 0 → ψ q ≠ 0 := fun q hq h0 => (hψm q hq h0).2.1
  have hcst : ∀ i : Fin c.r, ∃ a : k, a ≠ 0 ∧ (a, (0 : Fin c.r → ℤ)) ∈ c.monoid ∧ (a, Pi.single i 1) ∈ c.monoid := by
    intro i
    obtain ⟨a, ha0, -, ha⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_forall_mem_polytopeMonoid (vk := vk) c.t
      {((1 : k), (0 : Fin c.r → ℤ)), ((1 : k), Pi.single i 1)}
    refine ⟨a, ha0, ?_, ?_⟩
    · have := ha _ (Finset.mem_insert_self _ _); simp only [mul_one] at this; exact this
    · have := ha _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); simp only [mul_one] at this; exact this
  choose a ha0 haB haA using hcst
  have hk0 : ∀ b : k, b ≠ 0 → algebraMap k K b ≠ 0 := fun b hb => (map_ne_zero _).2 hb
  let e' : Fin c.r → Kˣ := fun i => Units.mk0 (ψ (a i, Pi.single i 1) / ψ (a i, 0))
    (div_ne_zero (hψ0 _ (haA i) (ha0 i)) (hψ0 _ (haB i) (ha0 i)))
  have hterm1 : ∀ i, monomialTerm c.e (a i, Pi.single i 1) = algebraMap k K (a i) * c.e i := fun i => by
    show algebraMap k K (a i) * ((laurentMonomialUnit c.e (Pi.single i 1) : Kˣ) : K) = _
    rw [laurentMonomialUnit_single]
  have hcoord : ∀ i, IsUnitIn ξ ((e' i : K) / c.e i) := fun i => by
    have h1 := isUnitIn_inv (hψu _ (haA i) (ha0 i))
    have h2 := isUnitIn_inv (hψu _ (haB i) (ha0 i))
    have hA0 := hψ0 _ (haA i) (ha0 i)
    have hB0 := hψ0 _ (haB i) (ha0 i)
    have he0 := (c.e i).ne_zero
    have hc0' := hk0 _ (ha0 i)
    have e1 : ((e' i : K) / c.e i) = (monomialTerm c.e (a i, Pi.single i 1) / ψ (a i, Pi.single i 1))⁻¹ /
        (monomialTerm c.e (a i, 0) / ψ (a i, 0))⁻¹ := by
      rw [hterm1, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const]
      simp only [e', Units.val_mk0]
      field_simp
    rw [e1]; exact isUnitIn_div h1 h2
  have hkG : ∀ b : k, (hb : b ≠ 0) → Units.mk0 (algebraMap k K b) (hk0 b hb) ∈ monomialRatioSubgroup π z H.sub := by
    intro b hb
    rcases le_total (vk b) 1 with h | h
    · exact ⟨_, hcM b hb h, 1, one_mem_monomials H.sub, by simp⟩
    · have h' : vk b⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
      exact ⟨1, one_mem_monomials H.sub, _, hcM b⁻¹ (inv_ne_zero hb) h', by simp [map_inv₀]⟩
  have he'G : ∀ i, e' i ∈ monomialRatioSubgroup π z H.sub := fun i =>
    ⟨_, hψm _ (haA i) (ha0 i), _, hψm _ (haB i) (ha0 i), rfl⟩
  refine ⟨e', fun q hq h0 => ?_, hcoord⟩
  have hq0 := hψ0 q hq h0
  let x : Kˣ := Units.mk0 (algebraMap k K q.1) (hk0 _ h0) * (∏ i, e' i ^ q.2 i) * (Units.mk0 (ψ q) hq0)⁻¹
  have hxv : (x : K) = monomialTerm e' q / ψ q := by
    simp only [x, monomialTerm, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_mul_inv]
  have hxG : x ∈ monomialRatioSubgroup π z H.sub :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (hkG q.1 h0) (Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (he'G i) _))
      (Subgroup.inv_mem _ ⟨ψ q, hψm q hq h0, 1, one_mem_monomials H.sub, by simp⟩)
  have hxξ : x ∈ unitsSubgroup ξ := by
    have hk : (x : K) = (monomialTerm c.e q / ψ q) * ∏ i, ((e' i : K) / c.e i) ^ q.2 i := by
      rw [hxv]
      simp only [monomialTerm, Units.coe_prod, Units.val_zpow_eq_zpow_val, div_zpow, Finset.prod_div_distrib]
      have : (∏ i, ((c.e i : Kˣ) : K) ^ q.2 i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (c.e i).ne_zero
      field_simp
    change IsUnitIn ξ (x : K)
    rw [hk]
    exact isUnitIn_mul (hψu q hq h0) (isUnitIn_prod _ _ fun i _ => isUnitIn_zpow (hcoord i) _)
  have hxz : IsUnitIn z (x : K) := H.mem_unitsSubgroup_of_mem_monomialRatioSubgroup hB hK hL hxG hxξ
  have htv : monomialTerm e' q = (x : K) * ψ q := by rw [hxv]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [htv]; exact mul_mem_monomials_of_isUnitIn hxz (hψm q hq h0)
  · have e2 : monomialTerm c.e q / monomialTerm e' q = (monomialTerm c.e q / ψ q) / (x : K) := by rw [htv]; ring
    rw [e2]; exact isUnitIn_div (hψu q hq h0) (isUnitIn_mono (H.le hB) hxz)
  · rw [hψi q hq h0, htv]
    constructor
    · intro h; exact isUnitIn_mul hxz h
    · intro h
      have e3 : ψ q = (x : K)⁻¹ * ((x : K) * ψ q) := by field_simp
      rw [e3]; exact isUnitIn_mul (isUnitIn_inv hxz) h

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
