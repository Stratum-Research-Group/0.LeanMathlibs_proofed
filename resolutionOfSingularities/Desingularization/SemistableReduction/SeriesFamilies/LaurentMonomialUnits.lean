import Desingularization.SemistableReduction.SeriesFamilies.MonomialRatioSubgroup
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnit_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  (unitsSubgroup R).mul_mem (x := Units.mk0 x hx.2.1) (y := Units.mk0 y hy.2.1) hx hy

theorem isUnit_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnit_div {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact isUnit_mul hx (isUnit_inv hy)

theorem exists_eq_sub_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (x : Fin r → ℤ) : ∃ a ∈ Q, ∃ b ∈ Q, x = a - b := by
  have hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', Q.add_mem ha ha', b + b', Q.add_mem hb hb', by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

noncomputable def laurentMonomialUnit {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

theorem laurentMonomial_eq_coe_unit {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a = (laurentMonomialUnit e a : K) := rfl

theorem laurentMonomialUnit_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomialUnit e (a - b) = laurentMonomialUnit e a * (laurentMonomialUnit e b)⁻¹ := by
  simp [laurentMonomialUnit, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

theorem laurentMonomialUnit_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : laurentMonomialUnit e (Pi.single i 1) = e i := by
  unfold laurentMonomialUnit
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

section
variable {σ : Type} [Finite σ] {τ : SeriesAlgHom k K σ} {z ξ : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}

theorem DescentHypotheses.exists_monomial_coords (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k) (hQ : MonoidMonomialsAreMonomial k) (H : DescentHypotheses τ z ξ π)
    (c : Desingularization.LogRegularModels.LogCoordinates ξ (π ξ)) : ∃ e' : Fin c.r → Kˣ, ∀ a ∈ c.Q, laurentMonomial e' a ∈ Desingularization.LogRegularModels.monomials π z ∧
      Desingularization.LogRegularModels.IsUnitIn ξ (laurentMonomial c.e a / laurentMonomial e' a) ∧ (a ≠ 0 → laurentMonomial e' a ∈ Desingularization.LogRegularModels.nonUnits z) := by
  have hmq := fun a (ha : a ∈ c.Q) => hQ K π ξ (H.isPoint_localization hB) (H.localization_ideal_subset hB) c a ha
  have hψ : ∀ a, a ∈ c.Q → ∃ m' ∈ Desingularization.LogRegularModels.monomials π z, Desingularization.LogRegularModels.IsUnitIn ξ (laurentMonomial c.e a / m') ∧ (Desingularization.LogRegularModels.IsUnitIn ξ (laurentMonomial c.e a) ↔ Desingularization.LogRegularModels.IsUnitIn z m') :=
    fun a ha => H.exists_monomial_div_isUnit_of_mem_monomials hB hA hK (hmq a ha).1
  choose! ψ hψm hψu hψi using hψ
  have hg : ∀ i, ∃ a ∈ c.Q, ∃ b ∈ c.Q, Pi.single i 1 = a - b := fun i => exists_eq_sub_of_closure_eq_top c.gen _
  choose A hAQ B hBQ hAB using hg
  let Ψ : ∀ a, a ∈ c.Q → Kˣ := fun a ha => Units.mk0 (ψ a) (hψm a ha).2.1
  let w : ∀ a, a ∈ c.Q → Kˣ := fun a ha => Units.mk0 (laurentMonomial c.e a / ψ a) (hψu a ha).2.1
  have hw : ∀ a (ha : a ∈ c.Q), w a ha = laurentMonomialUnit c.e a * (Ψ a ha)⁻¹ := fun a ha => by
    ext; simp [w, Ψ, laurentMonomial_eq_coe_unit, div_eq_mul_inv]
  let e' : Fin c.r → Kˣ := fun i => Ψ (A i) (hAQ i) * (Ψ (B i) (hBQ i))⁻¹
  have hei : ∀ i, c.e i = laurentMonomialUnit c.e (A i) * (laurentMonomialUnit c.e (B i))⁻¹ := fun i => by
    rw [← laurentMonomialUnit_sub, ← hAB, laurentMonomialUnit_single]
  have hstep : ∀ i, w (B i) (hBQ i) * (w (A i) (hAQ i))⁻¹ = e' i * (c.e i)⁻¹ := fun i => by
    rw [hw (B i) (hBQ i), hw (A i) (hAQ i), hei i]
    simp only [e', mul_inv_rev, inv_inv]
    ac_rfl
  have K1 : ∀ a (ha : a ∈ c.Q), Desingularization.LogRegularModels.IsUnitIn z (laurentMonomial e' a / ψ a) := by
    intro a ha
    let x : Kˣ := laurentMonomialUnit e' a * (Ψ a ha)⁻¹
    have hxv : (x : K) = laurentMonomial e' a / ψ a := by simp [x, Ψ, laurentMonomial_eq_coe_unit, div_eq_mul_inv]
    have hxM : x ∈ monomialRatioSubgroup π z H.sub := by
      refine Subgroup.mul_mem _ (Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ ?_ _)
        (Subgroup.inv_mem _ ⟨ψ a, hψm a ha, 1, one_mem_monomials H.sub, by simp [Ψ]⟩)
      exact ⟨ψ (A i), hψm _ (hAQ i), ψ (B i), hψm _ (hBQ i), by simp [e', Ψ, div_eq_mul_inv]⟩
    have hxU : x ∈ unitsSubgroup ξ := by
      have : x = (∏ i, (w (B i) (hBQ i) * (w (A i) (hAQ i))⁻¹) ^ a i) * w a ha := by
        rw [Finset.prod_congr rfl (fun i _ => by rw [hstep i]), hw a ha]
        have h1 : ∏ i, (e' i * (c.e i)⁻¹) ^ a i = laurentMonomialUnit e' a * (laurentMonomialUnit c.e a)⁻¹ := by
          simp only [laurentMonomialUnit, mul_zpow, Finset.prod_mul_distrib, inv_zpow, Finset.prod_inv_distrib]
        rw [h1]
        simp only [x, mul_assoc, inv_mul_cancel_left]
      rw [this]
      refine Subgroup.mul_mem _ (Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _
        (Subgroup.mul_mem _ (hψu _ (hBQ i)) (Subgroup.inv_mem _ (hψu _ (hAQ i)))) _) (hψu a ha)
    have := H.mem_unitsSubgroup_of_mem_localization hB hK hxM hxU
    change Desingularization.LogRegularModels.IsUnitIn z (x : K) at this
    rwa [hxv] at this
  refine ⟨e', fun a ha => ⟨?_, ?_, fun ha0 => ⟨?_, fun hU => ?_⟩⟩⟩
  · have : laurentMonomial e' a = laurentMonomial e' a / ψ a * ψ a := by field_simp [(hψm a ha).2.1]
    rw [this]
    exact unit_mul_mem_monomials (K1 a ha) (hψm a ha)
  · have : laurentMonomial c.e a / laurentMonomial e' a = (laurentMonomial c.e a / ψ a) / (laurentMonomial e' a / ψ a) := by
      field_simp [(hψm a ha).2.1]
    rw [this]
    exact isUnit_div (hψu a ha) (isUnit_of_le (H.le hB) (K1 a ha))
  · have : laurentMonomial e' a = laurentMonomial e' a / ψ a * ψ a := by field_simp [(hψm a ha).2.1]
    rw [this]
    exact mul_mem (K1 a ha).1 (hψm a ha).1
  · have h1 : ψ a = laurentMonomial e' a / (laurentMonomial e' a / ψ a) := by
      field_simp [(hψm a ha).2.1, hU.2.1]
    have h2 : Desingularization.LogRegularModels.IsUnitIn z (ψ a) := by
      rw [h1]
      exact isUnit_div hU (K1 a ha)
    exact ((hmq a ha).2.mpr ha0).2 ((hψi a ha).mpr h2)

end
end Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
