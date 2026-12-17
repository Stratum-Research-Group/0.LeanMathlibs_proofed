import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerSeriesModel

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {R : Type u} [CommRing R]

theorem coeff_teichmullerSeries_eq_teichmuller (x : TeichmullerSeries p e R) (g : ℝ) : (teichmullerSeries x).coeff g = WittVector.teichmuller p (x.coeff g) := rfl

theorem teichmullerSeries_zeroSeries : teichmullerSeries (zeroSeries : TeichmullerSeries p e R) = 0 := by
  refine HahnSeries.ext (funext fun g => ?_)
  rw [coeff_teichmullerSeries_eq_teichmuller]
  exact WittVector.teichmuller_zero p

theorem teichmullerSeries_single (g : ℝ) (a : R) : teichmullerSeries (single g a : TeichmullerSeries p e R) = HahnSeries.single g (WittVector.teichmuller p a) := by
  refine HahnSeries.ext (funext fun k => ?_)
  rw [coeff_teichmullerSeries_eq_teichmuller]
  by_cases h : k = g
  · subst h
    simp [coeff, single]
  · simp [coeff, single, HahnSeries.coeff_single_of_ne h]

theorem teichmullerSeries_single_mul (g : ℝ) (a : R) (x : TeichmullerSeries p e R) :
    teichmullerSeries (⟨HahnSeries.single g a * x.toH⟩ : TeichmullerSeries p e R) = HahnSeries.single g (WittVector.teichmuller p a) * teichmullerSeries x := by
  refine HahnSeries.ext (funext fun k => ?_)
  obtain ⟨h, rfl⟩ : ∃ h, k = h + g := ⟨k - g, by ring⟩
  rw [coeff_teichmullerSeries_eq_teichmuller, HahnSeries.coeff_single_mul_add, coeff_teichmullerSeries_eq_teichmuller]
  change WittVector.teichmuller p ((HahnSeries.single g a * x.toH).coeff (h + g)) = _
  rw [HahnSeries.coeff_single_mul_add, map_mul]
  rfl

end

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {R : Type u} [CommRing R] [CharP R p] [PerfectRing R p]

theorem reduce_eq_iff [RingModel p e R] (α : WittHahnSeries p R) (x : TeichmullerSeries p e R) : RingModel.red (e := e) α = x ↔ MemNullIdeal e (α - teichmullerSeries x) := by
  rw [← RingModel.ker_red, map_sub, RingModel.red_teichmullerSeries, sub_eq_zero]

end

theorem zero_and_one_eq_single : ZeroAndOneEqSingle.{u} := by
  intro p _ e _ R _ _ _ _
  constructor
  · rw [← RingModel.red_teichmullerSeries (zeroSeries : TeichmullerSeries p e R), teichmullerSeries_zeroSeries, map_zero]
  · rw [← RingModel.red_teichmullerSeries (single 0 1 : TeichmullerSeries p e R), teichmullerSeries_single, map_one]
    exact (map_one (RingModel.red (p := p) (e := e) (R := R))).symm

theorem singleMulSingle_of_singleSubPMemNullIdeal (h : SingleSubPMemNullIdeal.{u}) : SingleMulSingle.{u} := by
  intro p _ e he R _ _ _ _
  constructor
  · intro g k a b
    calc (single g a * single k b : TeichmullerSeries p e R)
        = RingModel.red (teichmullerSeries (single g a : TeichmullerSeries p e R)) * RingModel.red (teichmullerSeries (single k b : TeichmullerSeries p e R)) := by rw [RingModel.red_teichmullerSeries, RingModel.red_teichmullerSeries]
      _ = RingModel.red (teichmullerSeries (single (g + k) (a * b) : TeichmullerSeries p e R)) := by
          rw [← map_mul, teichmullerSeries_single, teichmullerSeries_single, teichmullerSeries_single, HahnSeries.single_mul_single, (WittVector.teichmuller p).map_mul]
      _ = _ := RingModel.red_teichmullerSeries _
  · have h1 := (RingModel.ker_red (p := p) (e := e) (R := R) _).2 (h p e he R)
    rw [map_sub, sub_eq_zero, map_natCast, map_natCast] at h1
    rw [← h1, ← RingModel.red_teichmullerSeries (single e 1 : TeichmullerSeries p e R), teichmullerSeries_single, map_one]

theorem coeff_single_mul : CoeffSingleMul.{u} := by
  intro p _ e _ R _ _ _ _ g h a x
  have h1 : (single g a * x : TeichmullerSeries p e R) = ⟨HahnSeries.single g a * x.toH⟩ := by
    rw [← RingModel.red_teichmullerSeries (⟨HahnSeries.single g a * x.toH⟩ : TeichmullerSeries p e R), teichmullerSeries_single_mul, map_mul, ← teichmullerSeries_single, RingModel.red_teichmullerSeries, RingModel.red_teichmullerSeries]
  rw [h1, add_comm]
  exact HahnSeries.coeff_single_mul_add

theorem ringModelSubsingleton_of_existsUniqueRepresentative (h : ExistsUniqueTeichmullerRepresentative.{u}) : RingModelSubsingleton.{u} := by
  intro p _ e he R _ _ _
  constructor
  intro M₁ M₂
  have hred : ∀ α : WittHahnSeries p R, M₁.red α = M₂.red α := fun α =>
    (h p e he R α).1.unique ((@reduce_eq_iff p _ e R _ _ _ M₁ α _).1 rfl) ((@reduce_eq_iff p _ e R _ _ _ M₂ α _).1 rfl)
  have hring : M₁.toCommRing = M₂.toCommRing := by
    apply CommRing.ext
    · funext x y
      have h1 := M₁.red.map_add (teichmullerSeries x) (teichmullerSeries y)
      have h2 := M₂.red.map_add (teichmullerSeries x) (teichmullerSeries y)
      rw [M₁.red_teichmullerSeries, M₁.red_teichmullerSeries] at h1
      rw [M₂.red_teichmullerSeries, M₂.red_teichmullerSeries] at h2
      exact h1.symm.trans ((hred _).trans h2)
    · funext x y
      have h1 := M₁.red.map_mul (teichmullerSeries x) (teichmullerSeries y)
      have h2 := M₂.red.map_mul (teichmullerSeries x) (teichmullerSeries y)
      rw [M₁.red_teichmullerSeries, M₁.red_teichmullerSeries] at h1
      rw [M₂.red_teichmullerSeries, M₂.red_teichmullerSeries] at h2
      exact h1.symm.trans ((hred _).trans h2)
  obtain ⟨r₁, a₁, k₁⟩ := M₁
  obtain ⟨r₂, a₂, k₂⟩ := M₂
  subst hring
  have : r₁ = r₂ := RingHom.ext hred
  subst this
  rfl

theorem ringModelExists_of_isIdeal_of_representative (ha : NullIdealIsIdeal.{u}) (hc : ExistsUniqueTeichmullerRepresentative.{u}) : RingModelExists.{u} := by
  intro p _ e he R _ _ _
  obtain ⟨N, hN⟩ := ha p e he R
  have hbij : Function.Bijective (fun x : TeichmullerSeries p e R => Ideal.Quotient.mk N (teichmullerSeries x)) := by
    constructor
    · intro x y hxy
      have h1 : MemNullIdeal e (teichmullerSeries x - teichmullerSeries y) := (hN _).1 (Ideal.Quotient.eq.1 hxy)
      have h2 : MemNullIdeal e (teichmullerSeries x - teichmullerSeries x) := (hN _).1 (by rw [sub_self]; exact N.zero_mem)
      exact (hc p e he R (teichmullerSeries x)).1.unique h2 h1
    · intro q
      obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨x, hx, -⟩ := (hc p e he R α).1
      exact ⟨x, (Ideal.Quotient.eq.2 ((hN _).2 hx)).symm⟩
  let φ : TeichmullerSeries p e R ≃ WittHahnSeries p R ⧸ N := Equiv.ofBijective _ hbij
  let _ : CommRing (TeichmullerSeries p e R) := φ.commRing
  refine ⟨{ red := (φ.ringEquiv.symm : (WittHahnSeries p R ⧸ N) →+* TeichmullerSeries p e R).comp (Ideal.Quotient.mk N), red_teichmullerSeries := ?_, ker_red := ?_ }⟩
  · intro x
    exact φ.symm_apply_apply x
  · intro α
    rw [← hN, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.comp_apply]
    exact map_eq_zero_iff _ φ.ringEquiv.symm.injective

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
