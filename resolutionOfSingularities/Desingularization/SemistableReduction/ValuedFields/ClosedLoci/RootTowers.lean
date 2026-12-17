import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralJacobian
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature

theorem finrank_comp {E : Type u} [Field E] (σ1 σ2 : E →+* E) :
    Module.finrank (σ1.comp σ2).fieldRange E =
      Module.finrank σ1.fieldRange E * Module.finrank σ2.fieldRange E := by
  have hA : (σ1.comp σ2).fieldRange = σ2.fieldRange.map σ1 := (RingHom.map_fieldRange σ1 σ2).symm
  have hB : σ1.fieldRange = (⊤ : Subfield E).map σ1 := RingHom.fieldRange_eq_map σ1
  have hle : (σ1.comp σ2).fieldRange ≤ σ1.fieldRange := by
    intro y hy
    obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.mp hy
    exact RingHom.mem_fieldRange.mpr ⟨σ2 x, rfl⟩
  have h := Subfield.relfinrank_mul_finrank_top hle
  have hr : Subfield.relfinrank (σ1.comp σ2).fieldRange σ1.fieldRange =
      Module.finrank σ2.fieldRange E := by
    rw [hA, hB, Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]
  rw [hr] at h
  rw [← h, mul_comm]

theorem automorphism_X {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] :
    autIdentityComponent (fun m => (X m : series j P)) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, by simp⟩, by rw [jacobian_X]; simp⟩, fun m => by simp⟩
  rw [coeff_X]; split_ifs <;> simp

theorem isTower_root (p : ℕ) [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    (a : Fin j) {π : P} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) : IsTower p 1 (artinSchreier p a π) := by
  have hc : ∀ m, constantCoeff (artinSchreier p a π m : series j P) = 0 := by
    intro m; unfold artinSchreier; split_ifs
    · have : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      simp [zero_pow this]
    · simp
  have hs : HasSubst (artinSchreier p a π : Fin j → series j P) := hasSubst_of_constantCoeff_zero hc
  have ht : IsTower p (0 + 1) _ := IsTower.step 0 (fun m => (X m : series j P)) a π (fun m => X m)
    (IsTower.base (p := p) _ automorphism_X) h0 h1 automorphism_X
  have he : (fun m => (subst (fun m => (X m : series j P)) (subst (artinSchreier p a π : Fin j → series j P)
      ((X m : series j P)) : series j P) : series j P)) = artinSchreier p a π := by
    funext m
    rw [subst_X hs]
    exact congrFun (subst_self (R := P) (σ := Fin j)) _
  rw [he] at ht
  exact ht

theorem map_comp_eq (p : ℕ) {j : ℕ} {R S : Type u} [NormedField R] [NormedField S] (f : R →+* S)
    (a : Fin j) (π : R) (m : Fin j) :
    MvPowerSeries.map f (artinSchreier p a π m : series j R) = artinSchreier p a (f π) m := by
  unfold artinSchreier; split_ifs <;> simp [map_X, map_C]

end Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature
