import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
import Desingularization.CompleteValuedFields.IntegralSeries
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PartialDerivatives

theorem finrank_fieldRange_comp {E : Type u} [Field E] (σ1 σ2 : E →+* E) :
    Module.finrank (σ1.comp σ2).fieldRange E =
      Module.finrank σ1.fieldRange E * Module.finrank σ2.fieldRange E := by
  have hA : (σ1.comp σ2).fieldRange = σ2.fieldRange.map σ1 :=
    (RingHom.map_fieldRange σ1 σ2).symm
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

theorem isAutFixingOrigin_X {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] :
    IsAutFixingOrigin (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, by simp⟩, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]; simp⟩, fun m => by simp⟩
  rw [coeff_X]
  split_ifs <;> simp

theorem isArtinSchreierTower_one_artinSchreierSubst (p : ℕ) [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
    [IsUltrametricDist P]
    (a : Fin j) {π : P} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) : IsArtinSchreierTower p 1 (artinSchreierSubst p a π) := by
  have hc : ∀ m, constantCoeff (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
    intro m
    unfold artinSchreierSubst
    split_ifs
    · have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      simp [zero_pow hp]
    · simp
  have hs : HasSubst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := hasSubst_of_constantCoeff_zero hc
  have ht : IsArtinSchreierTower p (0 + 1) _ :=
    IsArtinSchreierTower.step 0 (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) a π (fun m => X m)
      (IsArtinSchreierTower.base (p := p) _ isAutFixingOrigin_X) h0 h1 isAutFixingOrigin_X
  have he : (fun m => (subst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
      ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = artinSchreierSubst p a π := by
    funext m
    rw [subst_X hs]
    exact congrFun (subst_self (R := P) (σ := Fin j)) _
  rw [he] at ht
  exact ht

theorem map_artinSchreierSubst (p : ℕ) {j : ℕ} {R S : Type u} [NormedField R] [NormedField S] (f : R →+* S)
    (a : Fin j) (π : R) (m : Fin j) :
    MvPowerSeries.map f (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R) = artinSchreierSubst p a (f π) m := by
  unfold artinSchreierSubst
  split_ifs <;> simp [map_X, map_C]

end Desingularization.SemistableReduction.UniversalPolydiscs.PartialDerivatives
