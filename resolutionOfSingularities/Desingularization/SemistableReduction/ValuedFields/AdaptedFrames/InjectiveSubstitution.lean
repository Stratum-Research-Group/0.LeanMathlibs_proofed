import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MaximalExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DiskRestriction
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdmissibleAutomorphism
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.HahnSeriesAlgClosed
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SubstitutionInverse
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem bijective_of_injective [CharP P p] [CompleteSpace P] (hT : HullDynamics.towerOfExtensions.{u} p) (hM : HullDynamics.IsMaximallyComplete P)
    {r : ℕ} {w : Fin j → series j P} (ht : HullDynamics.IsTower p r w)
    (hinj : ∀ a a' : Fin j → P, IsInDomain a → IsInDomain a' → (∀ m, evalAt a (w m) = evalAt a' (w m)) → a = a') :
    HullDynamics.autIdentityComponent w := by
  have hac : IsAlgClosed P := hM.ac
  obtain ⟨-, -, -, hQ⟩ := hT j P hM r w ht
  obtain ⟨-, -, hcard⟩ := hQ P (RingHom.id P) (fun x => rfl)
  have h1 := hcard hac (fun _ => 0) (fun m => by simp)
  have e : ∀ m, map (RingHom.id P) (w m) = w m := fun m => by simp
  simp only [e] at h1
  have hle : {a : Fin j → P | IsInDomain a ∧ ∀ m, evalAt a (w m) = (fun _ => (0 : P)) m}.encard ≤ 1 := by
    rw [Set.encard_le_one_iff]
    rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
    exact hinj a b ha hb fun m => (hA m).trans (hB m).symm
  rw [h1] at hle
  have hp1 : p ^ r ≤ 1 := by exact_mod_cast hle
  have hr0 : r = 0 := by
    by_contra hr
    have := Nat.one_lt_pow hr (Fact.out : p.Prime).one_lt
    omega
  subst hr0
  cases ht with
  | base v hv => exact hv

theorem subst_inverse [CompleteSpace P] {w : Fin j → series j P} (hw : HullDynamics.autIdentityComponent w) {g : series j P}
    (hg : IsBounded g) : ∃ g' : series j P, IsBounded g' ∧ g = subst w g' := by
  obtain ⟨σ', hσ, hwσ, -⟩ := SeriesComposition.isAutomorphism_inv hw.1
  obtain ⟨ρ, h0, h1, hA⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hw.1
  obtain ⟨ρ', h0', h1', hA'⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hσ
  have hA2 := SeriesComposition.isAdmissible_mono hA (le_max_left ρ ρ')
  have hA2' := SeriesComposition.isAdmissible_mono hA' (le_max_right ρ ρ')
  have hm0 : 0 ≤ max ρ ρ' := le_max_of_le_left h0
  have hm1 : max ρ ρ' < 1 := max_lt h1 h1'
  refine ⟨comparison σ' g, SeriesComposition.hasBoundedCoeffs_comp hA2' hm0 hm1.le hg, ?_⟩
  rw [← SeriesComposition.comp_eq_subst hw.2, SeriesComposition.comp_comp hA2 hA2' hm0 hm1 hg]
  have e : (fun m => comparison w (σ' m)) = fun m => (X m : series j P) := funext hwσ
  rw [e, SeriesComposition.comp_X_eq_self]

theorem hasBoundedCoeffs_of_upper {n : ℕ} (hj : j ≤ n) {g : series j P} (hg : IsBounded (chartLift hj g)) : IsBounded g := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun d => by rw [← ShiftVariableChange.coeff_shift_map hj g d]; exact hC _⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SubstitutionInverse
