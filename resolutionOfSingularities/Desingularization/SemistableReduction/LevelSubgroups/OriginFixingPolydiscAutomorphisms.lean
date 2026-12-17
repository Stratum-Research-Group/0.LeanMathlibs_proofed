import Desingularization.SemistableReduction.LevelSubgroups.LevelTaylorProperties
import Desingularization.SemistableReduction.LevelSubgroups.BaseVariableExtension
import Desingularization.CompleteValuedFields.PolydiscAutomorphism
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.OriginFixingAutomorphism
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem isAutFixingOrigin_of_injective_on_openPolydisc [CharP P p] [CompleteSpace P] (hT : UniversalPolydiscs.TowerProperties.{u} p) (hM : UniversalPolydiscs.IsMaximalValuedField P)
    {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : UniversalPolydiscs.IsArtinSchreierTower p r w)
    (hinj : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) → a = a') :
    UniversalPolydiscs.IsAutFixingOrigin w := by
  have hac : IsAlgClosed P := hM.ac
  obtain ⟨-, -, -, hQ⟩ := hT j P hM r w ht
  obtain ⟨-, -, hcard⟩ := hQ P (RingHom.id P) (fun x => rfl)
  have h1 := hcard hac (fun _ => 0) (fun m => by simp)
  have e : ∀ m, map (RingHom.id P) (w m) = w m := fun m => by simp
  simp only [e] at h1
  have hle : {a : Fin j → P | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = (fun _ => (0 : P)) m}.encard ≤ 1 := by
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

theorem exists_isBdd_eq_subst_of_isAutFixingOrigin [CompleteSpace P] {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : UniversalPolydiscs.IsAutFixingOrigin w) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ∃ g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧ g = subst w g' := by
  obtain ⟨σ', hσ, hwσ, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hw.1
  obtain ⟨ρ, h0, h1, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw.1
  obtain ⟨ρ', h0', h1', hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  have hA2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA (le_max_left ρ ρ')
  have hA2' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA' (le_max_right ρ ρ')
  have hm0 : 0 ≤ max ρ ρ' := le_max_of_le_left h0
  have hm1 : max ρ ρ' < 1 := max_lt h1 h1'
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA2' hm0 hm1.le hg, ?_⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw.2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA2 hA2' hm0 hm1 hg]
  have e : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (σ' m)) = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := funext hwσ
  rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

theorem isBdd_of_isBdd_extendVars {n : ℕ} (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj g)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun d => by rw [← FiberBlockHomogeneity.coeff_mapDomain_castLE_extendVars hj g d]; exact hC _⟩

end Desingularization.SemistableReduction.AnalyticFrames.OriginFixingAutomorphism
