import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.ResiduePolydiscTransport
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames.IsometricConjugation

theorem existsHullExtension_of_existsHullOver {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsHull : ExistsHullOver k p) (hFiberUniversalPolydisc : FiberIsUniversalPolydisc k p) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hBE : UniversalPolydiscs.ExistsBigExtension k) :
    ExistsHullExtension k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hF hs hP hJ hSt
  obtain ⟨-, Ψ₀, Ψ, -, hΨ₀, hΨ, hC₀, hC, hJP⟩ :=
    hFiberUniversalPolydisc K P v ι hF.vff hF.thick hv n t s j hj S hF hs hP
  obtain ⟨hJ₀, hJ⟩ := hJP hJ
  obtain ⟨Ea, Ha, Ψa, hΨa, hOa⟩ :=
    hExistsHull K P v ι hF.vff hF.thick hv hP S.M (adjoinInitial k t j) S.a (n - j) Ψ₀ S.pow_mem hΨ₀ hJ₀ hC₀
  obtain ⟨Eb, Hb, Ψb, hΨb, hOb⟩ :=
    hExistsHull K P v ι hF.vff hF.thick hv hP ⊤ (adjoinInitial k t j) 0 (n - j) Ψ (fun g => by simp) hΨ hJ hC
  obtain ⟨E₁, fa, fb, hfa, hfb, hfa1, hfb1⟩ := exists_common_isometric_extension hAm hBE Ea Eb
  refine ⟨E₁, fun E e he hec M η g Ψ' hM hg hgη hΨ' => ?_⟩
  rcases hM with rfl | rfl
  · exact exists_hasResiduePolydisc_of_isometric_conj (e.comp fa) (fun x => by rw [AlgHom.comp_apply, he, hfa])
      (fun c => by rw [AlgHom.comp_apply, hfa1, hec]) g hg η hgη hΨ₀ hΨa hOa hΨ'
  · exact exists_hasResiduePolydisc_of_isometric_conj (e.comp fb) (fun x => by rw [AlgHom.comp_apply, he, hfb])
      (fun c => by rw [AlgHom.comp_apply, hfb1, hec]) g hg η hgη hΨ hΨb hOb hΨ'

end Desingularization.SemistableReduction.AffinoidFrames
