import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormUnderOpenMoves
open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace StableNormLeAlongMove

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem bddAbove_toFun_mem_idealSheaf (X : BirationalSpace k K) (J : IdealSheaf k K) (hJX : ∀ R ∈ X, J R ⊆ R) (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) :
    BddAbove {t | ∃ R ∈ X, w.HasCenterOn R ∧ ∃ f ∈ J R, t = w.v f} :=
  ⟨1, by rintro t ⟨R, hR, hc, f, hf, rfl⟩; exact (hc.2 f (hJX R hR hf)).1⟩

theorem toFun_le_idealNorm (X : BirationalSpace k K) (J : IdealSheaf k K) (hJX : ∀ R ∈ X, J R ⊆ R) {w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K}
    {R : Subalgebra k K} (hR : R ∈ X) (hc : w.HasCenterOn R) {f : K} (hf : f ∈ J R) : w.v f ≤ idealNorm X J w :=
  le_csSup (bddAbove_toFun_mem_idealSheaf X J hJX w) ⟨R, hR, hc, f, hf, rfl⟩

theorem idealNorm_nonneg (X : BirationalSpace k K) (J : IdealSheaf k K) (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) : 0 ≤ idealNorm X J w :=
  Real.sSup_nonneg fun _ ⟨_, _, _, f, _, h⟩ => h ▸ w.nonneg f

theorem hasCenter_of_dominates {w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K} {R R₀ : Subalgebra k K} (hc : w.HasCenterOn R) (hd : Dominates R R₀) :
    w.HasCenterOn R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ⟨fun hlt hu => ?_, fun hn => ?_⟩⟩⟩
  · exact ((hc.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · exact (hc.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hn⟩).2

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem exists_hasCenter_of_isOpenMove {A : Subalgebra kb K} {q : LocalPresentation kb K} {ζ ζ' : TiltPoint V kb K} (hm : IsOpenMove V A q ζ ζ')
    {w w' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hw : LiesOverSeminormPoint ζ w) (hw' : LiesOverSeminormPoint ζ' w') :
    (∃ R ∈ spec A, w.HasCenterOn R) ∧ ∃ R ∈ spec A, w'.HasCenterOn R := by
  have hAw : A ≤ w.R := by rw [hw.1]; exact hm.1
  have hAw' : A ≤ w'.R := by rw [hw'.1]; exact hm.2.1
  exact ⟨Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.exists_mem_spec_hasCenter hAw fun f hf => by rw [hw.2]; exact (seminorm_le_one_of_isOpenMove hm hf).1,
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.exists_mem_spec_hasCenter hAw' fun f hf => by rw [hw'.2]; exact (seminorm_le_one_of_isOpenMove hm hf).2⟩

theorem idealNorm_le_of_isOpenMove (X : BirationalSpace kb K) (hX : IsNormalSeparatedVariety X) (J : IdealSheaf kb K) {A : Subalgebra kb K} (hAX : spec A ⊆ X)
    (S : Set K) (hSA : S ⊆ A) (hS : ∀ R ∈ spec A, J R = spanIn R S) {q : LocalPresentation kb K} {ζ ζ' : TiltPoint V kb K}
    (hm : IsOpenMove V A q ζ ζ') {w w' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hw : LiesOverSeminormPoint ζ w) (hw' : LiesOverSeminormPoint ζ' w')
    (hB : ∀ R ∈ spec A, w.HasCenterOn R → ∀ g ∈ S, ∀ d, w.v (coeff d (q.τ g)) ≤ idealNorm X J w) :
    idealNorm X J w' ≤ idealNorm X J w := by
  have hB0 := idealNorm_nonneg X J w
  obtain ⟨⟨Rw, hRw, hcw⟩, ⟨R'', hR'', hc''⟩⟩ := exists_hasCenter_of_isOpenMove hm hw hw'
  apply Real.sSup_le _ hB0
  rintro t ⟨R', hR', hc', f, hf, rfl⟩
  have e := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.eq_of_hasCenter_of_mem hX hR' (hAX hR'') hc' hc''
  rw [e, hS R'' hR''] at hf
  have hSR : S ⊆ R'' := by
    obtain ⟨P, -, rfl⟩ := hR''
    exact fun x hx => Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.le_localizationAt A P (hSA hx)
  exact (mem_support_and_toFun_le_of_mem_span hc'' hSR hB0 (fun g hg => by
    rw [hw'.2]; exact seminorm_le_of_isOpenMove_of_coeff_le hm hw (hSA hg) (hB Rw hRw hcw g hg)) hf).2

end

end StableNormLeAlongMove

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
