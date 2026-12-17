import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.LiftToDisc
import Desingularization.SemistableReduction.LevelSubgroups.AffinoidCurveData
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.LargeResidueFieldStabilization
import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalFlag
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {p : ℕ}

lemma norm_symm_apply_of_isometric {Q Q' : Type u} [NormedField Q] [NormedField Q'] [Algebra k Q] [Algebra k Q']
    (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (x : Q') : ‖e.symm x‖ = ‖x‖ := by
  have h := he (e.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

lemma isInt_map_and_constantCoeff_eq_zero {Q Q' : Type u} [NormedField Q] [NormedField Q'] {m : ℕ} (f : Q →+* Q')
    (hf : ∀ x, ‖f x‖ = ‖x‖) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ constantCoeff g = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map f g) ∧ constantCoeff (map f g) = 0 :=
  ⟨fun I => by rw [coeff_map, hf]; exact hg.1 I, by simp [hg.2]⟩

theorem exists_polydiscHull_at_flowStart [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p]
    (hStartBC : StartPointBaseChange k p) (hIndepReductions : HasIndependentReductionsOfWound k p) (hCC : ContractionCoeffNormLt k p) (hHull : AffinoidFrames.ExistsHullOver k p)
    (hFV : UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume k p) (hFH : UniversalPolydiscs.UniversalPolydiscFiberIsHomogeneous k)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hη : ∀ g, ‖η g‖ = v g) (hfr : StateFrame k p v t s) (hsj : s ≤ j)
    (Y : LevelData p η t (j + 1) hj .flat) (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F) (hW : Δ.IsWound)
    (W : LineFlow Y) (Z : FlowStartData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (hG : IsFiberSystemWithUnitDisplacement W y Ψ) :
    ∃ (Z' : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q) (e : Z'.E.Q ≃ₐ[k] E'.Q)
      (H : PolydiscHull (E'.i.comp (Z.E.i.comp η)) ⊤ (adjoinInitial k t j) (n - j)) (c d : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z'.E.Q),
      (∀ x, ‖e x‖ = ‖x‖) ∧ (∀ h, e.symm ((E'.i.comp (Z.E.i.comp η)) h) = (Z'.E.i.comp η) h) ∧
      (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c l) ∧ constantCoeff (c l) = 0) ∧ (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (d l) ∧ constantCoeff (d l) = 0) ∧
      (∀ l, subst c (d l) = X l) ∧
      ∀ h : K, subst d (map (Z'.E.i : P →+* Z'.E.Q) (Ψ h)) = map (e.symm : E'.Q →+* Z'.E.Q) (H.ex ⟨h, trivial⟩) := by
  have hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  obtain ⟨hy, hF, hI⟩ := hG
  set η₂ : K →ₐ[k] Z.E.Q := Z.E.i.comp η with hη₂d
  have hη₂ : ∀ g, ‖η₂ g‖ = v g := fun g => by simp [η₂, Z.E.iso, hη]
  obtain ⟨Ψ₂, hΨ₂, hF₂⟩ := (hFV K P (n - j) (adjoinInitial k t j) y η Ψ hbig hy hF).1 Z.E.Q Z.E.i Z.E.iso
  set φ := (IntermediateField.topEquiv (F := k) (E := K)) with hφ
  have hcompη : η₂.comp ((⊤ : IntermediateField k K).val.comp φ.symm.toAlgHom) = η₂ :=
    AlgHom.ext fun h => by simp [φ]
  have hPoly := FiberSystemRenaming.isUniversalPolydisc_comp_of_isFiberSystem hFH η₂ ⊤ (adjoinInitial k t j) φ (adjoinInitial k t j) y Ψ₂ Z.E.big le_top
    (fun h => Iff.rfl) hy (by rw [hcompη]; exact hF₂)
  obtain ⟨z, hz, hzind⟩ := hIndepReductions K P v η n t s j hj hη hfr hsj Y F Δ hW W Z y Ψ ⟨hy, hF, hI⟩
  have hr : Set.range ⇑(Ψ₂.comp φ.toAlgHom) = Set.range fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h) := by
    ext f; constructor
    · rintro ⟨h, rfl⟩; exact ⟨h.1, by simp [hΨ₂, φ]⟩
    · rintro ⟨h, rfl⟩; exact ⟨φ.symm h, by simp [hΨ₂, φ]⟩
  have hJP : HasNormDetectingCoords (Ψ₂.comp φ.toAlgHom) :=
    ⟨z, fun l => ⟨by rw [hr]; exact mem_span_of_mem_span_subfield _ _ (hz l).1, (hz l).2⟩, hzind⟩
  have hts : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, t m.1 ∈ adjoinInitial k t j := fun m =>
    IntermediateField.subset_adjoin k _ ⟨m.1, lt_of_lt_of_le m.2 hsj, rfl⟩
  have hStrictContraction : IsStrictContraction η₂ (Ψ₂.comp φ.toAlgHom) := by
    intro h hh I hI
    exact hCC K Z.E.Q v n s t (adjoinInitial k t j) η₂ (Fin (n - j)) Ψ₂ hfr.gr hη₂ hts hF₂.ctr (h : K)
      (fun e => hh (Subtype.ext e)) I hI
  obtain ⟨E', H, Ψh, hΨh, hOv⟩ := hHull K Z.E.Q v η₂ hfr.vff hfr.thick hη₂ Z.E.big ⊤ (adjoinInitial k t j) 0 (n - j)
    (Ψ₂.comp φ.toAlgHom) (fun g => IntermediateField.mem_top) hPoly hJP hStrictContraction
  obtain ⟨Z', e, he, hei, -⟩ := hStartBC K P v η n t s j hj hη hfr hsj Y W Z E'
  have hes : ∀ x, ‖e.symm x‖ = ‖x‖ := norm_symm_apply_of_isometric e he
  have hei' : ∀ x, e.symm (E'.i (Z.E.i x)) = Z'.E.i x := fun x => by
    rw [← hei, AlgEquiv.symm_apply_apply]
  have hη' : ∀ h, e.symm ((E'.i.comp (Z.E.i.comp η)) h) = (Z'.E.i.comp η) h := fun h => by
    simp only [AlgHom.comp_apply, hei']
  obtain ⟨c, hcA, hc0, hcH⟩ := hOv
  haveI : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨d₀, hd₀, hcd₀, hd₀c⟩ := exists_subst_inverse hcA hc0
  have hHex : ∀ h : K, H.ex ⟨h, trivial⟩ =
      subst d₀ (map (E'.i : Z.E.Q →+* E'.Q) (map (Z.E.i : P →+* Z.E.Q) (Ψ h))) := by
    intro h
    rw [← subst_subst_of_inverse hc0 (fun l => (hd₀ l).2) hd₀c (H.ex ⟨h, trivial⟩), hcH, hΨh]
    simp [hΨ₂, φ]
  refine ⟨Z', E', e, H, fun l => map (e.symm : E'.Q →+* Z'.E.Q) (c l),
    fun l => map (e.symm : E'.Q →+* Z'.E.Q) (d₀ l), he, hη',
    fun l => isInt_map_and_constantCoeff_eq_zero _ hes ⟨(hcA.1 l).1, hc0 l⟩, fun l => isInt_map_and_constantCoeff_eq_zero _ hes (hd₀ l), fun l => ?_, fun h => ?_⟩
  · rw [← map_subst (hasSubst_of_constantCoeff_zero hc0), hcd₀, map_X]
  · rw [hHex, map_subst (hasSubst_of_constantCoeff_zero fun l => (hd₀ l).2)]
    congr 1
    ext I
    simp [coeff_map, hei']

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolydiscHull
