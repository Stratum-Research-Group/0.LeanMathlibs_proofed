import Desingularization.SemistableReduction.PthRootSeries.JacobianUnderIsometry
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

theorem exists_isConjugatePair_map_baseMap_constantCoeff_eq (hVol : UniversalPolydiscFiberBaseChangeAndVolume k p) (hFH : UniversalPolydiscFiberIsHomogeneous k) (S : AlgClosedValuedFields.PowerSeriesModel p η t j) (hj : j ≤ n)
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M)
    (hR : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k S.M) (modelBasis S y))
    (hF : IsUniversalPolydiscFiber (⊥ : IntermediateField k S.M) (modelBasis S y) (η.comp S.M.val) S.Φ)
    (hCN : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (AffinoidFrames.baseMap S hj)))
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (a : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), (∀ m, constantCoeff (τ m) = a m) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map (i : P →+* Q) (AffinoidFrames.baseMap S hj m))
        (fun m => map (i : P →+* Q) (AffinoidFrames.baseMap S hj m))
        ((fun (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m => map (i : P →+* Q) (δ m)) '' (∅ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) ((fun (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m => map (i : P →+* Q) (δ m)) '' (∅ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) := by
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  obtain ⟨Ψ', hΨ', hF'⟩ := (hVol S.M P n ⊥ (modelBasis S y) _ S.Φ hP hR hF).1 Q i hi
  let a' : Fin n → Q := fun l => if h : (l : ℕ) < j then a ⟨l, h⟩ else 0
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := by
    intro l
    simp only [a']
    split_ifs with h
    · exact ha _
    · simp
  obtain ⟨g, τ, -, hg, -, hτ, hτc, hcmp, -, -⟩ :=
    (hFH S.M Q n ⊥ (modelBasis S y) _ Ψ' hQ hR hF').2 a' ha'
  let τb : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => killCompl (baseEmbedding hj) (τ (baseEmbedding hj m))
  have hτbc : ∀ m, constantCoeff (τb m) = a m := by
    intro m
    simp only [τb]
    rw [constantCoeff_restrictToRange, hτc]
    simp [a']
  have hτbi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τb m) := fun m J => by
    simp only [τb]; rw [coeff_killCompl]; exact (hτ.1 _).1 _
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τb := fun m => ⟨hτbi m, by rw [hτbc]; exact hρ m⟩
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := norm_apply_eq_of_mem_homogeneityGroup hg
  have hβ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τb (map (i : P →+* Q) (AffinoidFrames.baseMap S hj l)) =
      map (g : Q →+* Q) (map (i : P →+* Q) (AffinoidFrames.baseMap S hj l)) := by
    intro l
    have hon := S.base ⟨baseEmbedding hj l, l.2⟩
    have hren : rename (baseEmbedding hj) (AffinoidFrames.baseMap S hj l) = S.Φ (modelBasis S y (baseEmbedding hj l)) := by
      rw [baseMap_eq S y hj, rename_restrictToRange_of_vars_lt hj]
      rw [modelBasis_of_lt S y _ l.2]
      exact hon
    rw [← restrictToRange_comp_rename hj, rename_map, hren, ← hΨ', hcmp, hΨ', killCompl_map,
      killCompl_map, ← baseMap_eq S y hj]
  have hbd : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (i : P →+* Q) (AffinoidFrames.baseMap S hj l)) :=
    fun l => isBounded_map_of_isometry _ hi (isBounded_baseMap S hj l)
  have hchain := jacobian_comp_eq_mul hadm hbd hρ0 hρ1
  rw [show (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τb (map (i : P →+* Q) (AffinoidFrames.baseMap S hj l))) =
      fun l => map (g : Q →+* Q) (map (i : P →+* Q) (AffinoidFrames.baseMap S hj l)) from funext hβ,
    jacobian_map, jacobian_map] at hchain
  have hc := congrArg constantCoeff hchain
  rw [map_mul, constantCoeff_comp_eq_evalAt, constantCoeff_map] at hc
  have hcn := constNorm_map_of_isometry (i : P →+* Q) hi hCN
  have he := norm_evalAt_eq_constantCoeff_of_constNorm hcn (a := fun m => constantCoeff (τb m))
    (fun m => by rw [hτbc]; exact ha m)
  have hn := congrArg norm hc
  have hgiso' : ∀ x, ‖(g : Q →+* Q) x‖ = ‖x‖ := hgiso
  rw [norm_mul, hgiso', he] at hn
  have hpos : 0 < ‖constantCoeff (map (i : P →+* Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (AffinoidFrames.baseMap S hj)))‖ := norm_pos_iff.2 hcn.1
  have hjac1 : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τb)‖ = 1 := by
    have := hn.symm
    rw [mul_eq_left₀ hpos.ne'] at this
    exact this
  refine ⟨g.toRingEquiv, τb, hτbc, hgiso, ⟨fun m => ⟨hτbi m, by rw [hτbc]; exact ha m⟩, hjac1⟩,
    hβ, by simp, by simp⟩

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian
