import Desingularization.LogResolution.ContractionFlows.JacobianChainRule
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

theorem exists_isConjugatePair_baseMap (hVol : FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystemHomogeneous k) (S : AlgClosedValuedFields.TangentModelData p η t j) (hj : j ≤ n)
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hSm : DeckTransformations.CardLtResidueField (Set.range η)) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M)
    (hR : IsRelativePBasis (⊥ : IntermediateField k S.M) (modelBasis S y))
    (hF : IsFiberSystem (⊥ : IntermediateField k S.M) (modelBasis S y) (η.comp S.M.val) S.Φ)
    (hCN : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (DeckTransformations.baseMap S hj)))
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (a : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), (∀ m, constantCoeff (τ m) = a m) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map (i : P →+* Q) (DeckTransformations.baseMap S hj m))
        (fun m => map (i : P →+* Q) (DeckTransformations.baseMap S hj m))
        ((fun (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m => map (i : P →+* Q) (δ m)) '' (∅ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) ((fun (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m => map (i : P →+* Q) (δ m)) '' (∅ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) := by
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  have hSm' := Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange.cardLtResidueField_range_comp η S.M.val hSm
  obtain ⟨Ψ', hΨ', hF'⟩ := (hVol S.M P n ⊥ (modelBasis S y) _ S.Φ hP hR hF hSm').1 Q i hi
  let a' : Fin n → Q := fun l => if h : (l : ℕ) < j then a ⟨l, h⟩ else 0
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := by
    intro l
    simp only [a']
    split_ifs with h
    · exact ha _
    · simp
  obtain ⟨g, τ, -, hg, -, hτ, hτc, hcmp, -, -⟩ :=
    (hFH S.M Q n ⊥ (modelBasis S y) _ Ψ' hQ hR hF'
      (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry _ i hi hSm')).2 a' ha'
  let τb : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => killCompl (baseEmbedding hj) (τ (baseEmbedding hj m))
  have hτbc : ∀ m, constantCoeff (τb m) = a m := by
    intro m
    simp only [τb]
    rw [constantCoeff_killCompl, hτc]
    simp [a']
  have hτbi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τb m) := fun m J => by
    simp only [τb]; rw [coeff_killCompl]; exact (hτ.1 _).1 _
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τb := fun m => ⟨hτbi m, by rw [hτbc]; exact hρ m⟩
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := norm_apply_of_trivialOnGraded hg
  have hβ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τb (map (i : P →+* Q) (DeckTransformations.baseMap S hj l)) =
      map (g : Q →+* Q) (map (i : P →+* Q) (DeckTransformations.baseMap S hj l)) := by
    intro l
    have hon := S.base ⟨baseEmbedding hj l, l.2⟩
    have hren : rename (baseEmbedding hj) (DeckTransformations.baseMap S hj l) = S.Φ (modelBasis S y (baseEmbedding hj l)) := by
      rw [baseMap_eq S y hj, rename_killCompl_of_varsSubset hj]
      rw [modelBasis_of_lt S y _ l.2]
      exact hon
    rw [← killCompl_comp_rename hj, rename_map, hren, ← hΨ', hcmp, hΨ', killCompl_map,
      killCompl_map, ← baseMap_eq S y hj]
  have hbd : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (i : P →+* Q) (DeckTransformations.baseMap S hj l)) :=
    fun l => hasBoundedCoeffs_map _ hi (hasBoundedCoeffs_baseMap S hj l)
  have hchain := jacobian_comp_eq_mul hadm hbd hρ0 hρ1
  rw [show (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τb (map (i : P →+* Q) (DeckTransformations.baseMap S hj l))) =
      fun l => map (g : Q →+* Q) (map (i : P →+* Q) (DeckTransformations.baseMap S hj l)) from funext hβ,
    jacobian_map, jacobian_map] at hchain
  have hc := congrArg constantCoeff hchain
  rw [map_mul, constantCoeff_comp, constantCoeff_map] at hc
  have hcn := hasConstantNorm_map (i : P →+* Q) hi hCN
  have he := norm_evalTsum_of_hasConstantNorm hcn (a := fun m => constantCoeff (τb m))
    (fun m => by rw [hτbc]; exact ha m)
  have hn := congrArg norm hc
  have hgiso' : ∀ x, ‖(g : Q →+* Q) x‖ = ‖x‖ := hgiso
  rw [norm_mul, hgiso', he] at hn
  have hpos : 0 < ‖constantCoeff (map (i : P →+* Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (DeckTransformations.baseMap S hj)))‖ :=
    norm_pos_iff.2 hcn.1
  have hjac1 : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τb)‖ = 1 := by
    have h2 := hn.symm
    rw [mul_eq_left₀ hpos.ne'] at h2
    exact h2
  refine ⟨g.toRingEquiv, τb, hτbc, hgiso, ⟨fun m => ⟨hτbi m, by rw [hτbc]; exact ha m⟩, hjac1⟩,
    hβ, by simp, by simp⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation
