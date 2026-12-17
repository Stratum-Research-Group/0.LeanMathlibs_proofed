import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.JacobianMap
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

theorem hom_of_forall (hVol : fiberVolume k p) (hFH : fiberHom k) (S : AdditiveCurves.ChartPredatum p η t j) (hj : j ≤ n)
    (hP : AdditiveCurves.LargeAction k P) (y : AdditiveCurves.valuationVector n j → S.M)
    (hR : IsRelativelySeparating (⊥ : IntermediateField k S.M) (baseTranslation S y))
    (hF : IsFibration (⊥ : IntermediateField k S.M) (baseTranslation S y) (η.comp S.M.val) S.Φ)
    (hCN : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian (AffineSemistableModels.beta S hj)))
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (hQ : AdditiveCurves.LargeAction k Q) (a : Fin j → Q) (ha : GlobalFrames.IsInDomain a) :
    ∃ (g : Q ≃+* Q) (τ : Fin j → GlobalFrames.series j Q), (∀ m, constantCoeff (τ m) = a m) ∧
      GlobalFrames.IsConjugate g τ (fun m => map (i : P →+* Q) (AffineSemistableModels.beta S hj m))
        (fun m => map (i : P →+* Q) (AffineSemistableModels.beta S hj m))
        ((fun (δ : Fin j → GlobalFrames.series j P) m => map (i : P →+* Q) (δ m)) '' (∅ : Set (Fin j → GlobalFrames.series j P))) ((fun (δ : Fin j → GlobalFrames.series j P) m => map (i : P →+* Q) (δ m)) '' (∅ : Set (Fin j → GlobalFrames.series j P))) := by
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  obtain ⟨Ψ', hΨ', hF'⟩ := (hVol S.M P n ⊥ (baseTranslation S y) _ S.Φ hP hR hF).1 Q i hi
  let a' : Fin n → Q := fun l => if h : (l : ℕ) < j then a ⟨l, h⟩ else 0
  have ha' : GlobalFrames.IsInDomain a' := by
    intro l
    simp only [a']
    split_ifs with h
    · exact ha _
    · simp
  obtain ⟨g, τ, -, hg, -, hτ, hτc, hcmp, -, -⟩ :=
    (hFH S.M Q n ⊥ (baseTranslation S y) _ Ψ' hQ hR hF').2 a' ha'
  let τb : Fin j → GlobalFrames.series j Q := fun m => killCompl (baseEmbedding hj) (τ (baseEmbedding hj m))
  have hτbc : ∀ m, constantCoeff (τb m) = a m := by
    intro m
    simp only [τb]
    rw [constantCoeff_restrictToVars, hτc]
    simp [a']
  have hτbi : ∀ m, GlobalFrames.IsIntegral (τb m) := fun m J => by
    simp only [τb]; rw [coeff_killCompl]; exact (hτ.1 _).1 _
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have hadm : IsAdmissible ρ τb := fun m => ⟨hτbi m, by rw [hτbc]; exact hρ m⟩
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := isIso_of_mem hg
  have hβ : ∀ l, GlobalFrames.comparison τb (map (i : P →+* Q) (AffineSemistableModels.beta S hj l)) =
      map (g : Q →+* Q) (map (i : P →+* Q) (AffineSemistableModels.beta S hj l)) := by
    intro l
    have hon := S.base ⟨baseEmbedding hj l, l.2⟩
    have hren : rename (baseEmbedding hj) (AffineSemistableModels.beta S hj l) = S.Φ (baseTranslation S y (baseEmbedding hj l)) := by
      rw [inverse_eq S y hj, rename_restrictToVars hj]
      rw [translation_base S y _ l.2]
      exact hon
    rw [← restrictToVars_comp_rename hj, rename_map, hren, ← hΨ', hcmp, hΨ', killCompl_map,
      killCompl_map, ← inverse_eq S y hj]
  have hbd : ∀ l, IsBounded (map (i : P →+* Q) (AffineSemistableModels.beta S hj l)) :=
    fun l => hasBoundedCoeffs_map _ hi (hasBoundedCoeffs_inverse S hj l)
  have hchain := hasBoundedCoeffs_jacobian_comp hadm hbd hρ0 hρ1
  rw [show (fun l => GlobalFrames.comparison τb (map (i : P →+* Q) (AffineSemistableModels.beta S hj l))) =
      fun l => map (g : Q →+* Q) (map (i : P →+* Q) (AffineSemistableModels.beta S hj l)) from funext hβ,
    jacobian_map, jacobian_map] at hchain
  have hc := congrArg constantCoeff hchain
  rw [map_mul, constantCoeff_comp, constantCoeff_map] at hc
  have hcn := norm_constantCoeff_map (i : P →+* Q) hi hCN
  have he := norm_evalAt_eq_norm_constantCoeff hcn (a := fun m => constantCoeff (τb m))
    (fun m => by rw [hτbc]; exact ha m)
  have hn := congrArg norm hc
  have hgiso' : ∀ x, ‖(g : Q →+* Q) x‖ = ‖x‖ := hgiso
  rw [norm_mul, hgiso', he] at hn
  have hpos : 0 < ‖constantCoeff (map (i : P →+* Q) (GlobalFrames.jacobian (AffineSemistableModels.beta S hj)))‖ :=
    norm_pos_iff.2 hcn.1
  have hjac1 : ‖constantCoeff (GlobalFrames.jacobian τb)‖ = 1 := by
    have := hn.symm
    rw [mul_eq_left₀ hpos.ne'] at this
    exact this
  refine ⟨g.toRingEquiv, τb, hτbc, hgiso, ⟨fun m => ⟨hτbi m, by rw [hτbc]; exact ha m⟩, hjac1⟩,
    hβ, by simp, by simp⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse
