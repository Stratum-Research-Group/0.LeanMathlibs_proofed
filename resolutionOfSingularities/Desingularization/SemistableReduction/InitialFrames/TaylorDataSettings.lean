import Desingularization.SemistableReduction.InitialFrames.SeparatingTail
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TaylorDataSettings

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P}

noncomputable def tangentSettingOfTaylorData (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hp : 0 < p) (L : FieldTower S₀ hj w₀ E) (Y : TaylorData L)
    (hB : ∀ h ∈ adjoinInitial k t j, L.η h ∈ L.K') (hs : Y.ProjectionSurjective) (ha : Y.AutomorphismLift) (hg : Y.HenselApproximation) :
    TangentSetting p L.η n 0 j where
  B₀ := adjoinInitial k t j
  P₀ := (E.i : P →+* E.Q).fieldRange
  K' := L.K'
  KK := L.KK
  P₀_k c := ⟨algebraMap k P c, by simp⟩
  P₀_perf := by
    rintro _ ⟨a, rfl⟩
    haveI := hbig.ac
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a hp
    exact ⟨(E.i : P →+* E.Q) z, ⟨z, rfl⟩, by rw [← map_pow, hz]⟩
  P₀_onto r hr := by
    obtain ⟨a, ha⟩ := hbig.onto r hr
    exact ⟨(E.i : P →+* E.Q) a, ⟨a, rfl⟩, by simpa [E.iso] using ha⟩
  le₁ := by
    rintro _ ⟨a, rfl⟩
    exact L.le₁ a
  le₂ := L.le₂
  B₀_le := hB
  L_le := Y.L_le
  sph := L.sph
  closed := Y.closed
  small := L.small
  u := L.u
  opb := L.opb
  ε := Y.ε
  opbK := Y.opbK
  taylor := Y.taylor
  constantCoeff_taylor := Y.constantCoeff_taylor
  taylor_ambientCoords := Y.taylor_coord
  norm_coeff_taylor_le := Y.norm_coeff_taylor_le
  Φ := Y.Φ
  vc := Y.vc
  taylor_map_eq_subst := Y.taylor_point
  st := Y.st'
  st_eq := Y.st_eq
  st_iso := hs.st_iso
  st_surj := hs.st_surj
  act := ha.act
  grB := hg.grB
  prim := hg.prim

noncomputable def hullSettingOfTaylorData (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hp : 0 < p) (hsep : IsSeparatingTranscendenceBasis k t) (L : FieldTower S₀ hj w₀ E)
    (Y : TaylorData L) (hB : ∀ h ∈ adjoinInitial k t j, L.η h ∈ L.K') (hs : Y.ProjectionSurjective) (ha : Y.AutomorphismLift) (hg : Y.HenselApproximation)
    (Z : Y.FullHull) (hI : Z.HasIndependentCoordinates) : HullSetting p L.η n 0 j (n - j) where
  toTangentSetting := tangentSettingOfTaylorData hbig hp L Y hB hs ha hg
  big := E.big
  trd := (trdeg_eq_card_of_separating (tail t hj) (algebraicIndependent_tail t hj hsep.1) (isSeparable_adjoin_tail t hj hsep.2)).le
  nK := (trdeg_eq_card_of_separating t hsep.1 hsep.2).symm
  ysep := ⟨tail t hj, algebraicIndependent_tail t hj hsep.1, isSeparable_adjoin_tail t hj hsep.2⟩
  H := Z.H
  lift := Z.lift
  lift_int := Z.lift_int
  lift_L := Z.lift_L
  lift_st := Z.lift_st
  indep := hI

variable [IsUltrametricDist P]

noncomputable def levelDataOfTaylorData {κ : DiscQuotientKind} {β₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hp : 0 < p)
    (hsep : IsSeparatingTranscendenceBasis k t) (J₀ : S₀.HasFiberRestrictionCoordsBoundingCoeffs) (st₀ : IsQuotientCoordinates S₀ hj κ w₀ β₀) (L : FieldTower S₀ hj w₀ E)
    (Y : TaylorData L) (hs : Y.ProjectionSurjective) (ha : Y.AutomorphismLift) (hg : Y.HenselApproximation) (Z : Y.FullHull) (hI : Z.HasIndependentCoordinates) (hC : Z.IsCountablyCovering)
    (hJ : Y.S.HasFiberRestrictionCoordsBoundingCoeffs) (hst : IsQuotientCoordinates Y.S hj κ Y.w Y.β') (W : Y.SmoothModelHull) : LevelData p L.η t j hj κ where
  P₀ := P
  instNormedFieldInitialField := inferInstance
  um := inferInstance
  instAlgebraInitialField := inferInstance
  big₀ := hbig
  ι₀ := ι
  iso₀ := fun h => (Y.iso h).symm
  S₀ := S₀
  J₀ := J₀
  w₀ := w₀
  β₀ := β₀
  st₀ := st₀
  i₀ := E.i
  T := hullSettingOfTaylorData hbig hp hsep L Y (point_mem_baseField_of_mem_adjoinInitial L st₀) hs ha hg Z hI
  cnt := hC
  P₀_eq := fun _ => Iff.rfl
  B₀_eq := rfl
  O := L.O
  O_eq := L.O_eq
  ξ := L.ξ
  ξ_iso := L.ξ_iso
  ξ_C := L.ξ_C
  ξ_L := L.ξ_L
  K'_O := L.K'_O
  K'_imm := L.K'_imm
  u_eq := L.u_eq
  Kj := L.Kj
  KKj := L.KKj
  Kj_eq := L.Kj_eq
  Kj_sph := L.Kj_sph
  uj := L.uj
  uj_eq := L.uj_eq
  opbj := L.opbj
  KKj_closed := L.KKj_closed
  Kj_le := L.Kj_le
  O_le := L.O_le
  KK_eq := L.KK_eq
  εj := L.εj
  εj_eq := L.εj_eq
  opbKj := L.opbKj
  ζ := L.ζ
  ζ_add := L.ζ_add
  ζ_mul := L.ζ_mul
  ζ_iso := L.ζ_iso
  ζ_C := L.ζ_C
  ζ_O := L.ζ_O
  ζ_dense := L.ζ_dense
  S := Y.S
  M_eq := Y.M_eq
  Φ_eq := Y.Φ_eq
  J := hJ
  tayj := Y.tayj
  tayj_c := Y.tayj_c
  tayj_ε := Y.tayj_ε
  tayj_le := Y.tayj_le
  c := Y.c
  c_int := Y.c_int
  taylor_eq_subst_coordSeries := Y.taylor_eq_subst_coordSeries
  w := Y.w
  β' := Y.β'
  st := hst
  w_eq := Y.w_eq
  tay' := Y.tay'
  tay'_c := Y.tay'_c
  tay'_u := Y.tay'_u
  tay'_le := Y.tay'_le
  tay'_eq := Y.tay'_eq
  Hj := W.Hj
  Hj_over := W.Hj_over
  hull_cartesian := W.hull_norm_le_supN

end Desingularization.SemistableReduction.AffinoidFrames.TaylorDataSettings
