import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TranscendenceBasisTail
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TranscendenceTail

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P}

noncomputable def mkOfReductionSetting (hbig : LargeAction k P) (hp : 0 < p) (L : FieldTower S₀ hj w₀ E) (Y : TowerLayer L)
    (hB : ∀ h ∈ chartBasis k t j, L.η h ∈ L.K') (hs : Y.SurjectiveLayer) (ha : Y.Action) (hg : Y.Graded) :
    ReductionSetting p L.η n 0 j where
  B₀ := chartBasis k t j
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
  taylorExpansion := Y.expansion
  taylorExpansion_coeff := Y.expansion_coeff
  taylorExpansion_error := Y.expansion_sub_lt
  taylorExpansion_le := Y.expansion_le
  Φ := Y.Φ
  vc := Y.vc
  taylorExpansion_length := Y.expansion_mem_field
  st := Y.st'
  st_eq := Y.st_eq
  st_iso := hs.st_iso
  st_surj := hs.st_surj
  act := ha.act
  grB := hg.grB
  prim := hg.prim

noncomputable def mkOfLiftedReductionData (hbig : LargeAction k P) (hp : 0 < p) (hsep : IsSeparatingBasis k t) (L : FieldTower S₀ hj w₀ E)
    (Y : TowerLayer L) (hB : ∀ h ∈ chartBasis k t j, L.η h ∈ L.K') (hs : Y.SurjectiveLayer) (ha : Y.Action) (hg : Y.Graded)
    (Z : Y.BaseHull) (hI : Z.Independent) : LiftedReductionData p L.η n 0 j (n - j) where
  toReductionSetting := mkOfReductionSetting hbig hp L Y hB hs ha hg
  big := E.big
  trd := (trdeg_eq (tail t hj) (algebraicIndependent_tail t hj hsep.1) (isSeparable_tail t hj hsep.2)).le
  nK := (trdeg_eq t hsep.1 hsep.2).symm
  ysep := ⟨tail t hj, algebraicIndependent_tail t hj hsep.1, isSeparable_tail t hj hsep.2⟩
  H := Z.H
  lift := Z.lift
  lift_int := Z.lift_int
  lift_L := Z.lift_L
  lift_st := Z.lift_st
  indep := hI

variable [IsUltrametricDist P]

noncomputable def mkOfChartDatum {κ : ExtensionKind} {β₀ : Fin j → series j P} (hbig : LargeAction k P) (hp : 0 < p)
    (hsep : IsSeparatingBasis k t) (J₀ : S₀.ideal) (st₀ : IsTowerLevel S₀ hj κ w₀ β₀) (L : FieldTower S₀ hj w₀ E)
    (Y : TowerLayer L) (hs : Y.SurjectiveLayer) (ha : Y.Action) (hg : Y.Graded) (Z : Y.BaseHull) (hI : Z.Independent) (hC : Z.content)
    (hJ : Y.S.ideal) (hst : IsTowerLevel Y.S hj κ Y.w Y.β') (W : Y.IdealHull) : ChartDatum p L.η t j hj κ where
  P₀ := P
  instNormedFieldField := inferInstance
  um := inferInstance
  instAlgebraSourceRingTargetRing := inferInstance
  big₀ := hbig
  ι₀ := ι
  iso₀ := fun h => (Y.iso h).symm
  S₀ := S₀
  J₀ := J₀
  w₀ := w₀
  β₀ := β₀
  st₀ := st₀
  i₀ := E.i
  T := mkOfLiftedReductionData hbig hp hsep L Y (card_basis_le L st₀) hs ha hg Z hI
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
  coefficient_taylor := Y.coeff_eq_expansion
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
  divisor_isCartier := W.hull_isCartesian

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TranscendenceTail
