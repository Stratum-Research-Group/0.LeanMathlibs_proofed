import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
import Desingularization.SemistableReduction.LevelSubgroups.BoundedCoefficientEstimates
import Desingularization.SemistableReduction.LevelSubgroups.RestrictedPowerSeries
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TaylorSubstitutionLift
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames

theorem norm_eq_of_norm_sub_lt {P : Type u} [NormedField P] [IsUltrametricDist P] {a b : P}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (a - b) b
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (b - a) a
  rw [norm_sub_rev] at h2
  apply le_antisymm
  · exact h1.trans (max_le h.le le_rfl)
  · rcases le_max_iff.1 h2 with h3 | h3
    · exact absurd h (not_lt.2 h3)
    · exact h3

theorem norm_sub_le_max {P : Type u} [NormedField P] [IsUltrametricDist P] (a b : P) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

@[reducible] noncomputable def linearOrderSum (n n' : ℕ) : LinearOrder (Fin n ⊕ Fin n') :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P]

noncomputable def evalAtRingHom {L : Type u} [Ring L] (T : L →+* MvPowerSeries σ P) (hT : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T x))
    (a : σ → P) (ha : ∀ m, ‖a m‖ < 1) : L →+* P where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum a (T x)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hT x) (hT y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hT x) (hT y)]

theorem evalAtRingHom_apply {L : Type u} [Ring L] (T : L →+* MvPowerSeries σ P) (hT : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T x))
    (a : σ → P) (ha : ∀ m, ‖a m‖ < 1) (x : L) : evalAtRingHom T hT a ha x = Desingularization.NonarchimedeanAnalysis.evalTsum a (T x) := rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

theorem norm_baseCoords_le_one (T : TangentSetting p η n n' j) (i : Fin j) : ‖(T.u i : P)‖ ≤ 1 :=
  ((T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i)

theorem exists_ringEquiv_near_id_of_isBoundedCloseToInclusion (T : TangentSetting p η n n' j) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hUU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u})
    (AA : Subring P) (hK : ∀ c ∈ T.K', c ∈ AA) (y : AA →+* P) (hy : IsBoundedCloseToInclusion T.K' AA y) :
    ∃ ρ : P ≃+* P, (∀ w, w ≠ 0 → ‖ρ w - w‖ < ‖w‖) ∧
      (∃ c : ℝ, c < 1 ∧ ∀ w ∈ T.KK, ‖ρ w - w‖ ≤ c * ‖w‖) ∧
      ∀ c (hc : c ∈ T.K'), y ⟨c, hK c hc⟩ = ρ c := by
  classical
  have : CompleteSpace P := GaussPointCardinality.completeSpace_of_sphericallyComplete hbig.sph
  let := linearOrderSum n n'
  obtain ⟨hyle, c, hc1, hyc⟩ := hy
  set e : Fin j → P := fun i => y ⟨T.u i, hK _ (T.u i).2⟩ - T.u i with he_def
  have hec : ∀ i, ‖e i‖ ≤ max c 0 := by
    intro i
    have h1 := hyc ⟨T.u i, hK _ (T.u i).2⟩ (T.u i).2
    have h2 := norm_baseCoords_le_one T i
    refine h1.trans ?_
    rcases le_total c 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_right h h2).trans (le_max_left _ _)
  have he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e := fun i => (hec i).trans_lt (max_lt hc1 one_pos)
  let E0 : BigIsometricExtension k P := ⟨P, hbig, AlgHom.id k P, fun _ => rfl⟩
  obtain ⟨a, ha, hae⟩ := T.st_surj E0 e he
  have hmap : ∀ f : MvPowerSeries (Fin n ⊕ Fin n') P,
      map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) f = f := fun f => by ext; simp
  have hae' : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (T.st i) = e i := fun i => by
    have := hae i; rwa [hmap] at this
  have hT : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.taylor x) := fun x => ⟨‖x‖, T.norm_coeff_taylor_le x⟩
  obtain ⟨r, hr0, hr1, hra⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  let σL := evalAtRingHom T.taylor hT a ha
  have hσ : ∀ x : T.KK, ‖σL x - x‖ ≤ r * ‖(x : P)‖ := by
    intro x
    have := norm_evalAt_sub_constantCoeff_le hr0 hr1 hra (norm_nonneg _) (T.norm_coeff_taylor_le x)
    rwa [T.constantCoeff_taylor] at this
  have hσ' : ∀ x : T.KK, x ≠ 0 → ‖σL x - x‖ < ‖(x : P)‖ := by
    intro x hx
    have hx' : 0 < ‖(x : P)‖ := norm_pos_iff.2 (by exact_mod_cast hx)
    exact (hσ x).trans_lt (by nlinarith)
  have := hbig.ac
  obtain ⟨ρ, hρ1, hρ2⟩ := hSmallEmbeddingExtends P hbig.sph T.KK σL hσ'
  refine ⟨ρ, hρ1, ⟨r, hr1, fun w hw => ?_⟩, ?_⟩
  · have := hρ2 ⟨w, hw⟩; simp only at this; rw [this]; exact hσ ⟨w, hw⟩
  let φ : T.K' →+* P := y.comp (T.K'.subtype.codRestrict AA fun x => hK x x.2)
  let φ' : T.K' →+* P := σL.comp (Subfield.inclusion T.le₂)
  have hφle : ∀ x, ‖φ x‖ ≤ ‖x‖ := fun x => hyle _
  have hbd : ∀ x : T.K', ‖φ' x - φ x‖ ≤ max r (max c 0) * ‖x‖ := by
    intro x
    have h1 : ‖φ' x - (x : P)‖ ≤ r * ‖(x : P)‖ := hσ ⟨x, T.le₂ x.2⟩
    have h2 : ‖φ x - (x : P)‖ ≤ c * ‖(x : P)‖ := hyc _ x.2
    have h3 : φ' x - φ x = (φ' x - x) - (φ x - x) := by ring
    rw [h3]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (norm_nonneg _))
  have hagree : ∀ m, φ' (T.u m) = φ (T.u m) := by
    intro m
    have hst := T.st_eq m
    have ht : T.taylor ⟨T.u m, T.le₂ (T.u m).2⟩ = T.st m + C ((T.u m : T.K') : P) := by
      rw [hst]; ring
    change Desingularization.NonarchimedeanAnalysis.evalTsum a (T.taylor ⟨T.u m, T.le₂ (T.u m).2⟩) = y ⟨T.u m, hK _ (T.u m).2⟩
    rw [ht, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha ?_ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), hae', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, he_def]
    · ring
    · rw [hst]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hT _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have huniq := (hUU T.K' (Fin j) T.u T.opb P φ hφle).1 φ' (max r (max c 0))
    (max_lt hr1 (max_lt hc1 one_pos)) hbd hagree
  intro w hw
  have h1 : φ ⟨w, hw⟩ = φ' ⟨w, hw⟩ := by rw [huniq]
  have h2 := hρ2 ⟨w, T.le₂ hw⟩
  exact h1.trans h2.symm

end

end Desingularization.SemistableReduction.AnalyticFrames.TaylorSubstitutionLift
