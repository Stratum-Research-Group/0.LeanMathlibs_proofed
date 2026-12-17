import Desingularization.LogResolution.AdditivePolynomials.TaylorExpansionAtBasePoint
open scoped NNReal Cardinal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma charP_subfield {P : Type u} [Field P] (p : ℕ) [CharP P p] (S : Subfield P) : CharP S p :=
  ⟨fun x => by
    have e : ((x : S) : P) = (x : P) := map_natCast S.subtype x
    rw [← CharP.cast_eq_zero_iff P p x, ← e, ZeroMemClass.coe_eq_zero]⟩

lemma norm_eq_of_norm_sub_le_mul {P : Type u} [NormedField P] [IsUltrametricDist P] {x y : P} {ρ : ℝ} (hρ : ρ < 1)
    (h : ‖y - x‖ ≤ ρ * ‖x‖) : ‖y‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp at h; simp [h]
  have hlt : ‖y - x‖ < ‖x‖ := lt_of_le_of_lt h (by
    have := norm_pos_iff.2 hx; nlinarith)
  apply le_antisymm
  · calc ‖y‖ = ‖(y - x) + x‖ := by ring_nf
      _ ≤ max ‖y - x‖ ‖x‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = ‖x‖ := max_eq_right hlt.le
  · by_contra hc; push Not at hc
    have : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
      calc ‖x‖ = ‖(x - y) + y‖ := by ring_nf
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev] at this
    rcases le_max_iff.1 this with h1 | h1 <;> linarith

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

lemma norm_le_displacement_of_isDeckDisplacementValue {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀) {a : Fin j → P} (hval : IsDeckDisplacementValue Y δ₀ a) (m : Fin j) :
    ‖a m‖ ≤ displacement δ₀ := by
  rw [← norm_eq_displacement_of_isDeckDisplacementValue Y hδ hval]; exact norm_le_pi_norm a m

lemma apply_coeffCoords_of_isIsometricExtensionOfDeck {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀) {a : Fin j → P} (hval : IsDeckDisplacementValue Y δ₀ a)
    {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d) (m : Fin j) : (d (Y.uj m) : P) = Y.uj m + a m := by
  have hbδ : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ m) := ⟨1, (hδ.1 m).1⟩
  have h1 := hd.1 (ofBounded Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m))) (ofBounded Y (hasBoundedCoeffs_baseToAll hj hbδ)) (X m) (Y.uj m)
    (baseToAll_X hj m).symm (by simp [ofBounded, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]) (Y.uj_eq m _ rfl)
  rw [h1]
  have e : ofBounded Y (hasBoundedCoeffs_baseToAll hj hbδ) = ofBounded Y (hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism hδ m)) + ofBounded Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (Fin.castLE hj m)) := by
    apply Subtype.ext
    show baseToAll hj (δ₀ m) = baseToAll hj (δ₀ m - X m) + X (Fin.castLE hj m)
    rw [baseToAll_sub, baseToAll_X]; ring
  rw [e, Y.ξ.map_add, ← hval m _ rfl, ← Y.uj_eq m _ rfl, add_comm]

variable [CompleteSpace P] [CharP P p]

theorem evalTaylorAtBasePoint_eq_of_isIsometricExtensionOfDeck (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀) (hdisp : displacement δ₀ < 1)
    {a : Fin j → P} (hval : IsDeckDisplacementValue Y δ₀ a) {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (x : Y.Kj) :
    evalTaylorAtBasePoint Y a ha (Subfield.inclusion Y.Kj_le x) = d x := by
  haveI := charP_subfield p Y.Kj
  set ρ := displacement δ₀
  have hρ0 : 0 ≤ ρ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  let φ : Y.Kj →+* P := Y.Kj.subtype.comp d.toRingHom
  let φ' : Y.Kj →+* P := (evalTaylorAtBasePoint Y a ha).comp (Subfield.inclusion Y.Kj_le)
  have hφle : ∀ x, ‖φ x‖ ≤ ‖x‖ := fun x => (norm_eq_of_norm_sub_le_mul hdisp (hd.2.1 x)).le
  have hclose : ∀ x, ‖φ' x - φ x‖ ≤ ρ * ‖x‖ := fun x => by
    have h1 : ‖φ' x - x‖ ≤ ρ * ‖x‖ := norm_evalTaylorAtBasePoint_sub_le Y ha hρ0 hdisp (norm_le_displacement_of_isDeckDisplacementValue Y hδ hval) _
    have h2 : ‖φ x - x‖ ≤ ρ * ‖x‖ := hd.2.1 x
    calc ‖φ' x - φ x‖ = ‖(φ' x - x) + -(φ x - x)‖ := by ring_nf
      _ ≤ max ‖φ' x - x‖ ‖-(φ x - x)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := by rw [norm_neg]; exact max_le h1 h2
  have hag : ∀ m, φ' (Y.uj m) = φ (Y.uj m) := fun m => by
    show evalTaylorAtBasePoint Y a ha (Subfield.inclusion Y.Kj_le (Y.uj m)) = (d (Y.uj m) : P)
    have e : Subfield.inclusion Y.Kj_le (Y.uj m) = ⟨Y.uj m, Y.Kj_le (Y.uj m).2⟩ := rfl
    rw [e, evalTaylorAtBasePoint_coeffCoords, apply_coeffCoords_of_isIsometricExtensionOfDeck Y hδ hval hd]
  have := (hUU Y.Kj (Fin j) Y.uj Y.opbj P φ hφle).1 φ' ρ hdisp hclose hag
  exact congrArg (fun f : Y.Kj →+* P => f x) this

theorem exists_isometric_algEquiv_eq_evalTaylorAtBasePoint (hUE : FiberSystems.IsometryExtends.{u}) (hT : TaylorExpansionProperties Y) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (haρ : ∀ m, ‖a m‖ ≤ ρ) :
    ∃ g : P ≃ₐ[k] P, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ x : Y.KKj, g x = evalTaylorAtBasePoint Y a ha x := by
  have hbig := Y.T.big
  have hM : FiberSystems.IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  have hiso : ∀ x : Y.KKj, ‖evalTaylorAtBasePoint Y a ha x‖ = ‖(x : P)‖ := fun x =>
    norm_eq_of_norm_sub_le_mul hρ1 (norm_evalTaylorAtBasePoint_sub_le Y ha hρ0 hρ1 haρ x)
  have hsub : (Y.KKj : Set P) ⊆ (Y.T.KK : Set P) := by
    rw [Y.KK_eq]; exact le_sup_left (a := Y.KKj)
  have hsmall : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ #Y.KKj < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    ⟨Y.T.small.2, lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) Y.T.small.1⟩
  obtain ⟨g0, hg0, hg0x⟩ := hUE P hM Y.KKj (evalTaylorAtBasePoint Y a ha) hiso (Or.inl hsmall)
  have hk : ∀ c : k, g0 (algebraMap k P c) = algebraMap k P c := fun c => by
    let h : Y.S.M := algebraMap k Y.S.M c
    have hh : η h = algebraMap k P c := η.commutes c
    have hm := hT.memK h
    have e1 := hg0x ⟨η h, hm⟩
    rw [← hh, e1, evalTaylorAtBasePoint_apply, hT.taylor_eq_seriesMap h _ rfl, AlgHom.commutes, MvPowerSeries.algebraMap_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
    exact hh.symm
  refine ⟨AlgEquiv.ofRingEquiv (f := g0) hk, hg0, fun x => ?_⟩
  exact hg0x x
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
