import Desingularization.LogResolution.OrthonormalFrames.SetYZero
import Desingularization.LogResolution.OrthonormalFrames.LinearRelations
import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
import Desingularization.LogResolution.OrthonormalFrames.BallResidueExpansion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.SeparatingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
namespace ResidueFieldCardinal
open Desingularization.LogResolution.DeckTransformations.BallResidues in
theorem cardLtResidueField_image {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {S : Set P} (hS : Desingularization.LogResolution.DeckTransformations.CardLtResidueField S) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (i '' S) := by
  have hR : Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := by
    let out := Function.surjInv (IsLocalRing.residue_surjective (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))
    let f : Desingularization.NonarchimedeanAnalysis.NormResidueField P → Desingularization.NonarchimedeanAnalysis.NormResidueField Q := fun r => IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)
      ⟨i (out r), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (out r).2)⟩
    refine Cardinal.mk_le_of_injective (f := f) fun r r' hrr => ?_
    have h1 := (ballResidue_eq_iff _ _).1 hrr
    have h1' : ‖((out r : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) - out r'‖ < 1 := by
      have e : i ((out r : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) - i (out r' : P) = i ((out r : P) - out r') :=
        (map_sub _ _ _).symm
      rw [← hi, ← e]; exact h1
    have h2 := (ballResidue_eq_iff (out r) (out r')).2 h1'
    simp only [ballResidue, out, Function.surjInv_eq] at h2
    exact h2
  exact ⟨(Cardinal.mk_image_le).trans_lt (hS.1.trans_le hR), hS.2.trans_le hR⟩
end ResidueFieldCardinal

theorem isSeparatingBasis_of_valuedPBasisFrame {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
    {v : Valuation K ℝ≥0} {G : GroundField p K v} {n : ℕ} {t : Fin n → K} {s e' : ℕ}
    (hF : ValuedPBasisFrame k p v G t s e') : IsSeparatingBasis k t := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hKp : ringExpChar K = p := ringExpChar.eq K p
  show IsPBasis t
  unfold IsPBasis
  rw [hKp]
  exact hF.sep

end Desingularization.LogResolution.DeckTransformations.SeparatingBasis

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.SeparatingRelations Desingularization.LogResolution.DeckTransformations.SeparatingBasis Desingularization.LogResolution.DeckTransformations.SeparatingBasis.ResidueFieldCardinal

set_option maxHeartbeats 3200000 in
theorem taylorPointFixingFrameIsOrigin_of_taylorMapsCompatible {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTaylorMapsCompatible : TaylorMapsCompatible k p .inv) (hBC : BlockNormTranslationInvariant k p) (hHull : BlockNormEqHullNorm k p .inv) (hNu : BlockNormInvariantOfIsometry k p)
    (hPt : BoundedPointIsConjugateHullPoint k p) (hSt : StateBaseChangeExists k p) (hTay : TaylorPointsDetermined k p) : TaylorPointFixingFrameIsOrigin k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y hsF heF hkap F Δ E e φ he hφ hB0 hφa hW
  have hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hsubK : Set.range η ⊆ (Y.T.KK : Set P) := by rintro _ ⟨h, rfl⟩; exact Y.T.L_le h
  have hsmall : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) :=
    ⟨(Cardinal.mk_le_mk_of_subset hsubK).trans_lt Y.T.small.1, Y.T.small.2⟩
  obtain ⟨S', hS', -⟩ := hSt K P v G η hF.vff hF.thick hv hsmall n t j Y.S E hP
  obtain ⟨a, ha, hae⟩ := Y.T.st_surj E e he
  obtain ⟨g, hgG, hg⟩ := (hTay K P η n 0 j Y.T.toUltrametricSetting hP E).1 a ha
  have hgn := norm_apply_of_trivialOnGraded hgG
  have hst0' : ∀ i, constantCoeff (Y.T.st i) = 0 := fun i => by
    rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]
  have hu1 : ∀ i, ‖(Y.T.u i : P)‖ ≤ 1 := fun i =>
    (Y.T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i
  have hst0 : ∀ i, constantCoeff (map (E.i : P →+* E.Q) (Y.T.st i)) = 0 := fun i => by
    rw [constantCoeff_map, hst0' i, map_zero]
  have hst1 : ∀ i, CoeffNormLeOne (map (E.i : P →+* E.Q) (Y.T.st i)) := fun i I => by
    rw [coeff_map]; refine (E.iso _).trans_le ?_
    rw [Y.T.st_eq, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le ((Y.T.norm_coeff_taylor_le _ I).trans (hu1 i)) ?_)
    rw [coeff_C]; split_ifs <;> simp [hu1 i]
  have hgφ : ∀ x : Y.T.K', g (E.i x) = φ x := by
    intro x
    have h1 := hg ⟨x, Y.T.le₂ x.2⟩
    rw [Y.tay'_eq x, map_subst (hasSubst_of_constantCoeff_zero hst0'),
      evalTsum_subst hst0 hst1 ha ⟨‖x‖, fun I => by rw [coeff_map]; exact (E.iso _).trans_le (Y.tay'_le x I)⟩] at h1
    rw [h1, hφ x]
    congr 1; funext i; exact hae i
  let Q' : K →ₐ[k] E.Q := ((g : E.Q ≃ₐ[k] E.Q).toAlgHom.comp E.i).comp η
  have hQ' : ∀ h, Q' h = g (E.i (η h)) := fun h => rfl
  have hB0' : ∀ h ∈ Y.T.B₀, Q' h = E.i (η h) := fun h hh =>
    (hgφ ⟨η h, Y.T.B₀_le h hh⟩).trans (hB0 ⟨η h, Y.T.B₀_le h hh⟩ ⟨h, hh, rfl⟩)
  have htbB : ∀ i, Y.T.tb i ∈ Y.T.B₀ := fun i => by
    rw [Y.T.B0_eq]; exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hQtb : ∀ i, Q' (Y.T.tb i) = E.i (η (Y.T.tb i)) := fun i => hB0' _ (htbB i)
  have hQs0 : ∀ i, Q' (Y.T.an.s0 i) = E.i ((Y.T.an.al (Y.T.an.s0 i) : Y.T.K') : P) := fun i => by
    obtain ⟨i', hi'⟩ := Y.T.s0_mem i
    have e1 : ((Y.T.an.al (Y.T.an.s0 i) : Y.T.K') : P) = η (Y.T.tb i') := by
      rw [Y.T.an.al_s0 i, ← hi']; rfl
    rw [e1, hi']; exact hQtb i'
  obtain ⟨ρe, hρe0, hρe1, hρe⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le he
  have hφclose : ∀ x : Y.T.K', ‖x‖ ≤ 1 → ‖φ x - E.i x‖ ≤ ρe := by
    intro x hx
    rw [hφ x]
    have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (Y.tay' x)) :=
      ⟨‖x‖, fun I => by rw [coeff_map]; exact (E.iso _).trans_le (Y.tay'_le x I)⟩
    have hbC : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (C (E.i x) : MvPowerSeries (Fin j) E.Q) :=
      ⟨‖E.i x‖, fun I => by rw [coeff_C]; split_ifs <;> simp⟩
    have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum e (map (E.i : P →+* E.Q) (Y.tay' x)) - E.i x =
        Desingularization.NonarchimedeanAnalysis.evalTsum e (map (E.i : P →+* E.Q) (Y.tay' x) - C (E.i x)) := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub he hb1 hbC, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
    rw [e1]
    refine Desingularization.LogResolution.DeckTransformations.ShiftedMonomials.norm_evalTsum_le_of_constantCoeff_eq_zero ?_ (fun I => ?_) hρe0 hρe1.le hρe
    · rw [map_sub, constantCoeff_map, Y.tay'_c, constantCoeff_C]; exact sub_self _
    · rw [map_sub, coeff_map]
      refine (norm_sub_le_max _ _).trans (max_le ((E.iso _).trans_le ((Y.tay'_le x I).trans hx)) ?_)
      rw [coeff_C]; split_ifs
      · rw [E.iso]; exact hx
      · simp
  have hQlk : ∃ r : ℝ, r < 1 ∧ ∀ c : Y.T.an.kst, ‖Q' c - E.i ((Y.T.an.al c : Y.T.K') : P)‖ ≤ r := by
    refine ⟨max Y.T.an.ρ0 ρe, max_lt Y.T.an.ρ0_lt hρe1, fun c => ?_⟩
    have e1 : Q' c - E.i ((Y.T.an.al c : Y.T.K') : P) =
        (g (E.i (η c)) - g (E.i ((Y.T.an.al c : Y.T.K') : P))) +
        (φ (Y.T.an.al c) - E.i ((Y.T.an.al c : Y.T.K') : P)) := by
      rw [hQ', hgφ]; ring
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (hφclose _ (Y.T.an.al_le c)))
    rw [← map_sub, hgn, ← map_sub, E.iso]; exact Y.T.an.al_lnk c
  have hQh1 : ∀ r, Q' (F.h1 r) = ∑ l, E.i (F.a r l) * Q' (F.h l) := by
    intro r
    rw [hQ', F.a_eq r, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, hQ']
    congr 1
    rw [show E.i (F.a r l) = E.i ((⟨F.a r l, F.a_mem r l⟩ : Y.T.K') : P) from rfl, hgφ, hφa r l]
  set M2 : Matrix (Fin F.M) (Fin F.M) E.Q := Matrix.of fun a l => φ ⟨F.A a l, F.A_mem a l⟩ with hM2
  have hdet : IsUnit M2.det := by
    refine isUnit_det_of_lowerTriangular M2 (fun a l hal => ?_) (fun a => ?_)
    · have h0 : (⟨F.A a l, F.A_mem a l⟩ : Y.T.K') = 0 := Subtype.ext (F.tri a l hal)
      simp only [hM2, Matrix.of_apply, h0, map_zero]
    · simp only [hM2, Matrix.of_apply]
      exact (map_ne_zero φ).2 fun h0 => (F.diag a).2 (congrArg Subtype.val h0)
  have hnorm : ∀ a, ‖∑ l, E.i (F.A a l) * Q' (F.h l)‖ ≤ 1 := by
    intro a
    refine norm_sum_mul_le_one_of_norm_mul_inv_le_one (F.A.map E.i) M2 (fun a l => (hW a l).1) hdet (fun l => Q' (F.h l)) (fun a => ?_) a
    have : ∑ l, M2 a l * Q' (F.h l) = g (E.i (F.x a)) := by
      rw [F.x_eq a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_mul, hQ']
      simp only [hM2, Matrix.of_apply]
      rw [← hgφ]
    rw [this, hgn, E.iso]; exact F.x_le a
  let A : Subring P := (Subring.closure ((Y.T.K' : Set P) ∪ Set.range η)).topologicalClosure
  have hA : (A : Set P) = Y.T.toUltrametricSetting.adjoinRangeClosure := rfl
  obtain ⟨χ, hχn, hχK, hχη⟩ := extendsToBoundedHom_of_charP (k := k) (p := p) K P η n 0 j (n - j) Y.T F Δ
    A hA E Q' hQtb hQs0 hQlk hQh1 hnorm
  obtain ⟨σ, hσ, z, hz, hres⟩ := hPt K P η n 0 j (n - j) Y.T A hA E χ hχn hχK
  have hQz : ∀ h : K, Q' h = σ (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (Y.T.H.ex ⟨h, trivial⟩))) := by
    intro h
    have memA : η h ∈ A := subset_closure (Subring.subset_closure (Or.inr ⟨h, rfl⟩))
    have := hres ⟨η h, memA⟩ ⟨η h, Y.T.L_le h⟩ rfl
    rw [hχη _ h rfl] at this
    rw [this]
    have hl : Y.T.restrictTaylor ⟨η h, Y.T.L_le h⟩ = Y.T.H.ex ⟨h, trivial⟩ := Y.T.lift_L h
    rw [hl]
  obtain ⟨gz, hgzG, hgz, hgzN⟩ := Y.T.H.trans E z hz
  set γ : E.Q ≃ₐ[k] E.Q := gz.trans σ with hγdef
  have hγ : ∀ h : K, γ (E.i (η h)) = g (E.i (η h)) := by
    intro h
    rw [← hQ', hQz h, hγdef, AlgEquiv.trans_apply]
    congr 1; exact hgz ⟨h, trivial⟩
  have hγiso : ∀ x, ‖γ x‖ = ‖x‖ := fun x => by
    rw [hγdef, AlgEquiv.trans_apply, hσ.1, norm_apply_of_trivialOnGraded hgzG]
  have hc0 : ∀ m, constantCoeff (map (E.i : P →+* E.Q) (Y.c m)) = 0 := fun m => by
    rw [constantCoeff_map, (Y.c_int m).2, map_zero]
  have hc1 : ∀ m, CoeffNormLeOne (map (E.i : P →+* E.Q) (Y.c m)) := fun m I => by
    rw [coeff_map]; exact (E.iso _).trans_le ((Y.c_int m).1 I)
  set ap : Fin n → E.Q := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.c m)) with hap
  have hap1 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc ap := fun m => norm_evalTsum_lt_one (hc0 m) (hc1 m) ha
  have hgΦ : ∀ h : Y.S.M, g (E.i (η h)) = Desingularization.NonarchimedeanAnalysis.evalTsum ap (map (E.i : P →+* E.Q) (Y.S.Φ h)) := by
    intro h
    obtain ⟨hx, htj⟩ := (hTaylorMapsCompatible K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap).2.1 h
    have h1 := hg ⟨η h, Y.T.L_le h⟩
    have h2 := Y.taylor_eq_subst_coordSeries_taylorCompleted ⟨η h, hx⟩ (Y.T.L_le h)
    rw [htj] at h2
    have hcs : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
    rw [h1, h2, map_subst hcs, evalTsum_subst hc0 hc1 ha ⟨‖η h‖, fun I => by
      rw [coeff_map]; exact (E.iso _).trans_le (Y.S.vc.contr h I)⟩]
  have hγΦ : ∀ h : S'.M, γ ((E.i.comp η) h) = Desingularization.NonarchimedeanAnalysis.evalTsum ap (S'.Φ h) := by
    intro h
    have hm : (h : K) ∈ Y.S.M := by rw [← hS'.1]; exact h.2
    rw [hS'.2 ⟨h, hm⟩ h rfl, ← hgΦ ⟨h, hm⟩]
    exact hγ h
  have hsepB : IsSeparatingBasis k t := isSeparatingBasis_of_valuedPBasisFrame hF
  have hsmallE : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (E.i.comp η)) := by
    rw [AlgHom.coe_comp, Set.range_comp]
    exact cardLtResidueField_image (E.i : P →+* E.Q) E.iso hsmall
  have hconj := hBC K E.Q v G (E.i.comp η) hF.vff hF.thick (fun g => by
      rw [AlgHom.comp_apply, E.iso, hv]) hsmallE n t j hj S' E.big hsepB ap γ hap1 hγiso hγΦ
  have hNK := hNu K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap E S' hS' σ hσ
  have hBlockNormEqHull := hHull K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap E S' hS'
  have hN : ∀ (r : ℕ) (c : Fin r → E.Q) (h' : Fin r → S'.M),
      blockNorm S' hj 0 (fun s => γ (c s)) h' = blockNorm S' hj 0 c h' := by
    intro r c h'
    have e1 : (fun s => γ (c s)) = fun s => σ (gz (c s)) := rfl
    rw [e1, hNK r (fun s => gz (c s)) h', hBlockNormEqHull, hBlockNormEqHull]
    exact hgzN r c (fun s => ⟨(h' s).1, trivial⟩)
  set a' : Fin j → E.Q := fun m => ap (Fin.castLE hj m) with ha'def
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := fun m => hap1 _
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → E.Q) := fun m => by simp
  have hbeta : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a' (baseMap S' hj m) = Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap S' hj m) := by
    intro m
    have hb0 := S'.base ⟨Fin.castLE hj m, m.2⟩
    set f := S'.Φ ⟨t (Fin.castLE hj m), S'.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ with hfdef
    have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨_, fun I => S'.vc.contr _ I⟩
    have hvb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberCoeff hj f 0) := Desingularization.LogResolution.DeckTransformations.VerticalExpansion.hasBoundedCoeffs_fiberCoeff hj hfb 0
    have e1 : baseMap S' hj m = fiberCoeff hj f 0 := rfl
    have htB : t (Fin.castLE hj m) ∈ Y.T.B₀ := by
      rw [Y.B₀_eq]; exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩
    rw [e1, Desingularization.LogResolution.DeckTransformations.SeparatingRelations.evalTsum_zero, ← evalTsum_baseToAll hj hap1 hvb, ← eq_baseToAll_of_varsSubset hj hb0, ← hγΦ]
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.LogResolution.DeckTransformations.VerticalExpansion.coeff_fiberCoeff, Desingularization.LogResolution.DeckTransformations.VerticalExpansion.combineExponent_zero,
      coeff_zero_eq_constantCoeff_apply, hfdef, S'.vc.const]
    exact (hγ _).trans (hB0' _ htB)
  have hSame : SameBlock S' hj a' 0 := by
    refine ⟨⟨ha', h0, hbeta⟩, fun r c h' => ?_⟩
    have e1 := hconj r (fun s => γ.symm (c s)) h'
    have e2 := hN r (fun s => γ.symm (c s)) h'
    simp only [AlgEquiv.apply_symm_apply] at e1 e2
    rw [e1, e2]
  have hw := (Y.st.sepE E S' hS' a' 0 ha' h0).2 hSame
  have hwi : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (Y.w m)) := fun m =>
    ⟨1, fun I => by rw [coeff_map]; exact (E.iso _).trans_le ((Y.st.quot.1 m).1 I)⟩
  funext i
  have hcs : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
  rw [Pi.zero_apply, ← hae i, Y.w_eq i, map_subst hcs, map_baseToAll,
    evalTsum_subst hc0 hc1 ha (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasBoundedCoeffs_baseToAll hj (hwi i)), evalTsum_baseToAll hj hap1 (hwi i)]
  change Desingularization.NonarchimedeanAnalysis.evalTsum a' _ = 0
  rw [hw i, Desingularization.LogResolution.DeckTransformations.SeparatingRelations.evalTsum_zero, constantCoeff_map, (Y.st.quot.1 i).2, map_zero]

end Desingularization.LogResolution.DeckTransformations
