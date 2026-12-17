import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PolydiscSubstitutions.SeparatingBasis
import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
import Desingularization.LogResolution.ContractionFlows.TowerFiniteOrbits
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom

section
variable {k : Type u} [Field k]

lemma coeffNormLeOne_normalizedDisplacement_slope {p : ℕ} (hCL : ContractionDisplacementIntegral k p) (hBE : ExistsBigIsometricExtension k) {K P : Type u} [Field K] [Algebra k K]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] (v : Valuation K NNReal) (η : K →ₐ[k] P) (n : ℕ)
    (G : GroundField p K v) (t : Fin n → K) (s e' j : ℕ) (hj : j + 1 ≤ n) (hη : ∀ g, ‖η g‖ = v g)
    (hfr : ValuedPBasisFrame k p v G t s e') (hsj : s ≤ j) (Y : DescentLevel p η t (j + 1) hj .flat) (hsF : Y.sF = s) (heF : Y.eF = e')
    (hkap : Y.T.an.kap = G.kap) (W : LineFlow Y) (sM : Y.S.M) (hsM : (sM : K) = lastCoord t hj)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q) (hi : IsIsometric i)
    (σ' : Type) [Fintype σ'] (Ψ' : Y.S.M →ₐ[k] MvPowerSeries σ' Q)
    (hΨ' : IsContractingPolydisc ((baseSubfield k t j).comap Y.S.M.val) (i.comp (η.comp Y.S.M.val)) Ψ') :
    CoeffNormLeOne (normalizedDisplacement Ψ' sM (i (W.lam : P))) := by
  have hP := Y.T.big
  obtain ⟨Q2, _, _, _, i2, hbig2, hiso2, -⟩ := hBE Q (fun c hc => by
    rw [← i.commutes, hi]; exact hP.triv c hc) 0
  let E : BigIsometricExtension k P := { Q := Q2, big := hbig2, i := i2.comp i, iso := fun x => by simp [hiso2 _, hi _] }
  let Ψ'' : Y.S.M →ₐ[k] MvPowerSeries σ' Q2 := (MvPowerSeries.mapAlgHom (σ := σ') i2).comp Ψ'
  have hΨ''a : ∀ h, Ψ'' h = map (i2 : Q →+* Q2) (Ψ' h) := fun h => rfl
  have hctr : IsContractingPolydisc ((baseSubfield k t j).comap Y.S.M.val) ((E.i.comp η).comp Y.S.M.val) Ψ'' := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [hΨ''a, constantCoeff_map, hΨ'.const]; rfl
    · rw [hΨ''a, coeff_map]
      show ‖i2 _‖ ≤ ‖i2 (i (η h))‖
      rw [hiso2, hiso2]; exact hΨ'.contr h I
    · rw [hΨ''a, hΨ'.cst b hb, map_C]; rfl
  have := hCL K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W E σ' Ψ'' sM hsM hctr
  have he : normalizedDisplacement Ψ'' sM (E.i (W.lam : P)) = map (i2 : Q →+* Q2) (normalizedDisplacement Ψ' sM (i (W.lam : P))) := by
    simp only [normalizedDisplacement, hΨ''a, smul_eq_C_mul, map_mul, map_sub, map_C, constantCoeff_map, map_inv₀]
    rfl
  rw [he] at this
  exact (coeffNormLeOne_map_iff _ hiso2).1 this

theorem existsGoodFiberSystem [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] (hTowerFiniteOrbits : ExistsTowerFiniteOrbitsOfPos k p)
    (hLE : ExistsUniversalLeafDisc k p) (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hFI : FlatLevelEtaleInjective k p) (hCL : ContractionDisplacementIntegral k p) (hFiberSysExtInsep : RadicialExtensionFibration k p)
    (hSeparatingBasis : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hBE : ExistsBigIsometricExtension k) : ExistsGoodFiberSystem k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W
  classical
  have hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  have hsepK : IsSeparatingBasis k t := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr
  set S := Y.S with hS
  set M := S.M with hM
  set Φ := S.Φ with hΦ
  obtain ⟨-, hjacβ, hhom⟩ := hBaseMapHomogeneous K P v G η hfr.vff hfr.thick hη hSm n t (j + 1) hj S hP hsepK
  obtain ⟨hjacβ', hinjE⟩ := hFI K P v G η hfr.vff hfr.thick hη hSm n t (j + 1) hj S Y.w Y.β' hP hjacβ Y.st
  let E0 : BigIsometricExtension k P := { Q := P, big := hP, i := AlgHom.id k P, iso := fun _ => rfl }
  have hmid : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, map (E0.i : P →+* P) f = f := fun f => by ext I; simp [E0]
  have hinj : ∀ a a' : Fin (j + 1) → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (Y.β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (Y.β' m)) → a = a' := by
    intro a a' ha ha' h
    exact hinjE E0 a a' ha ha' (fun m => by rw [hmid]; exact h m)
  obtain ⟨r, htow⟩ := Y.st.tow
  obtain ⟨T, hTW, hFO⟩ := hTowerFiniteOrbits (j + 1) P (baseMap S hj) Y.β' Y.w r (Nat.succ_pos j) hP htow Y.st.fac hhom hinj
  obtain ⟨hUp, hline⟩ := subst_lineThroughOrigin_of_isFlow Y.β' (Fin.last j) (W.lam : P) W.φ W.flow
  have hlam : (W.lam : P) ≠ 0 := fun h0 => W.lam_mem.2 (Subtype.ext h0)
  obtain ⟨u, A, hleaf⟩ := hLE (j + 1) P T (baseMap S hj) Y.β' (Fin.last j) (W.lam : P)
    (fun m => (subst lineThroughOrigin (W.φ m) : PowerSeries P)) hP hlam (by rw [hTW]; exact Y.st.fac) hjacβ hFO hinj
    hUp hline
  rw [hTW] at hleaf
  obtain ⟨-, yv, hsep0, -⟩ := hSeparatingBasis K n (j + 1) S.a t M S.base_mem hsepK S.pow_mem
  have hSmM : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp M.val)) :=
    ⟨lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (by rintro _ ⟨x, rfl⟩; exact ⟨(x : K), rfl⟩)) hSm.1, hSm.2⟩
  obtain ⟨hvc1, hvc2⟩ := hVC M P n (η.comp M.val) Φ S.vc hSmM
  let eqn : Fin n ≃ Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1) ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) :=
    (Equiv.sumCompl (fun m : Fin n => (m : ℕ) < j + 1)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun m => not_lt))
  have hfib0 := hvc1 _ (Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv.isPBasis_of_isRelativePBasis_bot (isRelativePBasis_comp_equiv ⊥ eqn hsep0))
  obtain ⟨Ψ1, hΨ1, hfib1⟩ := hvc2 (j + 1) _ yv hsep0 fun m => S.base m
  have hdet : (Matrix.of fun a b : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) => coeff (Finsupp.single b.1 1) (Φ (yv a))).det ≠ 0 := by
    have := hfib1.et
    unfold jacobianAtOrigin at this
    convert this using 2
    ext a b
    show _ = coeff (Finsupp.single b 1) (Ψ1 (yv a))
    rw [hΨ1]
    show _ = coeff (Finsupp.mapDomain Subtype.val (Finsupp.single b 1)) _
    rw [Finsupp.mapDomain_single]; rfl
  let tb : Fin (j + 1) → M := fun m => ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have htb : ∀ m, (tb m : K) = t (Fin.castLE hj m) := fun m => rfl
  set B := (baseSubfield k t j).comap M.val with hBdef
  have hB : B = IntermediateField.adjoin k (Set.range fun m : Fin j => tb m.castSucc) :=
    comap_baseSubfield hj t M tb htb
  have hjac : (Matrix.of fun m l => coeff (Finsupp.single l 1) (Y.β' m)).det ≠ 0 := by
    rw [← constantCoeff_jacobian]; exact hjacβ'.1
  obtain ⟨hfibM, hsval⟩ := isFiberSystem_leafFiberAlgHom η Φ S.vc hj tb yv B hB Y.w Y.β'
    (fun m => (subst lineThroughOrigin (W.φ m) : PowerSeries P)) u A (W.lam : P) hlam (fun l => (Y.st.quot.1 l).2)
    (fun m => S.base ⟨Fin.castLE hj m, m.2⟩) (fun m => (Y.st.fac m).2) hUp hline hleaf hjac _ hfib0 hdet
    (fun Q _ _ _ i hi σ' _ Ψ' hΨ' => coeffNormLeOne_normalizedDisplacement_slope hCL hBE v η n G t s e' j hj hη hfr hsj Y hsF heF hkap W (tb (Fin.last j))
      rfl Q i hi σ' Ψ' hΨ')
  have hBmap : B.map M.val = baseSubfield k t j := by rw [hB, map_adjoin_eq_baseSubfield hj t M tb htb]
  have hrelM : IsRelativePBasis B (separatingBasis hj (tb (Fin.last j)) yv) := by
    rw [hB]; exact isRelativePBasis_separatingBasis hj t M S.base_mem yv tb htb hsep0
  have hrel' : IsRelativePBasis (baseSubfield k t j) (fun l : Fin (n - j) => t ⟨j + l, by omega⟩) := isRelativePBasis_baseSubfield hj t hsepK
  obtain ⟨Ψ', c, hfib', hrad, hcomp, -⟩ := hFiberSysExtInsep M K P M.val (n - j) S.a B (separatingBasis hj (tb (Fin.last j)) yv)
    (fun l : Fin (n - j) => t ⟨j + l, by omega⟩) η _ hP (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hfr)
    (fun g => by rw [IntermediateField.fieldRange_val]; exact S.pow_mem g) hrelM (hBmap ▸ hrel') hfibM hSm
  rw [hBmap] at hfib'
  refine ⟨_, Ψ', hrel', hfib', ?_⟩
  obtain ⟨hcI, hcw⟩ := hrad.1
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hcI m).2
  have hAI : CoeffNormLeOne A := hleaf.2.1
  have hA0 : PowerSeries.constantCoeff A = 0 := hleaf.2.2.1
  obtain ⟨n0, hn0⟩ := hleaf.2.2.2.1
  set E := toMvPowerSeriesAt (leafCoord hj) A with hE
  have hCoeffsNormLeOneE : CoeffNormLeOne E := coeffNormLeOne_subst (fun _ => constantCoeff_X _) (fun _ => coeffNormLeOne_X _) hAI
  have hE0 : constantCoeff E = 0 := constantCoeff_toMvPowerSeriesAt_eq_zero _ hA0
  have hs : Ψ' (lastCoord t hj) = C (η (lastCoord t hj)) + C (W.lam : P) * subst c E := by
    rw [show lastCoord t hj = M.val (tb (Fin.last j)) from rfl, hcomp, hsval, subst_add_of_constantCoeff_eq_zero hc0, subst_mul_of_constantCoeff_eq_zero hc0,
      subst_C, subst_C]; rfl
  have hdisp : normalizedDisplacement Ψ' (lastCoord t hj) (W.lam : P) = subst c E := by
    rw [normalizedDisplacement, hfib'.ctr.const, hs, add_sub_cancel_left, smul_eq_C_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hlam, map_one, one_mul]
  rw [hdisp]
  obtain ⟨I', hI'⟩ := hcw E ⟨1, hCoeffsNormLeOneE⟩ (Finsupp.single (leafCoord hj) n0)
  have hco : coeff (Finsupp.single (leafCoord hj) n0) E = PowerSeries.coeff n0 A := by
    rw [hE, toMvPowerSeriesAt, ← powerSeries_subst_eq_subst, PowerSeries.coeff_subst_single]; simp
  rw [hco, hn0] at hI'
  exact ⟨I', le_antisymm (coeffNormLeOne_subst hc0 (fun m => (hcI m).1) hCoeffsNormLeOneE I') hI'⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows
