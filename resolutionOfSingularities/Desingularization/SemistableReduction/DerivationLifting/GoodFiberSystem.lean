import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.SeparatingBasisOfAdjoinInitial
import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
import Desingularization.SemistableReduction.PthRootSeries.TowerFiniteOrbits
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs.LeafSubstitution

section
variable {k : Type u} [Field k]

lemma coeffsNormLeOne_normalizedDisplacement_of_isContractive {p : ℕ} (hCL : IntegralDisplacementAlongContraction k p) (hBE : ExistsBigExtension k) {K P : Type u} [Field K] [Algebra k K]
    [NormedField P] [IsUltrametricDist P] [Algebra k P] (v : Valuation K NNReal) (η : K →ₐ[k] P) (n : ℕ)
    (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n) (hη : ∀ g, ‖η g‖ = v g) (hfr : StateFrame k p v t s)
    (hsj : s ≤ j) (Y : LevelData p η t (j + 1) hj .flat) (W : LineFlow Y) (sM : Y.S.M) (hsM : (sM : K) = lastInitialCoord t hj)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q) (hi : IsIsometric i)
    (σ' : Type) [Fintype σ'] (Ψ' : Y.S.M →ₐ[k] MvPowerSeries σ' Q)
    (hΨ' : IsContractivePolydiscMap ((adjoinInitial k t j).comap Y.S.M.val) (i.comp (η.comp Y.S.M.val)) Ψ') :
    CoeffsNormLeOne (normalizedDisplacement Ψ' sM (i (W.lam : P))) := by
  have hP := Y.T.big
  obtain ⟨Q2, _, _, _, i2, hbig2, hiso2, -⟩ := hBE Q (fun c hc => by
    rw [← i.commutes, hi]; exact hP.triv c hc) 0
  let E : BigIsometricExtension k P := { Q := Q2, big := hbig2, i := i2.comp i, iso := fun x => by simp [hiso2 _, hi _] }
  let Ψ'' : Y.S.M →ₐ[k] MvPowerSeries σ' Q2 := (MvPowerSeries.mapAlgHom (σ := σ') i2).comp Ψ'
  have hΨ''a : ∀ h, Ψ'' h = map (i2 : Q →+* Q2) (Ψ' h) := fun h => rfl
  have hctr : IsContractivePolydiscMap ((adjoinInitial k t j).comap Y.S.M.val) ((E.i.comp η).comp Y.S.M.val) Ψ'' := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [hΨ''a, constantCoeff_map, hΨ'.const]; rfl
    · rw [hΨ''a, coeff_map]
      show ‖i2 _‖ ≤ ‖i2 (i (η h))‖
      rw [hiso2, hiso2]; exact hΨ'.contr h I
    · rw [hΨ''a, hΨ'.cst b hb, map_C]; rfl
  have := hCL K P v η n t s j hj hη hfr hsj Y W E σ' Ψ'' sM hsM hctr
  have he : normalizedDisplacement Ψ'' sM (E.i (W.lam : P)) = map (i2 : Q →+* Q2) (normalizedDisplacement Ψ' sM (i (W.lam : P))) := by
    simp only [normalizedDisplacement, hΨ''a, smul_eq_C_mul, map_mul, map_sub, map_C, constantCoeff_map, map_inv₀]
    rfl
  rw [he] at this
  exact (coeffsNormLeOne_map_iff _ hiso2).1 this

theorem existsGoodFiberSystem_of_leafDiscExists [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] (hTowerFiniteOrbits : TowerFiniteOrbitsOfPos k p)
    (hLE : LeafDiscExists k p) (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hFI : FlatBaseMapEtaleInjective k p) (hCL : IntegralDisplacementAlongContraction k p) (hFiberSysExtInsep : FiberSystemExtendsAlongPurelyInseparable k p)
    (hSeparatingBasis : ExistsSeparatingBasisOfIntermediate k p) (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) (hBE : ExistsBigExtension k) : ExistsFiberSystemWithUnitDisplacement k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη hfr hsj Y W
  classical
  have hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  set S := Y.S with hS
  set M := S.M with hM
  set Φ := S.Φ with hΦ
  obtain ⟨-, hjacβ, hhom⟩ := hBaseMapHomogeneous K P v η hfr.vff hfr.thick hη n t (j + 1) hj S hP hfr.sep
  obtain ⟨hjacβ', hinjE⟩ := hFI K P v η hfr.vff hfr.thick hη n t (j + 1) hj S Y.w Y.β' hP hjacβ Y.st
  let E0 : BigIsometricExtension k P := { Q := P, big := hP, i := AlgHom.id k P, iso := fun _ => rfl }
  have hmid : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, map (E0.i : P →+* P) f = f := fun f => by ext I; simp [E0]
  have hinj : ∀ a a' : Fin (j + 1) → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (Y.β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (Y.β' m)) → a = a' := by
    intro a a' ha ha' h
    exact hinjE E0 a a' ha ha' (fun m => by rw [hmid]; exact h m)
  obtain ⟨r, htow⟩ := Y.st.tow
  obtain ⟨T, hTW, hFO⟩ := hTowerFiniteOrbits (j + 1) P (baseMap S hj) Y.β' Y.w r (Nat.succ_pos j) hP htow Y.st.fac hhom hinj
  obtain ⟨hUp, hline⟩ := subst_lineThroughOrigin_of_isLineFlow Y.β' (Fin.last j) (W.lam : P) W.φ W.flow
  have hlam : (W.lam : P) ≠ 0 := fun h0 => W.lam_mem.2 (Subtype.ext h0)
  obtain ⟨u, A, hleaf⟩ := hLE (j + 1) P T (baseMap S hj) Y.β' (Fin.last j) (W.lam : P)
    (fun m => (subst lineThroughOrigin (W.φ m) : PowerSeries P)) hP hlam (by rw [hTW]; exact Y.st.fac) hjacβ hFO hinj
    hUp hline
  rw [hTW] at hleaf
  obtain ⟨-, yv, hsep0, -⟩ := hSeparatingBasis K n (j + 1) S.a t M S.base_mem hfr.sep hfr.vff.1 S.pow_mem
  obtain ⟨hvc1, hvc2⟩ := hVC M P n (η.comp M.val) Φ S.vc
  let eqn : Fin n ≃ Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1) ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) :=
    (Equiv.sumCompl (fun m : Fin n => (m : ℕ) < j + 1)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun m => not_lt))
  have hfib0 := hvc1 _ (isSeparatingTranscendenceBasis_of_over_bot (isSeparatingTranscendenceBasisOver_comp_equiv ⊥ eqn hsep0))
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
  set B := (adjoinInitial k t j).comap M.val with hBdef
  have hB : B = IntermediateField.adjoin k (Set.range fun m : Fin j => tb m.castSucc) :=
    comap_adjoinInitial hj t M tb htb
  have hjac : (Matrix.of fun m l => coeff (Finsupp.single l 1) (Y.β' m)).det ≠ 0 := by
    rw [← constantCoeff_jac_eq_det]; exact hjacβ'.1
  obtain ⟨hfibM, hsval⟩ := isFiberSystem_compLeafSubstitution η Φ S.vc hj tb yv B hB Y.w Y.β'
    (fun m => (subst lineThroughOrigin (W.φ m) : PowerSeries P)) u A (W.lam : P) hlam (fun l => (Y.st.quot.1 l).2)
    (fun m => S.base ⟨Fin.castLE hj m, m.2⟩) (fun m => (Y.st.fac m).2) hUp hline hleaf hjac _ hfib0 hdet
    (fun Q _ _ _ i hi σ' _ Ψ' hΨ' => coeffsNormLeOne_normalizedDisplacement_of_isContractive hCL hBE v η n t s j hj hη hfr hsj Y W (tb (Fin.last j))
      rfl Q i hi σ' Ψ' hΨ')
  have hBmap : B.map M.val = adjoinInitial k t j := by rw [hB, map_adjoin_eq_adjoinInitial hj t M tb htb]
  have hrelM : IsSeparatingTranscendenceBasisOver B (separatingBasis hj (tb (Fin.last j)) yv) := by
    rw [hB]; exact isSeparatingTranscendenceBasisOver_separatingBasis hj t M S.base_mem yv tb htb hsep0
  have hrel' : IsSeparatingTranscendenceBasisOver (adjoinInitial k t j) (fun l : Fin (n - j) => t ⟨j + l, by omega⟩) := isSeparatingTranscendenceBasisOver_adjoinInitial hj t hfr.sep
  obtain ⟨Ψ', c, hfib', hrad, hcomp, -⟩ := hFiberSysExtInsep M K P M.val (n - j) S.a B (separatingBasis hj (tb (Fin.last j)) yv)
    (fun l : Fin (n - j) => t ⟨j + l, by omega⟩) η _ hP hfr.vff.1
    (fun g => by rw [IntermediateField.fieldRange_val]; exact S.pow_mem g) hrelM (hBmap ▸ hrel') hfibM
  rw [hBmap] at hfib'
  refine ⟨_, Ψ', hrel', hfib', ?_⟩
  obtain ⟨hcI, hcw⟩ := hrad.1
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hcI m).2
  have hAI : CoeffsNormLeOne A := hleaf.2.1
  have hA0 : PowerSeries.constantCoeff A = 0 := hleaf.2.2.1
  obtain ⟨n0, hn0⟩ := hleaf.2.2.2.1
  set E := powerSeriesInVariable (leafCoordinate hj) A with hE
  have hCoeffsNormLeOneE : CoeffsNormLeOne E := coeffsNormLeOne_subst (fun _ => constantCoeff_X _) (fun _ => coeffsNormLeOne_X _) hAI
  have hE0 : constantCoeff E = 0 := constantCoeff_powerSeriesInVariable _ hA0
  have hs : Ψ' (lastInitialCoord t hj) = C (η (lastInitialCoord t hj)) + C (W.lam : P) * subst c E := by
    rw [show lastInitialCoord t hj = M.val (tb (Fin.last j)) from rfl, hcomp, hsval, subst_add_of_constantCoeff_eq_zero hc0, subst_mul_of_constantCoeff_eq_zero hc0,
      subst_C, subst_C]; rfl
  have hdisp : normalizedDisplacement Ψ' (lastInitialCoord t hj) (W.lam : P) = subst c E := by
    rw [normalizedDisplacement, hfib'.ctr.const, hs, add_sub_cancel_left, smul_eq_C_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hlam, map_one, one_mul]
  rw [hdisp]
  obtain ⟨I', hI'⟩ := hcw E ⟨1, hCoeffsNormLeOneE⟩ (Finsupp.single (leafCoordinate hj) n0)
  have hco : coeff (Finsupp.single (leafCoordinate hj) n0) E = PowerSeries.coeff n0 A := by
    rw [hE, powerSeriesInVariable, ← powerSeries_subst_eq_subst, PowerSeries.coeff_subst_single]; simp
  rw [hco, hn0] at hI'
  exact ⟨I', le_antisymm (coeffsNormLeOne_subst hc0 (fun m => (hcI m).1) hCoeffsNormLeOneE I') hI'⟩

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs
