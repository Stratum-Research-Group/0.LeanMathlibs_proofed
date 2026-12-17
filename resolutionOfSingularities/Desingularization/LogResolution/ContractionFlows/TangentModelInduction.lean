import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
import Desingularization.LogResolution.ContractionFlows.FinitePBasisDimension
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow
import Desingularization.CompleteValuedFields.VanishesBelowDegree
import Desingularization.LogResolution.ContractionFlows.BaseVariableInclusion
import Desingularization.LogResolution.ContractionFlows.DescentAlongSubstitution
import Desingularization.LogResolution.IsometricExtensions.FormalInverseSubst
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

theorem nonempty_tangentModelData_of_succ {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] (hFV : FiberSystemBaseChangeAndVolume k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] [PerfectRing P p]
    (η : K →ₐ[k] P) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) {n : ℕ} (t : Fin n → K) {j : ℕ}
    (hj : j + 1 ≤ n) (S : TangentModelData p η t (j + 1)) {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P →ₐ[P] MvPowerSeries (Fin (j + 1)) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P)}
    {N : ℕ} {c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P} (hTay : IsTaylorExpansionInCoords (DeckTransformations.baseMap S hj) T)
    (hVC : IsKernelCoordinates p (DeckTransformations.baseMap S hj) T (Fin.last j) N c)
    (hroot : ∀ (M' : IntermediateField k K), (∀ h ∈ S.M, h ^ p ^ N ∈ M') →
      ∀ Φ0 : M' →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ h : M', constantCoeff (Φ0 h) = η h) →
        (∀ (h : M') I, ‖coeff I (Φ0 h)‖ ≤ ‖η h‖) →
        ∃ R : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, IsContractingPolydisc (⊥ : IntermediateField k S.M) (η.comp S.M.val) R ∧
          ∀ (h : S.M) (h' : M'), (h' : K) = (h : K) →
            R h = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) (Φ0 h'))
    (hsub : ∀ (M' : IntermediateField k K) (a' : ℕ), (∀ g : K, g ^ p ^ a' ∈ M') →
      ∃ (y : Fin n → M') (Φ0 : M' →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M'.val) Φ0 ∧
        IsRelativePBasis (⊥ : IntermediateField k M') y ∧ IsFiberSystem ⊥ y (η.comp M'.val) Φ0)
    (hzS : ∃ z : Fin n → S.M, IsFiberSystem ⊥ z (η.comp S.M.val) S.Φ) :
    Nonempty (TangentModelData p η t j) := by
  classical
  have hq : p ^ N ≠ 0 := pow_ne_zero N hp.out.ne_zero
  have hq0 : 0 < p ^ N := Nat.pos_of_ne_zero hq
  obtain ⟨hcw, hkil, hbase⟩ := hVC
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hcw.1 m).2
  have hsc := hasSubst_of_constantCoeff_zero hc0
  set Sg : Set K := {x | (∃ m : Fin n, (m : ℕ) < j ∧ x = t m) ∨ ∃ h ∈ S.M, x = h ^ p ^ N} with hSg
  set M' : IntermediateField k K := IntermediateField.adjoin k Sg with hM'
  have hqM' : ∀ h ∈ S.M, h ^ p ^ N ∈ M' := fun h hh =>
    IntermediateField.subset_adjoin k Sg (Or.inr ⟨h, hh, rfl⟩)
  have htM' : ∀ m : Fin n, (m : ℕ) < j → t m ∈ M' := fun m hm =>
    IntermediateField.subset_adjoin k Sg (Or.inl ⟨m, hm, rfl⟩)
  have htS : ∀ m : Fin n, (m : ℕ) < j + 1 → t m ∈ S.M := fun m hm => S.base_mem ⟨m, hm⟩
  have hM'S : M' ≤ S.M := by
    rw [hM', IntermediateField.adjoin_le_iff]
    rintro x (⟨m, hm, rfl⟩ | ⟨h, hh, rfl⟩)
    · exact htS m (by omega)
    · exact pow_mem hh _
  have hpow' : ∀ g : K, g ^ p ^ (S.a + N) ∈ M' := by
    intro g
    rw [pow_add, pow_mul]
    exact hqM' _ (S.pow_mem g)
  have hbase' : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, t m.1 ∈ M' := fun m => htM' m.1 m.2
  have hΦt : ∀ (m : Fin (j + 1)) (hx : t (Fin.castLE hj m) ∈ S.M),
      S.Φ ⟨t (Fin.castLE hj m), hx⟩ = DeckTransformations.baseToAll hj (DeckTransformations.baseMap S hj m) := by
    intro m hx
    exact eq_baseToAll_fiberCoeff_zero hj _ (S.base ⟨Fin.castLE hj m, m.2⟩)
  set CCq := baseFiberPowSubst hj c (p ^ N) with hCCq
  have hCw : IsCoeffwiseInjectiveSubst CCq := isCoeffwiseInjectiveSubst_baseFiberPowSubst hj c (p ^ N) hq0 hcw
  have hconstS : ∀ h : S.M, constantCoeff (S.Φ h) = η h := S.vc.const
  have hcontrS : ∀ (h : S.M) I, ‖coeff I (S.Φ h)‖ ≤ ‖η h‖ := S.vc.contr
  have H : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧ g ^ p ^ N = subst c g' :=
    fun g hg => (hkil _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hg _)).1 (isKilledByHasseDerivatives_pow T (Fin.last j) N g)
  have hlift0 : ∀ x ∈ Sg, LiftsToBddSubst S.M S.Φ CCq x := by
    rintro x (⟨m, hm, rfl⟩ | ⟨h, hh, rfl⟩)
    · have hm' : (⟨m, by omega⟩ : Fin (j + 1)) ≠ Fin.last j := by
        intro h'
        have := congrArg Fin.val h'
        simp at this
        omega
      obtain ⟨g, hg, -, hgβ⟩ := hbase ⟨m, by omega⟩ hm'
      refine ⟨htS m (by omega), DeckTransformations.baseToAll hj g, hasBoundedCoeffs_baseToAll hj hg, ?_⟩
      rw [subst_baseFiberPowSubst_baseToAll hj c _ hq0 hc0, ← hgβ]
      exact hΦt ⟨m, by omega⟩ (htS m (by omega))
    · refine ⟨pow_mem hh _, ?_⟩
      obtain ⟨G, hG, hGe⟩ := exists_pow_eq_subst_baseFiberPowSubst hj c N hcw H (S.Φ ⟨h, hh⟩) ⟨‖η h‖, hcontrS _⟩
      refine ⟨G, hG, ?_⟩
      have : (⟨h ^ p ^ N, pow_mem hh _⟩ : S.M) = ⟨h, hh⟩ ^ p ^ N := rfl
      rw [this, map_pow, hGe]
  have hM'LF : M' ≤ liftingField hCw η hconstS hcontrS := by
    rw [hM', IntermediateField.adjoin_le_iff]
    exact hlift0
  have hlift : ∀ x : M', LiftsToBddSubst S.M S.Φ CCq x := fun x => hM'LF x.2
  set Φ' := descendedAlgHom M' hlift hCw with hΦ'
  have hbaseΦ' : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ' ⟨t m.1, hbase' m⟩) := by
    intro m
    have hm' : (⟨m.1, by have := m.2; omega⟩ : Fin (j + 1)) ≠ Fin.last j := by
      intro h'
      have := congrArg Fin.val h'
      have := m.2
      simp at *
      omega
    obtain ⟨g, hg, hgO, hgβ⟩ := hbase ⟨m.1, by have := m.2; omega⟩ hm'
    have e : Φ' ⟨t m.1, hbase' m⟩ = DeckTransformations.baseToAll hj g := by
      refine descendedAlgHom_eq_of_subst_eq M' hlift hCw _ (hasBoundedCoeffs_baseToAll hj hg) (htS m.1 (by have := m.2; omega)) ?_
      rw [subst_baseFiberPowSubst_baseToAll hj c _ hq0 hc0, ← hgβ]
      exact hΦt ⟨m.1, by have := m.2; omega⟩ _
    rw [e]
    exact varsSubset_baseToAll_of_varsSubset_ne_last hj g hgO
  obtain ⟨y', Φ0, hΦ0, hy'rel, hy'fib⟩ := hsub M' (S.a + N) hpow'
  obtain ⟨z, hzfib⟩ := hzS
  obtain ⟨R, hRctr, hRid⟩ := hroot M' hqM' Φ0 hΦ0.const hΦ0.contr
  obtain ⟨τ, hτ, hτR⟩ := hzfib.univ P (AlgHom.id k P) (fun x => rfl) (Fin n) R
    (by rw [AlgHom.id_comp]; exact hRctr)
  have hτR' : ∀ h, R h = subst τ (S.Φ h) := fun h => by rw [hτR h]; congr 1
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => (hτ m).2
  have hsτ := hasSubst_of_constantCoeff_zero hτ0
  have hw : ∀ m : Fin n, ∃ ρm : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, subst τ (CCq m) = expand (p ^ N) hq ρm := by
    intro m
    by_cases hm : (m : ℕ) < j + 1
    · have e1 : CCq m = DeckTransformations.baseToAll hj (c ⟨m, hm⟩) := by simp only [CCq, baseFiberPowSubst, dif_pos hm]
      rw [e1, subst_baseToAll hj τ hτ0]
      refine exists_subst_eq_expand_of_isKilledByHasseDerivatives hTay (Fin.last j) N (c ⟨m, hm⟩) ?_ (fun l => τ (Fin.castLE hj l))
        (fun l => hτ0 _) ?_
      · exact (hkil _ ⟨1, (hcw.1 _).1⟩).2 ⟨X ⟨m, hm⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _, (subst_X hsc _).symm⟩
      · intro l hl
        have hlj : ((Fin.castLE hj l : Fin n) : ℕ) < j := by
          have h1 : (l : ℕ) ≠ j := fun h => hl (Fin.ext (by simp [h]))
          have := l.2
          simp only [Fin.val_castLE]
          omega
        refine ⟨Φ0 ⟨t (Fin.castLE hj l), htM' _ hlj⟩, ?_⟩
        rw [← subst_baseToAll hj τ hτ0, ← hΦt l (htS _ (by omega)), ← hτR',
          hRid _ ⟨t (Fin.castLE hj l), htM' _ hlj⟩ rfl]
    · have e1 : CCq m = X m ^ p ^ N := by simp only [CCq, baseFiberPowSubst, dif_neg hm]
      refine ⟨map (iterateFrobenius P p N) (τ m), ?_⟩
      rw [e1, subst_pow hsτ, subst_X hsτ, pow_pow_eq_expand_map_iterateFrobenius (p := p) N]
  choose ρ hρ using hw
  have hρ0 : ∀ m, constantCoeff (ρ m) = 0 := by
    intro m
    have h1 := congrArg constantCoeff (hρ m)
    rw [constantCoeff_expand, constantCoeff_subst_of_constantCoeff_eq_zero hτ0] at h1
    rw [← h1]
    exact (hCw.1 m).2
  have hsρ := hasSubst_of_constantCoeff_zero hρ0
  have hρint : ∀ a b, ‖coeff (Finsupp.single b 1) (ρ a)‖ ≤ 1 := by
    intro a b
    rw [← coeff_expand_smul (p ^ N) hq (ρ a), ← hρ a]
    exact coeffNormLeOne_subst hτ0 (fun m => (hτ m).1) (hCw.1 a).1 _
  have hfac : ∀ h : M', Φ0 h = subst ρ (Φ' h) := by
    intro h
    apply expand_injective (p ^ N) hq
    rw [← hRid ⟨h, hM'S h.2⟩ h rfl, hτR', subst_descendedAlgHom M' hlift hCw h (hM'S h.2)]
    rw [subst_comp_subst_apply (hasSubst_of_isCoeffwiseInjectiveSubst hCw) hsτ, expand_subst (p ^ N) hq hsρ]
    congr 1
    funext m
    exact hρ m
  have hlin : ‖jacobianAtOrigin (fun a => Φ0 (y' a))‖ ≤ ‖jacobianAtOrigin (fun a => Φ' (y' a))‖ := by
    have e : (fun a => Φ0 (y' a)) = fun a => subst ρ (Φ' (y' a)) := funext fun a => hfac _
    rw [e, VirtualCoordinateFiberSystem.jacobianAtOrigin_subst _ _ (fun i => VirtualCoordinateFiberSystem.hasOrderAtLeast_one_iff.2 (hρ0 i)), norm_mul]
    have : ‖jacobianAtOrigin ρ‖ ≤ 1 := norm_det_le_one _ (fun a b => by simpa using hρint a b)
    calc _ ≤ ‖jacobianAtOrigin (fun a => Φ' (y' a))‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := mul_one _
  have hctr' : IsContractingPolydisc (⊥ : IntermediateField k M') (η.comp M'.val) Φ' := by
    refine ⟨fun h => (descendedAlgHom_constantCoeff_and_norm_coeff_le M' hlift hCw η hconstS hcontrS h).1,
      fun h I => (descendedAlgHom_constantCoeff_and_norm_coeff_le M' hlift hCw η hconstS hcontrS h).2 I, fun b hb => ?_⟩
    obtain ⟨c0, rfl⟩ := IntermediateField.mem_bot.1 hb
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, AlgHom.commutes]
  have hSm' := FinitePBasisDimension.cardLtResidueField_range_comp η M'.val hSm
  have hFV1 := hFV (↥M') P n ⊥ y' (η.comp M'.val) Φ0 hBig hy'rel hy'fib hSm'
  have hfib' : IsFiberSystem ⊥ y' (η.comp M'.val) Φ' := (hFV1.2.2.1 Φ' hctr').2 hlin
  have hFV2 := hFV (↥M') P n ⊥ y' (η.comp M'.val) Φ' hBig hy'rel hfib' hSm'
  have hvc' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (η.comp M'.val) Φ' := hFV2.2.2.2 rfl Φ0 hΦ0
  exact ⟨⟨M', S.a + N, hpow', hbase', Φ', hvc', hbaseΦ'⟩⟩
end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
