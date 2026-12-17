import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NonlinearPartOrder
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.EmbeddingKernel
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ComparisonMap
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstInverse
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem exists_semistableModel {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] (hFV : fiberVolume k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] [PerfectRing P p]
    (η : K →ₐ[k] P) (hBig : LargeAction k P) {n : ℕ} (t : Fin n → K) {j : ℕ} (hj : j + 1 ≤ n)
    (S : ChartPredatum p η t (j + 1)) {T : series (j + 1) P →ₐ[P] MvPowerSeries (Fin (j + 1)) (series (j + 1) P)}
    {N : ℕ} {c : Fin (j + 1) → series (j + 1) P} (hTay : IsBoundedTaylorSeries (AffineSemistableModels.beta S hj) T)
    (hVC : ValuationCoordinates p (AffineSemistableModels.beta S hj) T (Fin.last j) N c)
    (hroot : ∀ (M' : IntermediateField k K), (∀ h ∈ S.M, h ^ p ^ N ∈ M') →
      ∀ Φ0 : M' →ₐ[k] series n P, (∀ h : M', MvPowerSeries.constantCoeff (Φ0 h) = η h) →
        (∀ (h : M') I, ‖coeff I (Φ0 h)‖ ≤ ‖η h‖) →
        ∃ R : S.M →ₐ[k] series n P, IsContraction (⊥ : IntermediateField k S.M) (η.comp S.M.val) R ∧
          ∀ (h : S.M) (h' : M'), (h' : K) = (h : K) →
            R h = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) (Φ0 h'))
    (hsub : ∀ (M' : IntermediateField k K) (a' : ℕ), (∀ g : K, g ^ p ^ a' ∈ M') →
      ∃ (y : Fin n → M') (Φ0 : M' →ₐ[k] series n P), IsValuationCompatible p (η.comp M'.val) Φ0 ∧
        IsRelativelySeparating (⊥ : IntermediateField k M') y ∧ IsFibration ⊥ y (η.comp M'.val) Φ0)
    (hzS : ∃ z : Fin n → S.M, IsFibration ⊥ z (η.comp S.M.val) S.Φ) :
    Nonempty (ChartPredatum p η t j) := by
  classical
  have hq : p ^ N ≠ 0 := pow_ne_zero N hp.out.ne_zero
  have hq0 : 0 < p ^ N := Nat.pos_of_ne_zero hq
  obtain ⟨hcw, hkil, hbase⟩ := hVC
  have hc0 : ∀ m, MvPowerSeries.constantCoeff (c m) = 0 := fun m => (hcw.1 m).2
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
    intro g; rw [pow_add, pow_mul]; exact hqM' _ (S.pow_mem g)
  have hbase' : ∀ m : basisSet n j, t m.1 ∈ M' := fun m => htM' m.1 m.2
  have hΦt : ∀ (m : Fin (j + 1)) (hx : t (Fin.castLE hj m) ∈ S.M),
      S.Φ ⟨t (Fin.castLE hj m), hx⟩ = AffineSemistableModels.chartLift hj (AffineSemistableModels.beta S hj m) := by
    intro m hx
    exact embed_coeffMap_zero hj _ (S.base ⟨Fin.castLE hj m, m.2⟩)
  set CCq := constantCoeff hj c (p ^ N) with hCCq
  have hCw : ComparisonInjective CCq := coeffwiseInjective_constantCoeff hj c (p ^ N) hq0 hcw
  have hconstS : ∀ h : S.M, MvPowerSeries.constantCoeff (S.Φ h) = η h := S.vc.const
  have hcontrS : ∀ (h : S.M) I, ‖coeff I (S.Φ h)‖ ≤ ‖η h‖ := S.vc.contr
  have H : ∀ g : series (j + 1) P, IsBounded g → ∃ g' : series (j + 1) P, IsBounded g' ∧ g ^ p ^ N = subst c g' :=
    fun g hg => (hkil _ (hasBoundedCoeffs_pow hg _)).1 (pow_mem_kernel T (Fin.last j) N g)
  have hlift0 : ∀ x ∈ Sg, lift S.M S.Φ CCq x := by
    rintro x (⟨m, hm, rfl⟩ | ⟨h, hh, rfl⟩)
    · have hm' : (⟨m, by omega⟩ : Fin (j + 1)) ≠ Fin.last j := by
        intro h'; have := congrArg Fin.val h'; simp at this; omega
      obtain ⟨g, hg, -, hgβ⟩ := hbase ⟨m, by omega⟩ hm'
      refine ⟨htS m (by omega), AffineSemistableModels.chartLift hj g, hasBoundedCoeffs_embed hj hg, ?_⟩
      rw [subst_constantCoeff_embed hj c _ hq0 hc0, ← hgβ]
      exact hΦt ⟨m, by omega⟩ (htS m (by omega))
    · refine ⟨pow_mem hh _, ?_⟩
      obtain ⟨G, hG, hGe⟩ := constantCoeff_pow hj c N hcw H (S.Φ ⟨h, hh⟩) ⟨‖η h‖, hcontrS _⟩
      refine ⟨G, hG, ?_⟩
      have : (⟨h ^ p ^ N, pow_mem hh _⟩ : S.M) = ⟨h, hh⟩ ^ p ^ N := rfl
      rw [this, map_pow, hGe]
  have hM'LF : M' ≤ liftField hCw η hconstS hcontrS := by
    rw [hM', IntermediateField.adjoin_le_iff]; exact hlift0
  have hlift : ∀ x : M', lift S.M S.Φ CCq x := fun x => hM'LF x.2
  set Φ' := IsComparisonMap M' hlift hCw with hΦ'
  have hbaseΦ' : ∀ m : basisSet n j, SupportedIn {m' : Fin n | (m' : ℕ) < j} (Φ' ⟨t m.1, hbase' m⟩) := by
    intro m
    have hm' : (⟨m.1, by have := m.2; omega⟩ : Fin (j + 1)) ≠ Fin.last j := by
      intro h'; have := congrArg Fin.val h'; have := m.2; simp at *; omega
    obtain ⟨g, hg, hgO, hgβ⟩ := hbase ⟨m.1, by have := m.2; omega⟩ hm'
    have e : Φ' ⟨t m.1, hbase' m⟩ = AffineSemistableModels.chartLift hj g := by
      refine substMap_unique M' hlift hCw _ (hasBoundedCoeffs_embed hj hg) (htS m.1 (by have := m.2; omega)) ?_
      rw [subst_constantCoeff_embed hj c _ hq0 hc0, ← hgβ]
      exact hΦt ⟨m.1, by have := m.2; omega⟩ _
    rw [e]; exact dependsOnlyOn_embed hj g hgO
  obtain ⟨y', Φ0, hΦ0, hy'rel, hy'fib⟩ := hsub M' (S.a + N) hpow'
  obtain ⟨z, hzfib⟩ := hzS
  obtain ⟨R, hRctr, hRid⟩ := hroot M' hqM' Φ0 hΦ0.const hΦ0.contr
  obtain ⟨τ, hτ, hτR⟩ := hzfib.univ P (AlgHom.id k P) (fun x => rfl) (Fin n) R
    (by rw [AlgHom.id_comp]; exact hRctr)
  have hτR' : ∀ h, R h = subst τ (S.Φ h) := fun h => by rw [hτR h]; congr 1
  have hτ0 : ∀ m, MvPowerSeries.constantCoeff (τ m) = 0 := fun m => (hτ m).2
  have hsτ := hasSubst_of_constantCoeff_zero hτ0
  have hw : ∀ m : Fin n, ∃ ρm : series n P, subst τ (CCq m) = expand (p ^ N) hq ρm := by
    intro m
    by_cases hm : (m : ℕ) < j + 1
    · have e1 : CCq m = AffineSemistableModels.chartLift hj (c ⟨m, hm⟩) := by simp only [CCq, constantCoeff, dif_pos hm]
      rw [e1, subst_embed hj τ hτ0]
      refine exists_eq_expand_of_pderiv_eq_zero hTay (Fin.last j) N (c ⟨m, hm⟩) ?_ (fun l => τ (Fin.castLE hj l))
        (fun l => hτ0 _) ?_
      · exact (hkil _ ⟨1, (hcw.1 _).1⟩).2 ⟨X ⟨m, hm⟩, hasBoundedCoeffs_X _, (subst_X hsc _).symm⟩
      · intro l hl
        have hlj : ((Fin.castLE hj l : Fin n) : ℕ) < j := by
          have h1 : (l : ℕ) ≠ j := fun h => hl (Fin.ext (by simp [h]))
          have := l.2; simp only [Fin.val_castLE]; omega
        refine ⟨Φ0 ⟨t (Fin.castLE hj l), htM' _ hlj⟩, ?_⟩
        rw [← subst_embed hj τ hτ0, ← hΦt l (htS _ (by omega)), ← hτR',
          hRid _ ⟨t (Fin.castLE hj l), htM' _ hlj⟩ rfl]
    · have e1 : CCq m = X m ^ p ^ N := by simp only [CCq, constantCoeff, dif_neg hm]
      refine ⟨map (iterateFrobenius P p N) (τ m), ?_⟩
      rw [e1, subst_pow hsτ, subst_X hsτ, pow_eq_expand (p := p) N]
  choose ρ hρ using hw
  have hρ0 : ∀ m, MvPowerSeries.constantCoeff (ρ m) = 0 := by
    intro m
    have h1 := congrArg MvPowerSeries.constantCoeff (hρ m)
    rw [constantCoeff_expand, constantCoeff_subst_zero hτ0] at h1
    rw [← h1]; exact (hCw.1 m).2
  have hsρ := hasSubst_of_constantCoeff_zero hρ0
  have hρint : ∀ a b, ‖coeff (Finsupp.single b 1) (ρ a)‖ ≤ 1 := by
    intro a b
    rw [← coeff_expand_smul (p ^ N) hq (ρ a), ← hρ a]
    exact hasIntegralCoeffs_subst hτ0 (fun m => (hτ m).1) (hCw.1 a).1 _
  have hfac : ∀ h : M', Φ0 h = subst ρ (Φ' h) := by
    intro h
    apply expand_injective (p ^ N) hq
    rw [← hRid ⟨h, hM'S h.2⟩ h rfl, hτR', substMap_spec M' hlift hCw h (hM'S h.2)]
    rw [subst_comp_subst_apply (hasSubst_of_coeffwiseInjective hCw) hsτ, expand_subst (p ^ N) hq hsρ]
    congr 1; funext m; exact hρ m
  have hlin : ‖linearPart (fun a => Φ0 (y' a))‖ ≤ ‖linearPart (fun a => Φ' (y' a))‖ := by
    have e : (fun a => Φ0 (y' a)) = fun a => subst ρ (Φ' (y' a)) := funext fun a => hfac _
    rw [e, FiberBaseChange.linearPart_subst _ _ (fun i => FiberBaseChange.order_eq_one_iff.2 (hρ0 i)), norm_mul]
    have : ‖linearPart ρ‖ ≤ 1 := norm_det_le_one _ (fun a b => by simpa using hρint a b)
    calc _ ≤ ‖linearPart (fun a => Φ' (y' a))‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := mul_one _
  have hctr' : IsContraction (⊥ : IntermediateField k M') (η.comp M'.val) Φ' := by
    refine ⟨fun h => (constantCoeff_substMap M' hlift hCw η hconstS hcontrS h).1,
      fun h I => (constantCoeff_substMap M' hlift hCw η hconstS hcontrS h).2 I, fun b hb => ?_⟩
    obtain ⟨c0, rfl⟩ := IntermediateField.mem_bot.1 hb
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, AlgHom.commutes]
  have hFV1 := hFV (↥M') P n ⊥ y' (η.comp M'.val) Φ0 hBig hy'rel hy'fib
  have hfib' : IsFibration ⊥ y' (η.comp M'.val) Φ' := (hFV1.2.2.1 Φ' hctr').2 hlin
  have hFV2 := hFV (↥M') P n ⊥ y' (η.comp M'.val) Φ' hBig hy'rel hfib'
  have hvc' : IsValuationCompatible p (η.comp M'.val) Φ' := hFV2.2.2.2 rfl Φ0 hΦ0
  exact ⟨⟨M', S.a + N, hpow', hbase', Φ', hvc', hbaseΦ'⟩⟩
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
