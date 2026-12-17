import Desingularization.SemistableReduction.PthRootSeries.SumArc
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.NilpotentDerivations Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsTangentSettingAt T)
  {ψ : closureSubring T →+* PowerSeries Z.E.Q} {τ : Fin n → PowerSeries Z.E.Q}
  (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)

def coeffFieldToClosure : Y.T.K' →+* closureSubring T := Z.κ.codRestrict (closureSubring T) (coeffEmbedding_mem_closureSubring hT)

def coeffFieldToSubring : Y.T.K' →+* Z.N :=
  Z.κ.codRestrict Z.N.toSubring (fun x => mem_seriesField_of_mem_closureSubring hT (coeffEmbedding_mem_closureSubring hT x))

include hψ0 hτ

theorem apply_coeffFieldToClosure_eq_taylorSubstHom [Fact p.Prime] [CharP Z.E.Q p] (hrep : ∀ h, ψ (embeddingToClosure T h) = subst τ (T.Φ h))
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, basisMonomial tt I * c I ^ p) :
    ∀ x, ψ (coeffFieldToClosure hT x) = taylorSubstHom hT hψ0 hτ (coeffFieldToSubring hT x) := by
  have hdec' : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K',
      x = ∑ I, (∏ m, tt m ^ (I m : ℕ)) * c I ^ p := fun x => by simpa [basisMonomial] using hdec x
  have hu : ∀ m, (ψ.comp (coeffFieldToClosure hT)) (tt m) = ((taylorSubstHom hT hψ0 hτ).comp (coeffFieldToSubring hT)) (tt m) := by
    intro m
    by_cases hm : m = Fin.last j
    · subst hm
      have htl : tt (Fin.last j) = ⟨η (lastInitialCoord t hj), eta_lastInitialCoord_mem_coeffField (Y := Y)⟩ := Subtype.ext (htt _)
      have hA : coeffFieldToClosure hT (tt (Fin.last j)) =
          embeddingToClosure T (lastInitialCoord t hj) - ⟨_, embedding_slope_mem_closureSubring hT⟩ * baseElemClosure hT := by
        apply Subtype.ext
        simp only [coeffFieldToClosure, RingHom.codRestrict_apply, htl, coeffEmbedding_lastInitialCoord]
        simp [baseElemClosure]
      have hN : coeffFieldToSubring hT (tt (Fin.last j)) =
          ⟨_, mem_seriesField_of_mem_closureSubring hT (eta_mem_closureSubring T (lastInitialCoord t hj))⟩ -
            ⟨_, mem_seriesField_of_mem_closureSubring hT (embedding_slope_mem_closureSubring hT)⟩ * Z.b₀ := by
        apply Subtype.ext
        simp only [coeffFieldToSubring, RingHom.codRestrict_apply, htl, coeffEmbedding_lastInitialCoord]
        simp
      simp only [RingHom.comp_apply]
      rw [hA, hN, map_sub, map_mul, map_sub, map_mul, apply_slope_eq_C hT hψ0 hτ, taylorSubstHom_slope hT hψ0 hτ, hrep,
        taylorSubstHom_apply, subst_sumArc_taylor_eta hT hψ0 hτ, taylorSubstHom_apply, subst_sumArc_taylor_variableValue hT hψ0 hτ]
    · have hmj : (m : ℕ) < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 m.2) (fun h => hm (Fin.ext h))
      have hmem : t (Fin.castLE hj m) ∈ adjoinInitial k t j :=
        IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, by simpa using hmj, rfl⟩
      have hk := coeffEmbedding_eq_of_mem_adjoinInitial Z (tt m) _ hmem (htt m)
      have hA : coeffFieldToClosure hT (tt m) = embeddingToClosure T (t (Fin.castLE hj m)) := by
        apply Subtype.ext
        simp only [coeffFieldToClosure, RingHom.codRestrict_apply, hk, htt, coe_embeddingToClosure, AlgHom.comp_apply]
      have hN : coeffFieldToSubring hT (tt m) = ⟨_, mem_seriesField_of_mem_closureSubring hT (eta_mem_closureSubring T (t (Fin.castLE hj m)))⟩ := by
        apply Subtype.ext
        simp only [coeffFieldToSubring, RingHom.codRestrict_apply, hk, htt]
        simp
      simp only [RingHom.comp_apply]
      rw [hA, hN, hrep, taylorSubstHom_apply, subst_sumArc_taylor_eta hT hψ0 hτ]
  have hc : ∀ x, constantCoeff ((ψ.comp (coeffFieldToClosure hT)) x) =
      constantCoeff (((taylorSubstHom hT hψ0 hτ).comp (coeffFieldToSubring hT)) x) := by
    intro x
    simp only [RingHom.comp_apply]
    rw [show constantCoeff (ψ (coeffFieldToClosure hT x)) = PowerSeries.constantCoeff (ψ (coeffFieldToClosure hT x)) from rfl, hψ0,
      show constantCoeff (taylorSubstHom hT hψ0 hτ (coeffFieldToSubring hT x)) =
        PowerSeries.constantCoeff (taylorSubstHom hT hψ0 hτ (coeffFieldToSubring hT x)) from rfl, taylorSubstHom_apply, constantCoeff_subst_sumArc_taylor hT hψ0 hτ]
    rfl
  have key := Desingularization.NilpotentDerivations.TaylorFlow.ringHom_ext_of_pBasis (τ := Unit) (R := Z.E.Q) p tt hdec' _ _ hu hc
  intro x
  exact RingHom.congr_fun key x

lemma norm_coeff_taylorSubstHom_le (hl1 : ∀ s, CoeffsNormLeOne (sumArc hT ψ τ s)) (w : Z.N) (m : ℕ) :
    ‖PowerSeries.coeff m (taylorSubstHom hT hψ0 hτ w)‖ ≤ ‖(w : Z.E.Q)‖ := by
  rw [taylorSubstHom_apply]
  have hg := weightedCoeffBound_subst zero_lt_one zero_le_one (norm_nonneg _) (constantCoeffsZero_sumArc hT hψ0 hτ)
    (weightedCoeffBound_one_of_coeffsNormLeOne hl1) (G := Z.taylor w) (fun I => by rw [one_pow, mul_one]; exact Z.norm_coeff_taylor_le w I)
  simpa using hg m

theorem apply_eq_taylorSubstHom [Fact p.Prime] [CharP Z.E.Q p] (hrep : ∀ h, ψ (embeddingToClosure T h) = subst τ (T.Φ h))
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, basisMonomial tt I * c I ^ p)
    (hψle : ∀ y m, ‖PowerSeries.coeff m (ψ y)‖ ≤ ‖(y : Z.E.Q)‖) (hl1 : ∀ s, CoeffsNormLeOne (sumArc hT ψ τ s))
    (y : closureSubring T) : ψ y = taylorSubstHom hT hψ0 hτ ⟨y, mem_seriesField_of_mem_closureSubring hT y.2⟩ := by
  set S := Subring.closure ((T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η)) with hS
  have hle : S ≤ closureSubring T := Subring.le_topologicalClosure _
  have key : ∀ z (hz : z ∈ S), ψ ⟨z, hle hz⟩ = taylorSubstHom hT hψ0 hτ ⟨z, mem_seriesField_of_mem_closureSubring hT (hle hz)⟩ := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨h, rfl⟩
      · rw [hT.K'] at hx
        obtain ⟨x', rfl⟩ := hx
        exact apply_coeffFieldToClosure_eq_taylorSubstHom hT hψ0 hτ hrep tt htt hdec x'
      · exact (hrep h).trans (by rw [taylorSubstHom_apply, subst_sumArc_taylor_eta hT hψ0 hτ])
    | zero => exact (map_zero ψ).trans (map_zero _).symm
    | one => exact (map_one ψ).trans (map_one _).symm
    | add x y hx hy ihx ihy =>
      show ψ (⟨x, hle hx⟩ + ⟨y, hle hy⟩) =
        taylorSubstHom hT hψ0 hτ (⟨x, mem_seriesField_of_mem_closureSubring hT (hle hx)⟩ + ⟨y, mem_seriesField_of_mem_closureSubring hT (hle hy)⟩)
      rw [map_add, map_add, ihx, ihy]
    | neg x hx ihx =>
      show ψ (-⟨x, hle hx⟩) = taylorSubstHom hT hψ0 hτ (-⟨x, mem_seriesField_of_mem_closureSubring hT (hle hx)⟩)
      rw [map_neg, map_neg, ihx]
    | mul x y hx hy ihx ihy =>
      show ψ (⟨x, hle hx⟩ * ⟨y, hle hy⟩) =
        taylorSubstHom hT hψ0 hτ (⟨x, mem_seriesField_of_mem_closureSubring hT (hle hx)⟩ * ⟨y, mem_seriesField_of_mem_closureSubring hT (hle hy)⟩)
      rw [map_mul, map_mul, ihx, ihy]
  ext m
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hy : (y : Z.E.Q) ∈ closure (S : Set Z.E.Q) := y.2
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hy ε hε
  have hb' := key b hb
  set yb : closureSubring T := y - ⟨b, hle hb⟩ with hyb
  have e1 : ψ y = ψ yb + ψ ⟨b, hle hb⟩ := by rw [← map_add, hyb, sub_add_cancel]
  have e2 : taylorSubstHom hT hψ0 hτ ⟨y, mem_seriesField_of_mem_closureSubring hT y.2⟩ =
      taylorSubstHom hT hψ0 hτ ⟨yb, mem_seriesField_of_mem_closureSubring hT yb.2⟩ + taylorSubstHom hT hψ0 hτ ⟨b, mem_seriesField_of_mem_closureSubring hT (hle hb)⟩ := by
    rw [← map_add]; congr 1; apply Subtype.ext; simp [hyb]
  rw [e1, e2, hb', map_add, map_add, add_sub_add_right_eq_sub, zero_add]
  have hn : ‖(yb : Z.E.Q)‖ ≤ ε := by
    rw [hyb]; simpa [dist_eq_norm] using hdist.le
  exact (norm_sub_le_max _ _).trans (max_le ((hψle yb m).trans hn)
    ((norm_coeff_taylorSubstHom_le hT hψ0 hτ hl1 _ m).trans hn))

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
