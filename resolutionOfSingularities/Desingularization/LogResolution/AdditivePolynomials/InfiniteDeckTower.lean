import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.InfiniteResidueField
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

theorem existsCurveOfInfiniteDeckTower_of_perfect {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hNN : ConstantResidueOfCountable k p) (hRep : TriangularSubstActsOnEchelonBasis.{u}) (hUnw : NotWoundOfUnitriangularGroup.{u} p) (hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p)
    (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p) : ExistsCurveOfInfiniteDeckTower k p := by
  intro K P _ _ _ _ _ _ v η j U hv hCnt hA
  classical
  obtain ⟨A⟩ := hA
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') p := charP_normResidueField U
  let Γ' := (reducedFrameRepresentation U A).range
  have hUT : ∀ g ∈ Γ', IsLowerUnitriangular (g : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) := by
    rintro _ ⟨δ, rfl⟩
    rw [val_reducedFrameRepresentation]
    exact (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A (A.Γ.inv_mem δ.2)).1
  have hinf : (Γ' : Set (GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))).Infinite := by
    haveI : Infinite A.Γ := Set.infinite_coe_iff.2 A.inf
    rw [MonoidHom.coe_range]
    exact Set.infinite_range_of_injective (reducedFrameRepresentation_injective U A)
  haveI : Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hinf (Set.toFinite _)
  obtain ⟨G₀, hG₀Γ, hP⟩ := hUnw (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') U.M Γ' hUT hinf
  have hlev : ∀ g ∈ G₀, ∃ m, ∃ δ : A.Γ, reducedFrameRepresentation U A δ = g ∧ (δ : U.AA ≃+* U.AA) ∈ A.E m := by
    intro g hg
    obtain ⟨δ, hδ⟩ := hG₀Γ g hg
    obtain ⟨m, hm⟩ := A.cover δ δ.2
    exact ⟨m, δ, hδ, hm⟩
  let M₀ : GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') → ℕ := fun g => if h : g ∈ G₀ then Classical.choose (hlev g h) else 0
  let n := G₀.sup M₀
  have hG₀E : ∀ g ∈ G₀, ∃ δ : A.Γ, reducedFrameRepresentation U A δ = g ∧ (δ : U.AA ≃+* U.AA) ∈ A.E n := by
    intro g hg
    obtain ⟨δ, hδg, hδm⟩ := Classical.choose_spec (hlev g hg)
    refine ⟨δ, hδg, A.mono ?_ hδm⟩
    have : M₀ g = Classical.choose (hlev g hg) := dif_pos hg
    rw [← this]; exact Finset.le_sup hg
  have hisoE := isIsometry_of_mem_exhaustion U A n
  have hmE : ∀ δ ∈ A.E n, IsCloseToIdentityOnSubfield U δ := fun δ h => A.grp.base δ (A.le n h)
  obtain ⟨χ, hχ1, hχ⟩ := exists_norm_le_one_automorphismSum_eq_one U (A.E n) (A.fin n) hisoE
    (fun δ hδ hne => A.grp.free δ (A.le n hδ) hne)
  obtain ⟨φ, hφinv, c, hc0, hc1, hφc⟩ := exists_invariant_ringHom_of_automorphismSum_eq_one U (A.E n) (A.fin n) hisoE hmE hUU hTay hχ1 hχ
  have hφle : ∀ g : U.K', ‖(φ g : P)‖ ≤ ‖(g : P)‖ := by
    intro g
    have e : (φ g : P) = (g : P) + ((φ g : P) - g) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    exact (hφc g).trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
  have hι : ∀ r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K', ∃ y : unitBall U, (y : P) ∈ invariantSubring U (A.E n) ∧ reduction U y = residueFieldToResidueRing U r := by
    intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    have ha : ‖((a : U.K') : P)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.1 a.2
    refine ⟨⟨φ a, (φ a).2, (hφle a).trans ha⟩, (mem_invariantSubring_iff U (A.E n) (φ a)).2 fun δ hδ => hφinv δ hδ a, ?_⟩
    rw [residueFieldToResidueRing_residue, reduction_eq_iff]
    refine lt_of_le_of_lt (hφc a) ?_
    rcases le_or_gt c 0 with h | h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)) one_pos
    · exact lt_of_le_of_lt (mul_le_of_le_one_right h.le ha) hc1
  have hIC := mem_reducedInvariants_of_mem_residueIdeal U A n hι
  let G0 : CurveSubring U :=
    { subring := invariantSubring U (A.E n)
      le := invariantSubring_le_adjoinRangeClosure U (A.E n)
      closed := isClosed_invariantSubring U (A.E n) hisoE
      hL := fun g => (mem_invariantSubring_iff U (A.E n) ⟨η g, U.hL g⟩).2 fun δ hδ => A.grp.apply_embedding δ (A.le n hδ) g
      ι := U.AA.subtype.comp φ
      ι_mem := fun g => (mem_invariantSubring_iff U (A.E n) (φ g)).2 fun δ hδ => hφinv δ hδ g
      ι_near := ⟨c, hc1, fun g => hφc g⟩
      int := fun a => by
        refine ⟨(orbitCharpoly U (A.E n) (A.fin n) hisoE (frameUnitBall U a)).map (unitBall U).subtype,
          (orbitCharpoly_monic U (A.E n) (A.fin n) hisoE _).map _, fun i => ?_, ?_⟩
        · rw [Polynomial.coeff_map]
          exact ⟨orbitCharpoly_coeff_mem_invariantSubring U (A.E n) (A.fin n) hisoE _ i,
            ((orbitCharpoly U (A.E n) (A.fin n) hisoE (frameUnitBall U a)).coeff i).2.2⟩
        · have : U.x a = (unitBall U).subtype (frameUnitBall U a) := rfl
          rw [this, Polynomial.eval_map, Polynomial.eval₂_at_apply, orbitCharpoly_eval_self, map_zero]
      Cb := reducedInvariants U (A.E n) hι
      Cb_eq := mem_reducedInvariants_iff_exists_norm_sub_lt_one U (A.E n) hι }
  refine ⟨{ toCurveSubring := G0
            nn := hNN K P v η j U hv hCnt G0
            curve := ⟨0, fun F _ => ?_⟩
            act := ?_ }⟩
  · have hP' := hP F.m (genericInducedMatrix hRep F hIC) F.boundedDegreeRelations
    simp only [map_eval_genericInducedMatrix] at hP'
    apply hP'
    · exact ⟨F.N₂, fun Q hQ => hQ.1⟩
    · rintro _ ⟨δ, rfl⟩
      rw [val_reducedFrameRepresentation]
      have hg := isTriangularPreserving_reducedFrameMatrix U A n hι (A.Γ.inv_mem δ.2)
      exact memUnitriangularStabilizer_inducedMatrix hRep F hIC hg.1 hg.2
    · rintro _ ⟨δ, rfl⟩ _ ⟨ε, rfl⟩
      rw [Units.val_mul, val_reducedFrameRepresentation, val_reducedFrameRepresentation]
      exact inducedMatrix_mul hRep F hIC (isTriangularPreserving_reducedFrameMatrix U A n hι (A.Γ.inv_mem δ.2)).1 (isTriangularPreserving_reducedFrameMatrix U A n hι (A.Γ.inv_mem ε.2)).1
    · intro g hg
      obtain ⟨δ, rfl, hδE⟩ := hG₀E g hg
      rw [val_reducedFrameRepresentation]
      have hθ : ((δ⁻¹ : A.Γ) : U.AA ≃+* U.AA) ∈ A.E n := by
        rw [Subgroup.coe_inv]; exact (A.E n).inv_mem hδE
      exact inducedMatrix_eq_one_of_linearSubst_sub_mem hRep F hIC (isTriangularPreserving_reducedFrameMatrix U A n hι (A.Γ.inv_mem δ.2)).1 (linearSubst_reducedFrameMatrix_sub_mem_of_mem_exhaustion U A n hι hθ)
    · let f : (U.AA ≃+* U.AA) → GL (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') := fun δ =>
        if h : δ ∈ A.Γ then reducedFrameRepresentation U A ⟨δ, h⟩ else 1
      refine ((A.fin n).image f).subset ?_
      rintro g ⟨⟨δ, rfl⟩, h1⟩
      rw [val_reducedFrameRepresentation] at h1
      have hgood := (isTriangularPreserving_reducedFrameMatrix U A n hι (A.Γ.inv_mem δ.2)).1
      have hfix := forall_linearSubst_sub_mem_of_inducedMatrix_eq_one hRep F hIC hgood h1
      have hθ := mem_exhaustion_of_linearSubst_sub_mem U A n hι (A.Γ.inv_mem δ.2) hfix
      have hδ : (δ : U.AA ≃+* U.AA) ∈ A.E n := by
        simpa using (A.E n).inv_mem hθ
      refine ⟨δ, hδ, ?_⟩
      simp only [f, dif_pos δ.2]
  · intro h hh
    obtain ⟨H, σ, hIs, hY⟩ := A.act h hh
    refine ⟨H, σ, hIs, ?_⟩
    intro y hyC hy1
    have hf : ‖H (U.jA y)‖ ≤ 1 := by rw [hIs.1]; exact (norm_ofAdjoinRange_le U y).trans hy1
    have hfix : ∀ δ ∈ A.E n, ∃ Δ, U.IsIsometricExtension δ Δ ∧ Δ (H (U.jA y)) = H (U.jA y) := by
      intro δ hδ
      obtain ⟨δ', hδ', Δ, Δ', hΔ, hΔ', hcomm⟩ := hY n δ hδ
      refine ⟨Δ, hΔ, ?_⟩
      rw [hcomm, hΔ'.2.1, (mem_invariantSubring_iff U (A.E n) y).1 hyC δ' hδ']
    exact exists_norm_sub_sum_lt_one_of_invariant U (A.E n) (A.fin n) hisoE hχ1 hχ _ hf hfix

end Desingularization.LogResolution.AnalyticFrames
