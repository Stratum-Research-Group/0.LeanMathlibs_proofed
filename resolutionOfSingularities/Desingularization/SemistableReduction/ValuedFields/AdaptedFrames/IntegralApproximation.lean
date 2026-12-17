import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueFieldCharacteristic
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk

theorem exists_integral_approximation {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hNN : countNonneg k p) (hRep : CoordinateRepresentation.{u}) (hUnw : unwoundMatrix.{u} p) (hUU : Desingularization.SemistableReduction.RegularModels.HullDynamics.unitSubgroup.{u} p)
    (hTay : Desingularization.SemistableReduction.RegularModels.HullDynamics.taylorExpansion.{u} p) : curveActionDataOfGroupAction k p := by
  intro K P _ _ _ _ _ _ v η j U hv hCnt hA
  classical
  obtain ⟨A⟩ := hA
  haveI : CharP (residue U.K') p := residueField_charP U
  let Γ' := (representationRestriction U A).range
  have hUT : ∀ g ∈ Γ', IsUpperTriangular (g : Matrix (Fin U.M) (Fin U.M) (residue U.K')) := by
    rintro _ ⟨δ, rfl⟩
    rw [restrictHom_apply]
    exact (hom_spec U A (A.Γ.inv_mem δ.2)).1
  have hinf : (Γ' : Set (GL (Fin U.M) (residue U.K'))).Infinite := by
    haveI : Infinite A.Γ := Set.infinite_coe_iff.2 A.inf
    rw [MonoidHom.coe_range]
    exact Set.infinite_range_of_injective (restrictHom_injective U A)
  haveI : Infinite (residue U.K') := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hinf (Set.toFinite _)
  obtain ⟨G₀, hG₀Γ, hP⟩ := hUnw (residue U.K') U.M Γ' hUT hinf
  have hlev : ∀ g ∈ G₀, ∃ m, ∃ δ : A.Γ, representationRestriction U A δ = g ∧ (δ : U.AA ≃+* U.AA) ∈ A.E m := by
    intro g hg
    obtain ⟨δ, hδ⟩ := hG₀Γ g hg
    obtain ⟨m, hm⟩ := A.cover δ δ.2
    exact ⟨m, δ, hδ, hm⟩
  let M₀ : GL (Fin U.M) (residue U.K') → ℕ :=
    fun g => if h : g ∈ G₀ then Classical.choose (hlev g h) else 0
  let n := G₀.sup M₀
  have hG₀E : ∀ g ∈ G₀, ∃ δ : A.Γ, representationRestriction U A δ = g ∧ (δ : U.AA ≃+* U.AA) ∈ A.E n := by
    intro g hg
    obtain ⟨δ, hδg, hδm⟩ := Classical.choose_spec (hlev g hg)
    refine ⟨δ, hδg, A.mono ?_ hδm⟩
    have : M₀ g = Classical.choose (hlev g hg) := dif_pos hg
    rw [← this]
    exact Finset.le_sup hg
  have hisoE := nonempty_algEquiv U A n
  have hmE : ∀ δ ∈ A.E n, supNormBound U δ := fun δ h => A.grp.base δ (A.le n h)
  obtain ⟨χ, hχ1, hχ⟩ := exists_character U (A.E n) (A.fin n) hisoE
    (fun δ hδ hne => A.grp.free δ (A.le n hδ) hne)
  obtain ⟨φ, hφinv, c, hc0, hc1, hφc⟩ :=
    exists_embedding U (A.E n) (A.fin n) hisoE hmE hUU hTay hχ1 hχ
  have hφle : ∀ g : U.K', ‖(φ g : P)‖ ≤ ‖(g : P)‖ := by
    intro g
    have e : (φ g : P) = (g : P) + ((φ g : P) - g) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    exact (hφc g).trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
  have hι : ∀ r : residue U.K', ∃ y : residueSeriesRing U, (y : P) ∈ extensionCoefficient U (A.E n) ∧ Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk.reduction U y = residueFieldInclusion U r := by
    intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    have ha : ‖((a : U.K') : P)‖ ≤ 1 := mem_representatives.1 a.2
    refine ⟨⟨φ a, (φ a).2, (hφle a).trans ha⟩,
      (mem_completion U (A.E n) (φ a)).2 fun δ hδ => hφinv δ hδ a, ?_⟩
    rw [residue_algebraMap, residue_eq_iff]
    refine lt_of_le_of_lt (hφc a) ?_
    rcases le_or_gt c 0 with h | h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)) one_pos
    · exact lt_of_le_of_lt (mul_le_of_le_one_right h.le ha) hc1
  have hIC := ideal_le_closure U A n hι
  let G0 : CurveData U :=
    { C := extensionCoefficient U (A.E n)
      le := completion_le U (A.E n)
      closed := completion_isClosed U (A.E n) hisoE
      hL := fun g => (mem_completion U (A.E n) ⟨η g, U.hL g⟩).2 fun δ hδ => A.grp.invariant δ (A.le n hδ) g
      ι := U.AA.subtype.comp φ
      ι_mem := fun g => (mem_completion U (A.E n) (φ g)).2 fun δ hδ => hφinv δ hδ g
      ι_near := ⟨c, hc1, fun g => hφc g⟩
      int := fun a => by
        refine ⟨(seriesCoefficientProjection U (A.E n) (A.fin n) hisoE (seriesVariable U a)).map (residueSeriesRing U).subtype,
          (charpoly_monic U (A.E n) (A.fin n) hisoE _).map _, fun i => ?_, ?_⟩
        · rw [Polynomial.coeff_map]
          exact ⟨charpoly_coeff_mem U (A.E n) (A.fin n) hisoE _ i,
            ((seriesCoefficientProjection U (A.E n) (A.fin n) hisoE (seriesVariable U a)).coeff i).2.2⟩
        · have : U.x a = (residueSeriesRing U).subtype (seriesVariable U a) := rfl
          rw [this, Polynomial.eval_map, Polynomial.eval₂_at_apply, charpoly_eval, map_zero]
      Cb := extensionCoefficientBound U (A.E n) hι
      Cb_eq := closure_eq U (A.E n) hι }
  refine ⟨{ toCurveData := G0
            nn := hNN K P v η j U hv hCnt G0
            curve := ⟨0, fun F _ => ?_⟩
            act := ?_ }⟩
  · have hP' := hP F.m (automorphism hRep F hIC) F.ideal
    simp only [section_eq] at hP'
    apply hP'
    · exact ⟨F.N₂, fun Q hQ => hQ.1⟩
    · rintro _ ⟨δ, rfl⟩
      rw [restrictHom_apply]
      have hg := isGood_hom U A n hι (A.Γ.inv_mem δ.2)
      exact stabilizer_cocycle hRep F hIC hg.1 hg.2
    · rintro _ ⟨δ, rfl⟩ _ ⟨ε, rfl⟩
      rw [Units.val_mul, restrictHom_apply, restrictHom_apply]
      exact cocycle_mul hRep F hIC (isGood_hom U A n hι (A.Γ.inv_mem δ.2)).1
        (isGood_hom U A n hι (A.Γ.inv_mem ε.2)).1
    · intro g hg
      obtain ⟨δ, rfl, hδE⟩ := hG₀E g hg
      rw [restrictHom_apply]
      have hθ : ((δ⁻¹ : A.Γ) : U.AA ≃+* U.AA) ∈ A.E n := by
        rw [Subgroup.coe_inv]
        exact (A.E n).inv_mem hδE
      exact cocycle_eq_one_of_fixes hRep F hIC (isGood_hom U A n hι (A.Γ.inv_mem δ.2)).1 (fixes_extension U A n hι hθ)
    · let f : (U.AA ≃+* U.AA) → GL (Fin U.M) (residue U.K') := fun δ =>
        if h : δ ∈ A.Γ then representationRestriction U A ⟨δ, h⟩ else 1
      refine ((A.fin n).image f).subset ?_
      rintro g ⟨⟨δ, rfl⟩, h1⟩
      rw [restrictHom_apply] at h1
      have hgood := (isGood_hom U A n hι (A.Γ.inv_mem δ.2)).1
      have hfix := fixes_of_cocycle_eq_one hRep F hIC hgood h1
      have hθ := mem_extension_of_fixes_closure U A n hι (A.Γ.inv_mem δ.2) hfix
      have hδ : (δ : U.AA ≃+* U.AA) ∈ A.E n := by
        simpa using (A.E n).inv_mem hθ
      refine ⟨δ, hδ, ?_⟩
      simp only [f, dif_pos δ.2]
  · intro h hh
    obtain ⟨H, σ, hIs, hY⟩ := A.act h hh
    refine ⟨H, σ, hIs, ?_⟩
    intro y hyC hy1
    have hf : ‖H (U.jA y)‖ ≤ 1 := by
      rw [hIs.1]
      exact (norm_lift_le U y).trans hy1
    have hfix : ∀ δ ∈ A.E n, ∃ Δ, U.IsExtension δ Δ ∧ Δ (H (U.jA y)) = H (U.jA y) := by
      intro δ hδ
      obtain ⟨δ', hδ', Δ, Δ', hΔ, hΔ', hcomm⟩ := hY n δ hδ
      refine ⟨Δ, hΔ, ?_⟩
      rw [hcomm, hΔ'.2.1, (mem_completion U (A.E n) y).1 hyC δ' hδ']
    exact stabilizer_le U (A.E n) (A.fin n) hisoE hχ1 hχ _ hf hfix

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
