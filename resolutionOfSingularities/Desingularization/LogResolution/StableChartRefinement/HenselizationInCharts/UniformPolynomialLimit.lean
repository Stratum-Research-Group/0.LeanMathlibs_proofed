import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CoordinateTranslation
import Desingularization.LogResolution.ThickLocalUniformization.HenselFactorOfAction
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosurePBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.SeparatingRadius
import Desingularization.LogResolution.ThickLocalUniformization.HenselFactorOfActionDefs
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
open IntermediateField Cardinal MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

theorem exists_taylorDatum (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (hf : IsFrobeniusFinite p κ) :
    ∃ e, Nonempty (TaylorDatum κ p e) := by
  classical
  obtain ⟨e, s, hs⟩ := (PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ hf).1
  obtain ⟨T, ⟨h1, h2⟩, -⟩ := PBasisProperties.existsUniqueTaylorMap p κ s hs
  refine ⟨e, ⟨⟨s, fun c => (hs c).exists, T, fun c => h2 c, fun b n => ?_⟩⟩⟩
  show MvPowerSeries.coeff n (T (s b)) = _
  rw [h1, map_add, MvPowerSeries.coeff_X, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
  by_cases h0 : n = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]; simp
  · rw [if_neg h0, if_neg h0, zero_add]

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K L : IntermediateField k Ω} {m : ℕ} {z : Fin m → Ω}
  (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))

def algHomOfRingHom (P : L →+* Ω) : L →ₐ[k] Ω :=
  { P with
    commutes' := fun c => by
      obtain ⟨c', h1, h2⟩ := (bot_le : (⊥ : Subfield Ω) ≤ (⊥ : Subfield k).map (algebraMap k Ω)) (hk c)
      obtain rfl := (algebraMap k Ω).injective h2
      exact (bot_le : (⊥ : Subfield k) ≤ (P.comp (algebraMap k L)).eqLocusField (algebraMap k Ω)) h1 }

theorem algHomOfRingHom_coe (P : L →ₐ[k] Ω) : algHomOfRingHom hk (P : L →+* Ω) = P := rfl

abbrev algebraOfSubfieldLE (g : Subfield Ω) (L : IntermediateField k Ω) (h : ∀ c ∈ g, c ∈ L) : Algebra g L :=
  (Subfield.inclusion (show g ≤ L.toSubfield from h)).toAlgebra

include hk in
theorem adjoinTuple_of_isAffineModel {g : Subfield Ω} {A : Subalgebra k Ω} (hA : IsAffineModel g (normValuation Ω) K A) (hL : L = adjoinTuple K z) (h : ∀ c ∈ g, c ∈ L) :
    letI := algebraOfSubfieldLE g L h; Algebra.EssFiniteType g L := by
  classical
  letI := algebraOfSubfieldLE g L h
  obtain ⟨S, hS⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.exists_overGround_eq_adjoin_finset hk hA
  let T : Finset Ω := S ∪ Finset.univ.image z
  let D := IntermediateField.adjoin g (T : Set Ω)
  haveI : Algebra.EssFiniteType g D := IntermediateField.essFiniteType_iff.2 ⟨T, rfl⟩
  have hSK : ∀ x ∈ S, x ∈ K := fun x hx =>
    (show x ∈ Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.overGround g K _ from hS ▸ IntermediateField.subset_adjoin g _ hx)
  have h1 : D ≤ Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.overGround g L h := IntermediateField.adjoin_le_iff.2 fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact le_of_eq_adjoinTuple hL (hSK x hx)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact mem_of_eq_adjoinTuple hL i
  have h2 : L ≤ D.toSubfield.toIntermediateField fun c => D.algebraMap_mem ⟨_, (bot_le : (⊥ : Subfield Ω) ≤ g) (hk c)⟩ := by
    rw [hL]
    refine sup_le (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
    · have : x ∈ IntermediateField.adjoin g (S : Set Ω) := hS ▸ (show x ∈ Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.overGround g K _ from hx)
      exact IntermediateField.adjoin.mono g _ _ (by simp [T]) this
    · rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin g _ (by simp [T])
  let φ : D →ₐ[g] L :=
    { toFun := fun x => ⟨x, h1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  exact Algebra.EssFiniteType.of_surjective φ fun y => ⟨⟨y, h2 y.2⟩, rfl⟩

theorem mk_adjoinTuple_lt {c : Cardinal.{u}} (hc : ℵ₀ < c) (hK : #K < c) (hL : L = adjoinTuple K z) : #L < c := by
  choose F G _ e using exists_eq_aevalTuple_div hL
  have h1 : #L ≤ #(MvPolynomial (Fin m) K × MvPolynomial (Fin m) K) :=
    mk_le_of_injective (f := fun f => (F f, G f)) fun f f' h => by
      rw [e f, e f', show F f = F f' from (Prod.ext_iff.1 h).1, show G f = G f' from (Prod.ext_iff.1 h).2]
  have h2 : #(MvPolynomial (Fin m) K) < c := by
    refine (MvPolynomial.cardinalMk_le_max_lift (σ := Fin m) (R := K)).trans_lt ?_
    simp only [lift_uzero, max_lt_iff]
    exact ⟨⟨hK, by simpa using (Cardinal.natCast_lt_aleph0 (n := m)).trans hc⟩, hc⟩
  refine h1.trans_lt ?_
  rw [mk_prod, lift_id]
  exact mul_lt_of_lt hc.le h2 h2

variable (C : ValuationChart (normValuation Ω) K) (j : Fin C.c) (r : ℝ≥0) (hL : L = adjoinTuple K z) (i₀ : Fin m) [PerfectField k]
  [CompleteSpace Ω] (hR : IsSeparatingRadius C j r) {rz : Fin m → ℝ≥0} (h0 : rz i₀ = r) (hr : ∀ i, 0 < rz i)
  (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val z rz) {c : Cardinal.{u}} (hB : IsCardinalSaturated k Ω c) (hK : #K < c) (σ : ℤ)

noncomputable def shiftActionRingHom (P : L →+* Ω) (s : Fin 1 → Ω) : L →+* Ω := shiftAction C j r hL i₀ (algHomOfRingHom hk P) (σ * s 0)

omit [PerfectField k] [CompleteSpace Ω] in
theorem preservesValuation_of_isIsometricPolydiscPoint {P : L →+* Ω} {s : Fin 1 → Ω} (g : IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) P s) :
    PreservesValuation (normValuation Ω) (algHomOfRingHom hk P) ∧ ‖(σ : Ω) * s 0‖ ≤ 1 :=
  ⟨fun f => NNReal.eq (g.1 f), by
    rw [norm_mul]; exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one Ω σ) (norm_nonneg _) (g.2 0)⟩

include p hR h0 hr hG hB hK in
theorem isUniformPolynomialLimit_inclusion_and_gradedTrivial (f : K) : IsUniformPolynomialLimit (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (inclusion (le_of_eq_adjoinTuple hL) f) ∧
    IsUniformlyGradedTrivial (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (inclusion (le_of_eq_adjoinTuple hL) f) := by
  have hr1 : (r : ℝ) < 1 := hR.2.1
  have sp := fun P s (g : IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) P s) =>
    (isTranslateByCoord_shiftAction C j r hL i₀ p hk hR h0 hr hG (preservesValuation_of_isIsometricPolydiscPoint hk σ g).1 (preservesValuation_of_isIsometricPolydiscPoint hk σ g).2).1
  have onR : ∀ f : C.R, IsUniformPolynomialLimit (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (inclusion (le_of_eq_adjoinTuple hL) (toField C f)) ∧
      IsUniformlyGradedTrivial (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (inclusion (le_of_eq_adjoinTuple hL) (toField C f)) := fun f => by
    constructor
    · intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_pow_lt p (NNReal.coe_nonneg r) hr1 hε
      obtain ⟨F, -, hF⟩ := exists_polynomial_approx_of_isCenterRingShift p hk C j N f
      let φ : C.R →+* L := (inclusion (le_of_eq_adjoinTuple hL) : K →+* L).comp (Subalgebra.inclusion (centerRing_le_toSubalgebra C) : C.R →+* K)
      refine ⟨F.eval₂ ((MvPolynomial.C : L →+* MvPolynomial (Fin 1) L).comp φ)
        (MvPolynomial.C (⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ : L) * ((σ : MvPolynomial (Fin 1) L) * X 0)), fun P s g => ?_⟩
      have := (hF _ _ _ r hr1 (fun x => (norm_restrictToCenterRing_apply C (preservesValuation_comp_inclusion hL (preservesValuation_of_isIsometricPolydiscPoint hk σ g).1) x).trans_le (normValuation_le_iff.1 (C.valuation_le_one x.2)))
        (sp P s g).1).trans hN.le
      rw [← coe_eval₂Hom, Polynomial.hom_eval₂]
      have a1 : (eval₂Hom P s).comp (MvPolynomial.C.comp φ) = (restrictAdjoinToCenterRing C hL (algHomOfRingHom hk P) : C.R →+* Ω) :=
        RingHom.ext fun x => eval₂Hom_C _ _ _
      have a2 : eval₂Hom P s (MvPolynomial.C (⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ : L) * ((σ : MvPolynomial (Fin 1) L) * X 0)) =
          algHomOfRingHom hk P ⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ * (σ * s 0) := by
        rw [map_mul, map_mul, map_intCast, eval₂Hom_C, eval₂Hom_X']; rfl
      rw [a1, a2]; exact this
    · by_cases hf : (f : Ω) = 0
      · exact ⟨0, one_pos, fun P s _ => by rw [show toField C f = 0 from Subtype.ext hf]; simp⟩
      obtain ⟨b, hb⟩ := exists_isGaussOfRadius hB hK (s := r) hR.1
      obtain ⟨Q, ⟨⟨β, hβ, h1⟩, h2⟩, h3⟩ := hR.2.2.1 K.val b (fun _ => rfl) (NNReal.coe_le_coe.1 hb.1.le)
      have hsh : IsCenterRingShift C j (restrictToCenterRing C K.val) b r (restrictToCenterRing C Q) := by
        have := isCenterRingShift_norm_radius C j p hk (norm_restrictToCenterRing_val C) (hb.1.trans_lt hr1) hβ (Q := restrictToCenterRing C Q)
          ⟨fun f => h1 (toField C f) f.2, fun i => h2 i _ rfl⟩
        rwa [hb.1] at this
      have hf0 := norm_pos_iff.2 hf
      refine ⟨‖Q (toField C f) - f‖ / ‖(f : Ω)‖, (div_lt_one hf0).2 (h3 (toField C f) fun e => hf (congrArg Subtype.val e)),
        fun P s g => ?_⟩
      have := norm_sub_le_of_isCenterRingShift p hk C j hr1 (norm_restrictToCenterRing_val C) (norm_restrictToCenterRing_apply C (preservesValuation_comp_inclusion hL (preservesValuation_of_isIsometricPolydiscPoint hk σ g).1)) (isGaussOfRadius_restrictToCenterRing C hb)
        (norm_coord_mul_le r hL i₀ h0 hG (preservesValuation_of_isIsometricPolydiscPoint hk σ g).1 (preservesValuation_of_isIsometricPolydiscPoint hk σ g).2) hsh (sp P s g).1 f
      exact this.trans (le_of_eq (div_mul_cancel₀ _ hf0.ne').symm)
  obtain ⟨n, d, -, rfl⟩ := exists_eq_toField_div C f
  rw [map_div₀, div_eq_mul_inv]
  exact ⟨GaussBounds.isUniformPolynomialLimit_mul (onR n).1 (GaussBounds.isUniformPolynomialLimit_inv (onR d).1 (onR d).2) (onR n).2 (GaussBounds.isUniformlyGradedTrivial_inv (onR d).2),
    GaussBounds.isUniformlyGradedTrivial_mul (onR n).2 (GaussBounds.isUniformlyGradedTrivial_inv (onR d).2)⟩

include p hR h0 hr hG hB hK in
theorem isUniformPolynomialLimit_aevalTuple_and_gradedTrivial (F : MvPolynomial (Fin m) K) : IsUniformPolynomialLimit (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (aevalTuple hL F) ∧
    IsUniformlyGradedTrivial (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (aevalTuple hL F) := by
  classical
  have sp := fun P s (g : IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) P s) =>
    (isTranslateByCoord_shiftAction C j r hL i₀ p hk hR h0 hr hG (preservesValuation_of_isIsometricPolydiscPoint hk σ g).1 (preservesValuation_of_isIsometricPolydiscPoint hk σ g).2).1
  have aK := isUniformPolynomialLimit_inclusion_and_gradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ
  constructor
  · induction F using MvPolynomial.induction_on with
    | C x => simpa [aevalTuple] using (aK x).1
    | add F G hF hG =>
      intro ε hε
      obtain ⟨q, hq⟩ := hF ε hε
      obtain ⟨q', hq'⟩ := hG ε hε
      refine ⟨q + q', fun P s g => ?_⟩
      rw [map_add, map_add, eval₂_add, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq P s g) (hq' P s g))
    | mul_X F i hF =>
      intro ε hε
      have hp : (0 : ℝ) < rz i := hr i
      obtain ⟨q, hq⟩ := hF (ε / rz i) (div_pos hε hp)
      refine ⟨q * MvPolynomial.C ⟨z i, mem_of_eq_adjoinTuple hL i⟩, fun P s g => ?_⟩
      have e1 : aevalTuple hL (X i) = ⟨z i, mem_of_eq_adjoinTuple hL i⟩ := by simp [aevalTuple]
      have e2 : shiftActionRingHom hk C j r hL i₀ σ P s ⟨z i, mem_of_eq_adjoinTuple hL i⟩ = P ⟨z i, mem_of_eq_adjoinTuple hL i⟩ := (sp P s g).2 i
      have e3 : ‖P ⟨z i, mem_of_eq_adjoinTuple hL i⟩‖ = rz i := (g.1 _).trans (congrArg NNReal.toReal (hG.1 i))
      rw [map_mul, map_mul, e1, e2, eval₂_mul, eval₂_C, ← sub_mul, norm_mul, e3, ← le_div_iff₀ hp]
      exact hq P s g
  · choose θ t0 t1 t2 using fun x => GaussBounds.exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial (aK x).2
    let Θ := F.support.fold max 0 fun d => θ (F.coeff d)
    have hΘ0 : 0 ≤ Θ := (Finset.le_fold_max _).2 (Or.inl le_rfl)
    refine ⟨Θ, (Finset.fold_max_lt _).2 ⟨one_pos, fun d _ => t1 _⟩, fun P s g => ?_⟩
    have e2 : (fun i => shiftAction C j r hL i₀ (algHomOfRingHom hk P) (σ * s 0) ⟨z i, mem_of_eq_adjoinTuple hL i⟩) =
        fun i => algHomOfRingHom hk P ⟨z i, mem_of_eq_adjoinTuple hL i⟩ := funext (sp P s g).2
    show ‖shiftAction C j r hL i₀ (algHomOfRingHom hk P) (σ * s 0) (aevalTuple hL F) - algHomOfRingHom hk P (aevalTuple hL F)‖ ≤ Θ * ‖(aevalTuple hL F : Ω)‖
    rw [map_aevalTuple, map_aevalTuple, e2, eval₂_sub_eval₂_eq_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd => ?_
    have e3 : ∀ i, ‖algHomOfRingHom hk P ⟨z i, mem_of_eq_adjoinTuple hL i⟩‖ = rz i := fun i => (g.1 _).trans (congrArg NNReal.toReal (hG.1 i))
    rw [norm_mul, norm_prod, coe_aevalTuple]
    simp only [norm_pow, e3]
    have hp : (0 : ℝ) ≤ ∏ i, (rz i : ℝ) ^ d i := by positivity
    have h1 : θ (F.coeff d) ≤ Θ := (Finset.le_fold_max _).2 (Or.inr ⟨d, hd, le_rfl⟩)
    calc _ ≤ θ (F.coeff d) * ‖((F.coeff d : K) : Ω)‖ * ∏ i, (rz i : ℝ) ^ d i :=
          mul_le_mul_of_nonneg_right (t2 _ P s g) hp
      _ ≤ Θ * (‖((F.coeff d : K) : Ω)‖ * ∏ i, (rz i : ℝ) ^ d i) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_coeff_mul_prod_pow_le_norm_eval₂ hG F d) hΘ0

include p hR h0 hr hG hB hK in
theorem isUniformPolynomialLimit_and_isUniformlyGradedTrivial (f : L) : IsUniformPolynomialLimit (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) f ∧
    IsUniformlyGradedTrivial (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) f :=
  GaussBounds.isUniformPolynomialLimit_and_isUniformlyGradedTrivial_of_subring (aevalTuple hL).toRingHom.range
    (fun f => by obtain ⟨F, G, h, e⟩ := exists_eq_aevalTuple_div hL f; exact ⟨_, ⟨F, rfl⟩, _, ⟨G, rfl⟩, h, e⟩)
    (by rintro _ ⟨F, rfl⟩; exact (isUniformPolynomialLimit_aevalTuple_and_gradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ F).1)
    (by rintro _ ⟨F, rfl⟩; exact (isUniformPolynomialLimit_aevalTuple_and_gradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ F).2) f

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
