import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthoPBasisSeparableExtension
import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RestrictedTaylor
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
import Desingularization.LogResolution.SphericallyCompleteFields.TensorFrobeniusIsometry
import Desingularization.LogResolution.PurelyInseparableApproximation.RestrictTaylor
import Desingularization.LogResolution.OrthonormalFrames.BaseSeriesIsometry
import Desingularization.LogResolution.OrthonormalFrames.FlagBasisInverse
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.BinomialCoordinateChange

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsOrthonormalPBasisCoordinates : Prop := ForallDescentLevel k p .top fun {_ P _ _ _ _ _ _ _ η _ t j hj} s _ Y => j = s →
  ∃ z : Fin j → Y.T.K', Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z ∧
    (∀ m, (z m : P) = η (t (Fin.castLE hj m)) / Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) - 1) ∧
    (∀ m, Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) ∈ Y.T.P₀ ∧
      ‖Y.i₀ (Y.ι₀ (t (Fin.castLE hj m)))‖ = ‖η (t (Fin.castLE hj m))‖ ∧
      η (t (Fin.castLE hj m)) = Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) * (1 + (z m : P))) ∧
    ∀ tK : Fin j → Y.T.K', (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) →
      Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK ∧ ∀ (c : (Fin j → Fin p) → Y.T.K') (J : Fin j → Fin p),
        ‖monomial p tK J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p tK I * c I ^ p‖

omit [Fact p.Prime] in
private lemma isPBasis_of_orthogonal_monomials {F : Type u} [NormedField F] [Fact p.Prime] [CharP F p] {j : ℕ} (u tK : Fin j → F)
    (hu : ∀ x : F, ∃ a : (Fin j → Fin p) → F, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (h0 : ∀ m, tK m ≠ 0)
    (ho : ∀ (c : (Fin j → Fin p) → F) (J : Fin j → Fin p), ‖monomial p tK J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p tK I * c I ^ p‖) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK := by
  classical
  have hind : ∀ a : (Fin j → Fin p) → F, ∑ I, (∏ m, tK m ^ (I m : ℕ)) * a I ^ p = 0 → ∀ I, a I = 0 := by
    intro a ha I
    have h := ho a I
    simp only [monomial] at h
    rw [ha, norm_zero] at h
    have hm : 0 < ‖∏ m, tK m ^ (I m : ℕ)‖ :=
      norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ (h0 m))
    have : ‖a I‖ ^ p = 0 := le_antisymm (by nlinarith [pow_nonneg (norm_nonneg (a I)) p]) (by positivity)
    exact norm_eq_zero.1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 this)
  intro f
  obtain ⟨a, ha⟩ := exists_eq_sum_pow_of_independent u tK hu hind f
  refine ⟨a, ha, fun b hb => funext fun I => ?_⟩
  have h := hind (fun I => b I - a I) (by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← hb, ← ha, sub_self]) I
  exact sub_eq_zero.1 h

theorem existsOrthonormalPBasisCoordinates_of_isTensorNormFrobeniusPow [CharP k p] (hT : IsTensorNormFrobeniusPow k p) : ExistsOrthonormalPBasisCoordinates k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hfr hsj Y hjs
  subst hjs
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  set τ : Fin j → P := fun m => η (t (Fin.castLE hj m)) with hτdef
  set θ : Fin j → P := fun m => Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) with hθdef
  have hθP : ∀ m, θ m ∈ Y.T.P₀ := fun m => (Y.P₀_eq _).2 ⟨_, rfl⟩
  choose ρ hρ hρθ using fun m => Y.T.P₀_perf (θ m) (hθP m)
  have hiso : ∀ c, ‖Y.i₀ c‖ = ‖c‖ := fun c => by rw [← Y.ξ_C, Y.ξ_iso]; exact supNorm_C c
  have hnθ : ∀ m, ‖θ m‖ = ‖τ m‖ := fun m => by simp only [θ, τ]; rw [hiso, Y.iso₀]
  have ht0 : ∀ m, t (Fin.castLE hj m) ≠ 0 := fun m => hfr.gr.2.1 ⟨Fin.castLE hj m, m.2⟩
  have hτ0 : ∀ m, τ m ≠ 0 := fun m => (map_ne_zero η).2 (ht0 m)
  have hθ0 : ∀ m, θ m ≠ 0 := fun m h => hτ0 m (norm_eq_zero.1 (by rw [← hnθ m, h, norm_zero]))
  have hτK : ∀ m, τ m ∈ Y.T.K' := fun m => Y.T.B₀_le _ (by
    rw [Y.B₀_eq]; exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩)
  have hθK : ∀ m, θ m ∈ Y.T.K' := fun m => Y.T.le₁ (hθP m)
  have hwK : ∀ m, τ m / θ m - 1 ∈ Y.T.K' := fun m =>
    Y.T.K'.sub_mem (Y.T.K'.div_mem (hτK m) (hθK m)) Y.T.K'.one_mem
  have hτL : ∀ m, τ m ∈ η.fieldRange.toSubfield := fun m => ⟨_, rfl⟩
  have hgr : ∀ g : (Fin j → Fin p) → P, (∀ I, g I ∈ η.fieldRange.toSubfield) → ∀ J,
      ‖(∏ m, τ m ^ (J m : ℕ)) * g J ^ p‖ ≤ ‖∑ I, (∏ m, τ m ^ (I m : ℕ)) * g I ^ p‖ := by
    intro g hg J
    choose b hb using hg
    have h := valuation_term_le_sum_of_isGradedPBasis (k := k) hfr.gr hj b J
    have hb' : ∀ I, η (b I) = g I := hb
    have h' : (v ((∏ m, t (Fin.castLE hj m) ^ (J m : ℕ)) * b J ^ p) : ℝ) ≤
        v (∑ I, (∏ m, t (Fin.castLE hj m) ^ (I m : ℕ)) * b I ^ p) := by exact_mod_cast h
    rw [← hv, ← hv] at h'
    simp only [map_mul, map_sum, map_prod, map_pow, hb'] at h'
    exact h'
  have hten := hT K P η n 0 j (n - j) v G Y.T 1
  have hw := orthonormal_div_monomials_of_isTensorNorm _ Y.T.K' Y.T.KK hten Y.T.le₂ τ θ ρ hτL (fun m => Y.T.le₁ (hρ m)) hρθ hθ0 hnθ hgr
  have hz := fun a ha J => orthonormal_sub_one_monomials_of_orthonormal Y.T.K' (fun m => τ m / θ m) hw a ha J
  set z : Fin j → Y.T.K' := fun m => ⟨τ m / θ m - 1, hwK m⟩
  have horth : ∀ (a : (Fin j → Fin p) → Y.T.K') J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p‖ := by
    intro a J
    have e : ((∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p : Y.T.K') : P) =
        ∑ I, (∏ m, (τ m / θ m - 1) ^ (I m : ℕ)) * (a I : P) ^ p := by
      push_cast; rfl
    calc ‖a J‖ ^ p = ‖(a J : P)‖ ^ p := rfl
      _ ≤ _ := hz (fun I => (a I : P)) (fun I => (a I).2) J
      _ = ‖((∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p : Y.T.K') : P)‖ := by rw [e]
  have htorth : ∀ tK : Fin j → Y.T.K', (∀ a, (tK a : P) = τ a) → ∀ (c : (Fin j → Fin p) → Y.T.K')
      (J : Fin j → Fin p), ‖monomial p tK J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p tK I * c I ^ p‖ := by
    intro tK htK c J
    set r : (Fin j → Fin p) → P := fun I => ∏ m, ρ m ^ (I m : ℕ)
    have hrK : ∀ I, r I ∈ Y.T.K' := fun I => Y.T.K'.prod_mem fun m _ => Y.T.K'.pow_mem (Y.T.le₁ (hρ m)) _
    have hrp : ∀ I, r I ^ p = ∏ m, θ m ^ (I m : ℕ) := by
      intro I; simp only [r, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [← pow_mul, mul_comm, pow_mul, hρθ]
    have hmon : ∀ I, ((monomial p tK I : Y.T.K') : P) = ∏ m, τ m ^ (I m : ℕ) := by
      intro I; simp only [monomial]; push_cast; simp only [htK]
    have hsplit : ∀ I, ∏ m, τ m ^ (I m : ℕ) = (∏ m, (τ m / θ m) ^ (I m : ℕ)) * r I ^ p := by
      intro I
      rw [hrp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [← mul_pow, div_mul_cancel₀ _ (hθ0 m)]
    have key := hw (fun I => r I * (c I : P)) (fun I => Y.T.K'.mul_mem (hrK I) (c I).2) J
    have hsum : ((∑ I, monomial p tK I * c I ^ p : Y.T.K') : P) =
        ∑ I, (∏ m, (τ m / θ m) ^ (I m : ℕ)) * (r I * (c I : P)) ^ p := by
      push_cast
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hmon, hsplit, mul_pow]; ring
    have hnJ : ‖((monomial p tK J : Y.T.K') : P)‖ = ‖r J‖ ^ p := by
      rw [hmon, ← norm_pow, hrp]; simp only [norm_prod, norm_pow, hnθ]
    show ‖((monomial p tK J : Y.T.K') : P)‖ * ‖(c J : P)‖ ^ p ≤ ‖((∑ I, monomial p tK I * c I ^ p : Y.T.K') : P)‖
    rw [hnJ, hsum, ← mul_pow, ← norm_mul]
    exact key
  refine ⟨z, ⟨fun x => exists_eq_sum_pow_of_independent Y.T.u z Y.T.opb.1 (fun a ha I => ?_) x,
    fun a J => ⟨horth a J, fun m => ?_⟩⟩, fun m => rfl, fun m => ⟨hθP m, hnθ m, ?_⟩, fun tK htK => ?_⟩
  · have h := horth a I
    rw [ha, norm_zero] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1
      (le_antisymm h (by positivity)))
  · show ‖τ m / θ m - 1‖ ≤ 1
    have h1 : ‖τ m / θ m‖ = 1 := by rw [norm_div, hnθ, div_self (norm_ne_zero_iff.2 (hτ0 m))]
    rw [sub_eq_add_neg]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) ?_
    rw [h1, norm_neg, norm_one, max_self]
  · show τ m = θ m * (1 + (τ m / θ m - 1))
    rw [add_sub_cancel, mul_div_cancel₀ _ (hθ0 m)]
  · have ho := htorth tK htK
    refine ⟨isPBasis_of_orthogonal_monomials p Y.T.u tK Y.T.opb.1 (fun m h => hτ0 m ?_) ho, ho⟩
    show η (t (Fin.castLE hj m)) = 0
    rw [← htK m, h]; rfl

theorem isOrthoPBasisBaseGenerators_of_existsOrthonormalPBasisCoordinates (h : ExistsOrthonormalPBasisCoordinates k p) : IsOrthoPBasisBaseGenerators k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y _ hjs tK htK
  obtain ⟨-, -, -, -, h4⟩ := h K P v G η n t s e' j hj hv hF hsj Y hjs
  exact h4 tK htK

theorem isPBasis_and_orthogonal_of_existsOrthonormalPBasisCoordinates (h : ExistsOrthonormalPBasisCoordinates k p) : ForallDescentLevel k p .top
    fun {_ P _ _ _ _ _ _ _ η n t j hj} s e' Y => e' = 0 → j = s → j < n →
      ∀ tK : Fin j → Y.T.K', (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK ∧
        ∀ (c : (Fin j → Fin p) → Y.T.K') (J : Fin j → Fin p),
          ‖monomial p (fun i => (tK i : P)) J‖ * ‖(c J : P)‖ ^ p ≤
            ‖∑ I, monomial p (fun i => (tK i : P)) I * (c I : P) ^ p‖ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y _ hjs _ tK htK
  obtain ⟨-, -, -, -, h4⟩ := h K P v G η n t s e' j hj hv hF hsj Y hjs
  obtain ⟨hpb, ho⟩ := h4 tK htK
  refine ⟨hpb, fun c J => ?_⟩
  have e1 : ∀ I, ((monomial p tK I : Y.T.K') : P) = monomial p (fun i => (tK i : P)) I := fun I => by
    simp only [monomial]; push_cast; rfl
  have e2 : ((∑ I, monomial p tK I * c I ^ p : Y.T.K') : P) = ∑ I, monomial p (fun i => (tK i : P)) I * (c I : P) ^ p := by
    push_cast; simp only [e1]
  rw [← e1, ← e2]
  exact ho c J

theorem existsOrthonormalPBasisCoordinates [CharP k p] : ExistsOrthonormalPBasisCoordinates k p := existsOrthonormalPBasisCoordinates_of_isTensorNormFrobeniusPow k p isTensorNormFrobeniusPow

theorem isOrthoPBasisBaseGenerators [CharP k p] : IsOrthoPBasisBaseGenerators k p := isOrthoPBasisBaseGenerators_of_existsOrthonormalPBasisCoordinates k p (existsOrthonormalPBasisCoordinates k p)

section
variable {k} {p} {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] [IsUltrametricDist P]
  {η : K →ₐ[k] P} {n n' j m : ℕ} {v : Valuation K ℝ≥0} {G : Ground p K v}

noncomputable def HullSetting.taylorRestriction (T : HullSetting p η n n' j m G) (x : T.KK) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := subst T.lift (T.taylor x)

end

namespace TaylorRestriction
open Desingularization.LogResolution.DeckTransformations.RestrictTaylor
variable {k} {p} {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] [IsUltrametricDist P]
  {η : K →ₐ[k] P} {n n' j m : ℕ} {v : Valuation K ℝ≥0} {G : Ground p K v}

private lemma hasSubst_lift (T : HullSetting p η n n' j m G) : HasSubst T.lift :=
  hasSubst_of_constantCoeff_zero (fun a => (T.lift_int a).2)

private lemma taylorRestriction_add (T : HullSetting p η n n' j m G) (x y : T.KK) : T.taylorRestriction (x + y) = T.taylorRestriction x + T.taylorRestriction y := by
  simp only [HullSetting.taylorRestriction, map_add, subst_add (hasSubst_lift T)]

private lemma taylorRestriction_mul (T : HullSetting p η n n' j m G) (x y : T.KK) : T.taylorRestriction (x * y) = T.taylorRestriction x * T.taylorRestriction y := by
  simp only [HullSetting.taylorRestriction, map_mul, subst_mul (hasSubst_lift T)]

private lemma taylorRestriction_sub (T : HullSetting p η n n' j m G) (x y : T.KK) : T.taylorRestriction (x - y) = T.taylorRestriction x - T.taylorRestriction y := by
  simp only [HullSetting.taylorRestriction, map_sub, subst_sub (hasSubst_lift T)]

private lemma taylorRestriction_neg (T : HullSetting p η n n' j m G) (x : T.KK) : T.taylorRestriction (-x) = -T.taylorRestriction x := by
  have := taylorRestriction_sub T 0 x
  simp only [zero_sub] at this
  rw [this, HullSetting.taylorRestriction, map_zero, ← coe_substAlgHom (hasSubst_lift T), map_zero, zero_sub]

private lemma norm_coeff_taylorRestriction_le (T : HullSetting p η n n' j m G) (x : T.KK) (I : Fin m →₀ ℕ) :
    ‖coeff I (T.taylorRestriction x)‖ ≤ ‖x‖ :=
  norm_coeff_subst_le (fun a => (T.lift_int a).1) (fun a => (T.lift_int a).2) (T.norm_coeff_taylor_le x) I

private lemma constantCoeff_taylorRestriction (T : HullSetting p η n n' j m G) (x : T.KK) : constantCoeff (T.taylorRestriction x) = x := by
  rw [HullSetting.taylorRestriction, constantCoeff_subst_of_constantCoeff_eq_zero (fun a => (T.lift_int a).2), T.constantCoeff_taylor]

private lemma taylorRestriction_of_mem_coeffField [CharP P p] (T : HullSetting p η n n' j m G) (x : T.KK)
    (hx : x.1 ∈ T.K') : T.taylorRestriction x = C x.1 := by
  obtain ⟨tay', hc, -, -, hfac⟩ := exists_ringHom_taylor_eq_subst_baseSeries Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap T.toUltrametricSetting
  have h1 : T.taylor x = subst T.st (tay' ⟨x.1, hx⟩) := hfac ⟨x.1, hx⟩
  show subst T.lift (T.taylor x) = _
  rw [h1, subst_comp_subst_apply (hasSubst_baseSeries _) (hasSubst_lift T)]
  have h0 : (fun s => subst T.lift (T.st s)) = 0 := funext T.lift_st
  rw [h0, subst_zero_eq_C_constantCoeff, hc]
  simp

private lemma isRestricted_taylorRestriction_of_mem_adjoinRangeClosure [CharP P p] (T : HullSetting p η n n' j m G)
    (x : T.KK) (hx : x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure) : Desingularization.NonarchimedeanAnalysis.IsRestricted (T.taylorRestriction x) := by
  have hcl : ∀ y ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η),
      ∃ hy : y ∈ T.KK, Desingularization.NonarchimedeanAnalysis.IsRestricted (T.taylorRestriction ⟨y, hy⟩) := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem z hz =>
      rcases hz with hz | ⟨h, rfl⟩
      · exact ⟨T.le₂ hz, by rw [taylorRestriction_of_mem_coeffField T _ hz]; exact Desingularization.LogResolution.DeckTransformations.RestrictTaylor.isRestricted_C _⟩
      · refine ⟨T.L_le h, ?_⟩
        show Desingularization.NonarchimedeanAnalysis.IsRestricted (subst T.lift (T.taylor ⟨η h, T.L_le h⟩))
        rw [T.lift_L]
        exact T.H.restr _
    | zero => exact ⟨T.KK.zero_mem, by rw [taylorRestriction_of_mem_coeffField T _ T.K'.zero_mem]; exact Desingularization.LogResolution.DeckTransformations.RestrictTaylor.isRestricted_C _⟩
    | one => exact ⟨T.KK.one_mem, by rw [taylorRestriction_of_mem_coeffField T _ T.K'.one_mem]; exact Desingularization.LogResolution.DeckTransformations.RestrictTaylor.isRestricted_C _⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1, hz2⟩ := hz
      refine ⟨T.KK.add_mem hy1 hz1, ?_⟩
      have := taylorRestriction_add T ⟨y, hy1⟩ ⟨z, hz1⟩
      rw [show (⟨y + z, T.KK.add_mem hy1 hz1⟩ : T.KK) = ⟨y, hy1⟩ + ⟨z, hz1⟩ from rfl, this]
      exact IsRestricted.add hy2 hz2
    | neg y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨T.KK.neg_mem hy1, ?_⟩
      rw [show (⟨-y, T.KK.neg_mem hy1⟩ : T.KK) = -⟨y, hy1⟩ from rfl, taylorRestriction_neg]
      exact IsRestricted.neg hy2
    | mul y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1, hz2⟩ := hz
      refine ⟨T.KK.mul_mem hy1 hz1, ?_⟩
      rw [show (⟨y * z, T.KK.mul_mem hy1 hz1⟩ : T.KK) = ⟨y, hy1⟩ * ⟨z, hz1⟩ from rfl, taylorRestriction_mul]
      exact IsRestricted.mul hy2 hz2
  apply isRestricted_of_uniform_approx
  intro ε hε
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨hyK, hyR⟩ := hcl y hyS
  refine ⟨T.taylorRestriction ⟨y, hyK⟩, hyR, fun I => ?_⟩
  rw [← map_sub, ← taylorRestriction_sub]
  refine lt_of_le_of_lt (norm_coeff_taylorRestriction_le T _ I) ?_
  rw [dist_eq_norm] at hxy
  exact hxy

theorem taylorRestriction_spec [CharP P p] (T : HullSetting p η n n' j m G) :
    (∀ x y, T.taylorRestriction (x + y) = T.taylorRestriction x + T.taylorRestriction y ∧ T.taylorRestriction (x * y) = T.taylorRestriction x * T.taylorRestriction y) ∧
    (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.taylorRestriction x) ∧ constantCoeff (T.taylorRestriction x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.taylorRestriction x) = ‖x‖) ∧
    (∀ x : T.KK, x.1 ∈ T.K' → T.taylorRestriction x = C x.1) ∧ (∀ x ∈ T.toUltrametricSetting.adjoinRangeClosure, x ∈ T.KK) ∧
    ∀ x : T.KK, x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.taylorRestriction x) := by
  refine ⟨fun x y => ⟨taylorRestriction_add T x y, taylorRestriction_mul T x y⟩, fun x => ?_, fun x hx => taylorRestriction_of_mem_coeffField T x hx,
    mem_ambientField_of_mem_adjoinRangeClosure T.toUltrametricSetting, fun x hx => isRestricted_taylorRestriction_of_mem_adjoinRangeClosure T x hx⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.taylorRestriction x) := ⟨‖x‖, norm_coeff_taylorRestriction_le T x⟩
  refine ⟨hb, constantCoeff_taylorRestriction T x, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_taylorRestriction_le T x)) ?_⟩
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorRestriction] at this
  exact this

end TaylorRestriction

def FlagBasisIsometryDistLEOne (κ : QuotientKind) : Prop := ForallDescentLevel k p κ fun {K P _ _ _ _ _ _ _ η _ _ _ _} _ _ Y => Y.T.toUltrametricSetting.OrthonormalOverUnitBall →
  ∀ (M : ℕ) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P), IsOrthonormalFlagBasis Y.T.toUltrametricSetting h A → ∀ (E : BigIsometricExtension k P)
    (g : E.Q ≃ₐ[k] E.Q), IsIsometryFixing (Set.range fun h => E.i (η h)) g →
      WoundFrames.IsFrameDistLE (A.map E.i) (A.map fun x => g (E.i x)) 1

theorem isOrthonormalFlagBasis_coeffFrame {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] [IsUltrametricDist P]
    {η : K →ₐ[k] P} {n n' j : ℕ} {v : Valuation K ℝ≥0} {G : Ground p K v} {T : GroundSetting p η n n' j G} (F : CoeffFrame T) :
    IsOrthonormalFlagBasis T.toUltrametricSetting F.h F.A :=
  ⟨F.A_mem, F.diag, F.tri, fun a => by rw [← F.x_eq]; exact F.x_le a,
    fun c hc a => by simpa only [← F.x_eq] using F.orth c hc a⟩

theorem isFrameDistLE_one_of_isOrthonormalFlagBasis {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] [IsUltrametricDist P]
    [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ} (T : UltrametricSetting p η n n' j) (hO : T.OrthonormalOverUnitBall) (M : ℕ) (h : Fin M → K)
    (A : Matrix (Fin M) (Fin M) P) (hW : IsOrthonormalFlagBasis T h A) (E : BigIsometricExtension k P) (g : E.Q ≃ₐ[k] E.Q)
    (hg : IsIsometryFixing (Set.range fun h => E.i (η h)) g) : WoundFrames.IsFrameDistLE (A.map E.i) (A.map fun x => g (E.i x)) 1 := by
  obtain ⟨tay', hc, -, hle, hfac⟩ := Desingularization.LogResolution.DeckTransformations.RestrictTaylor.exists_ringHom_taylor_eq_subst_baseSeries Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap T
  obtain ⟨B, hB, hBA⟩ := Desingularization.LogResolution.DeckTransformations.InverseSeries.exists_mul_eq_one_of_isOrthonormalFlagBasis T h A hW
  have hgs : IsIsometryFixing (Set.range fun h => E.i (η h)) g.symm := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [← hg.1 (g.symm x)]; simp
    · rw [AlgEquiv.symm_apply_eq]; exact (hg.2 x hx).symm
  set iR : P →+* E.Q := (E.i : P →+* E.Q) with hiR
  set gR : E.Q →+* E.Q := (g : E.Q →+* E.Q) with hgR
  have h1 : (A.map E.i)⁻¹ = B.map iR := Desingularization.LogResolution.DeckTransformations.InverseSeries.inv_map_eq_map_of_mul_eq_one hBA iR
  have h2 : (A.map fun x => g (E.i x))⁻¹ = B.map (gR.comp iR) := Desingularization.LogResolution.DeckTransformations.InverseSeries.inv_map_eq_map_of_mul_eq_one hBA (gR.comp iR)
  intro a l
  constructor
  · rw [h2, Matrix.mul_apply]
    have hm := Desingularization.LogResolution.DeckTransformations.InverseSeries.norm_sum_isometry_embedding_mul_le_one T hO tay' hc hle hfac h A B hW hB hBA E g.symm hgs a l
    have : ∑ m, (A.map E.i) a m * (B.map (gR.comp iR)) m l =
        g (∑ m, g.symm (E.i (A a m)) * E.i (B m l)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      simp [Matrix.map_apply, hgR, hiR]
    rw [this, hg.1]; exact hm
  · rw [h1, Matrix.mul_apply]
    exact Desingularization.LogResolution.DeckTransformations.InverseSeries.norm_sum_isometry_embedding_mul_le_one T hO tay' hc hle hfac h A B hW hB hBA E g hg a l

theorem flagBasisIsometryDistLEOne [CharP k p] (κ : QuotientKind) : FlagBasisIsometryDistLEOne k p κ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y hO M h A hW E g hg
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  exact isFrameDistLE_one_of_isOrthonormalFlagBasis k p Y.T.toUltrametricSetting hO M h A hW E g hg

theorem isFrameDistLE_one_of_coeffFrame [CharP k p] (κ : QuotientKind) : ForallDescentLevel k p κ fun {_ P _ _ _ _ _ _ _ η _ _ _ _} _ _ Y =>
    Y.T.toUltrametricSetting.OrthonormalOverUnitBall → ∀ (F : CoeffFrame Y.T.toGroundSetting) (E : BigIsometricExtension k P) (g : E.Q ≃ₐ[k] E.Q),
      IsIsometryFixing (Set.range fun h => E.i (η h)) g → WoundFrames.IsFrameDistLE (F.A.map E.i) (F.A.map fun x => g (E.i x)) 1 := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y hO F E g hg
  exact flagBasisIsometryDistLEOne k p κ K P v G η n t s e' j hj hv hF hsj Y hO F.M F.h F.A (isOrthonormalFlagBasis_coeffFrame k p F) E g hg

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
