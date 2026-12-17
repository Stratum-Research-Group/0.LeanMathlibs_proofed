import Desingularization.LogResolution.OrthonormalFrames.OrthonormalFrame
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ResidueFieldFiniteOverGauss
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IsometricSeriesLift
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.OrthonormalFrames Desingularization.LogResolution.DeckTransformations.FlagMatrix

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

def IsIsometricSeriesLift (T : SettingWithHull p η n n' j m) : Prop :=
  (∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y) ∧
  (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restrictTaylor x) ∧ constantCoeff (T.restrictTaylor x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.restrictTaylor x) = ‖x‖) ∧
  (∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1) ∧ (∀ x ∈ T.toUltrametricSetting.adjoinRangeClosure, x ∈ T.KK) ∧
  ∀ x : T.KK, x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restrictTaylor x)

theorem isIsometricSeriesLift_of_restrictionIsometricRingHom (hRF : RestrictionIsometricRingHom k p) (T : SettingWithHull p η n n' j m) : IsIsometricSeriesLift T :=
  hRF K P η n n' j m T

theorem exists_isGaussVariables_mem_closure (T : SettingWithHull p η n n' j m) (hR : IsIsometricSeriesLift T) :
    ∃ w : Fin m → P, (∀ l, w l ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η)) ∧ IsGaussVariables T.K' w := by
  obtain ⟨hadd, hiso, hK', -, -⟩ := hR
  let resH : T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P :=
    { toFun := T.restrictTaylor
      map_one' := by rw [hK' 1 T.K'.one_mem]; exact map_one C
      map_mul' := fun x y => (hadd x y).2
      map_zero' := by rw [hK' 0 T.K'.zero_mem]; exact map_zero C
      map_add' := fun x y => (hadd x y).1 }
  have hresH : ∀ x, resH x = T.restrictTaylor x := fun _ => rfl
  have hres_eta : ∀ h : K, T.restrictTaylor ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := fun h => T.lift_L h
  obtain ⟨y, hy, hGauss⟩ := T.indep
  have hrep : ∀ l, ∃ (nl : ℕ) (f : Fin nl → T.K') (hh : Fin nl → K),
      y l = ∑ i, (f i : P) • T.H.ex ⟨hh i, trivial⟩ := by
    intro l
    obtain ⟨nl, f, gg, hsum⟩ := Submodule.mem_span_set'.1 (hy l).1
    choose hh' hhh using fun i => (gg i).2
    refine ⟨nl, f, fun i => (hh' i : K), ?_⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hhh i]; rfl
  choose nl f hh hyrep using hrep
  let YK : Fin m → T.KK := fun l =>
    ∑ i, (⟨(f l i : P), T.le₂ (f l i).2⟩ : T.KK) * ⟨η (hh l i), T.L_le _⟩
  have hresY : ∀ l, resH (YK l) = y l := by
    intro l
    rw [map_sum, hyrep l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hresH, hresH, hK' _ (f l i).2, hres_eta, MvPowerSeries.smul_eq_C_mul]
  have hcoe : ∀ l, ((YK l : T.KK) : P) = ∑ i, (f l i : P) * η (hh l i) := by
    intro l; simp only [YK]; push_cast; rfl
  refine ⟨fun l => (YK l : P), fun l => ?_, ⟨fun l => ?_, fun Gp hGp I => ?_⟩⟩
  · show ((YK l : T.KK) : P) ∈ _
    rw [hcoe]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (Subring.subset_closure (Or.inl (f l i).2))
      (Subring.subset_closure (Or.inr ⟨_, rfl⟩))
  · show ‖YK l‖ ≤ 1
    rw [← (hiso (YK l)).2.2, ← hresH, hresY]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hy l).2
  · classical
    let z : T.KK := ∑ d ∈ Gp.support, (⟨Gp.coeff d, T.le₂ (hGp d)⟩ : T.KK) * ∏ i ∈ d.support, YK i ^ d i
    have hz : ((z : T.KK) : P) = MvPolynomial.eval (fun l => (YK l : P)) Gp := by
      rw [MvPolynomial.eval_eq]; simp only [z]; push_cast; rfl
    have hrz : resH z = MvPolynomial.aeval y Gp := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      simp only [z, map_sum, map_mul, map_prod, map_pow, hresY]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hresH, hK' _ (hGp d)]
      rfl
    have h1 := hGauss Gp I
    rw [← hrz, hresH, (hiso z).2.2] at h1
    calc ‖Gp.coeff I‖ ≤ ‖z‖ := h1
      _ = ‖MvPolynomial.eval (fun l => (YK l : P)) Gp‖ := by rw [← hz]; rfl

theorem isGaussVariables_cast {E : Type u} [NormedField E] (K' : Subfield E) {m m' : ℕ} (h : m = m') (w : Fin m → E)
    (hw : IsGaussVariables K' w) : IsGaussVariables K' (fun i : Fin m' => w (Fin.cast h.symm i)) := by
  subst h; simpa using hw

variable [Fact p.Prime] [CharP P p]

theorem isPIndependentOverClosure_fFiniteGroundFrame (T : SettingWithHull p η n n' j m) (F : OrthonormalFlagFrame T.toUltrametricSetting) (hR : IsIsometricSeriesLift T)
    (hxi : ∀ b, evalMap T.K'.subtype F.x (setYZero ((fFiniteGroundFrame F).ringPBasisSeries b)) = η (ringPBasis F b)) :
    IsPIndependentOverClosure p (fFiniteGroundFrame F) T.K'.subtype F.x := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  have : CharP K p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff P p x, ← map_natCast η.toRingHom x, map_eq_zero_iff _ η.toRingHom.injective]⟩
  have hKc : IsClosed (T.K' : Set P) :=
    (completeSpace_coe_iff_isComplete.mp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph)).isClosed
  let D : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.DenseModelData p T.K' K :=
    { kst := T.an.kst, e0 := T.an.e0, e'' := T.an.e'', s0 := T.an.s0, ss := T.an.ss,
      pbst := T.an.pbst, fg := T.an.fin, l := T.l, m := ringPBasisCard F, tb := T.tb, y := ringPBasis F,
      pb := isPBasis_baseGenerators_ringPBasis F, s0_tb := T.s0_mem, x := η.toRingHom, x_tb := fun i => map_baseGenerators_mem_coeffField (T := T.toUltrametricSetting) i,
      al := T.K'.subtype.comp T.an.al, al_mem := fun c => (T.an.al c).2, al_le := T.an.al_le,
      al_s0 := T.an.al_s0, ρ0 := T.an.ρ0, ρ0_lt := T.an.ρ0_lt, al_lnk := T.an.al_lnk }
  have hsub : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤
      (Subfield.closure ((T.K' : Set P) ∪ Set.range D.x)).toSubring :=
    Subring.closure_le.2 fun z hz => Subfield.subset_closure hz
  have hRF : ∀ z ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η), z ∈ D.completedCompositum := fun z hz =>
    subset_closure (hsub hz)
  obtain ⟨w, hwR, hwG⟩ := exists_isGaussVariables_mem_closure T hR
  have hm : m = ringPBasisCard F := by have h1 := numBaseGenerators_add_ringPBasisCard F; have h2 := T.nK; omega
  obtain ⟨-, huniq⟩ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.isPBasisOfOrthonormal p P T.K' hKc K D T.u T.opb
    ⟨fun i => w (Fin.cast hm.symm i), fun i => ⟨hRF _ (hwR _), hwG.1 _⟩, isGaussVariables_cast T.K' hm w hwG⟩
  have hsub' : Subring.closure (Set.range T.K'.subtype ∪ Set.range F.x) ≤
      (Subfield.closure ((T.K' : Set P) ∪ Set.range D.x)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro z (⟨y, rfl⟩ | ⟨l, rfl⟩)
    · exact Subfield.subset_closure (Or.inl y.2)
    · show F.x l ∈ Subfield.closure ((T.K' : Set P) ∪ Set.range D.x)
      rw [F.x_eq]
      exact Subfield.sum_mem _ fun a _ => Subfield.mul_mem _ (Subfield.subset_closure (Or.inl (F.A_mem _ _)))
        (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
  intro c hc hsum I J
  have hmem : ∀ I J, c I J ∈ D.completedCompositum := fun I J => closure_mono hsub' (hc I J)
  have h0 := huniq c hmem (by
    rw [← hsum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    unfold Desingularization.LogResolution.AlgClosedValuedFields.evalMonomial
    congr 2
    exact Finset.prod_congr rfl fun b _ => congrArg (· ^ (J b : ℕ)) (hxi b).symm)
  exact congrFun (congrFun h0 I) J

theorem isPIndependentOverClosure_of_restrictionIsometricRingHom (hRF : RestrictionIsometricRingHom k p) (T : SettingWithHull p η n n' j m) (F : OrthonormalFlagFrame T.toUltrametricSetting)
    (hxi : ∀ b, evalMap T.K'.subtype F.x (setYZero ((fFiniteGroundFrame F).ringPBasisSeries b)) = η (ringPBasis F b)) :
    IsPIndependentOverClosure p (fFiniteGroundFrame F) T.K'.subtype F.x :=
  isPIndependentOverClosure_fFiniteGroundFrame T F (isIsometricSeriesLift_of_restrictionIsometricRingHom hRF T) hxi

end Desingularization.LogResolution.DeckTransformations.IsometricSeriesLift
