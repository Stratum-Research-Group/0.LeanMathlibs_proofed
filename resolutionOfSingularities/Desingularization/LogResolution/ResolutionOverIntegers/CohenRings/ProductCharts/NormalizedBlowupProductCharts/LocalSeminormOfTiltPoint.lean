import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UnitBallPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormWordExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer

universe u

namespace TiltPointSeminorm

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]

theorem fractionNorm_neg (z : FractionRing O) : fractionNorm Vp (-z) = fractionNorm Vp z := by
  rw [show -z = algebraMap O (FractionRing O) (-1) * z by simp, NormFunctionTransfer.fractionNorm_mul, NormFunctionTransfer.fractionNorm_algebraMap,
    Valuation.map_neg, Valuation.map_one, one_mul]

theorem fractionNorm_le_one_and_lt_iff_of_sub_lt {a b : FractionRing O} (h : (fractionNorm Vp (a - b) : ℝ) < 1) (hb : (fractionNorm Vp b : ℝ) ≤ 1) :
    (fractionNorm Vp a : ℝ) ≤ 1 ∧ ((fractionNorm Vp a : ℝ) < 1 ↔ (fractionNorm Vp b : ℝ) < 1) := by
  have e1 : a = (a - b) + b := by ring
  have e2 : b = -(a - b) + a := by ring
  have h1 : (fractionNorm Vp a : ℝ) ≤ max (fractionNorm Vp (a - b) : ℝ) (fractionNorm Vp b) := by
    conv_lhs => rw [e1]
    exact_mod_cast (fractionNorm_add_le_max Vp _ _).trans_eq (by simp)
  have h2 : (fractionNorm Vp b : ℝ) ≤ max (fractionNorm Vp (a - b) : ℝ) (fractionNorm Vp a) := by
    conv_lhs => rw [e2]
    have := fractionNorm_add_le_max Vp (-(a - b)) a
    rw [fractionNorm_neg] at this
    exact_mod_cast this.trans_eq (by simp)
  refine ⟨h1.trans (max_le h.le hb), ⟨fun ha => lt_of_le_of_lt h2 (max_lt h ha),
    fun hb' => lt_of_le_of_lt h1 (max_lt h hb')⟩⟩

noncomputable def localSeminormOfTiltPoint (τ' : TiltPoint Vp kb Kb) (hlin : ∀ c : kb, τ'.seminorm (algebraMap kb Kb c) ≤ 1) : LocalSeminorm kb Kb where
  R := τ'.R
  v := τ'.seminorm
  junk x hx := by unfold TiltPoint.seminorm; rw [dif_neg hx]
  nonneg := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormWordLeSupOpenMoves.seminorm_nonneg τ'
  one := by
    have h1 : τ'.η ⟨1, τ'.R.one_mem⟩ = algebraMap O (FractionRing O) 1 := by
      rw [map_one]; exact map_one τ'.η
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormWordLeSupOpenMoves.seminorm_eq_v_of_residueMap_eq_algebraMap τ' τ'.R.one_mem h1, map_one]; simp
  mul x hx y hy := by
    unfold TiltPoint.seminorm
    rw [dif_pos (τ'.R.mul_mem hx hy), dif_pos hx, dif_pos hy]
    have e : τ'.η ⟨x * y, τ'.R.mul_mem hx hy⟩ = τ'.η ⟨x, hx⟩ * τ'.η ⟨y, hy⟩ := map_mul τ'.η ⟨x, hx⟩ ⟨y, hy⟩
    rw [e, NormFunctionTransfer.fractionNorm_mul, NNReal.coe_mul]
  add x hx y hy := by
    unfold TiltPoint.seminorm
    rw [dif_pos (τ'.R.add_mem hx hy), dif_pos hx, dif_pos hy]
    have e : τ'.η ⟨x + y, τ'.R.add_mem hx hy⟩ = τ'.η ⟨x, hx⟩ + τ'.η ⟨y, hy⟩ := map_add τ'.η ⟨x, hx⟩ ⟨y, hy⟩
    rw [e]
    exact (NNReal.coe_le_coe.2 (fractionNorm_add_le_max Vp _ _)).trans_eq (NNReal.coe_max _ _)
  triv c := hlin c
  supp x hx := by
    unfold TiltPoint.seminorm
    rw [dif_pos hx, NNReal.coe_eq_zero, fractionNorm_eq_zero_iff]
    exact τ'.ker ⟨x, hx⟩

theorem liesOver_localSeminormOfTiltPoint (τ' : TiltPoint Vp kb Kb) (hlin : ∀ c : kb, τ'.seminorm (algebraMap kb Kb c) ≤ 1) : τ'.LiesOver (localSeminormOfTiltPoint τ' hlin) := ⟨rfl, fun _ => rfl⟩

theorem seminorm_eq_fractionNorm_residueMap {τ : TiltPoint Vp kb Kb} {f : Kb} (hf : f ∈ τ.R) : τ.seminorm f = fractionNorm Vp (τ.η ⟨f, hf⟩) := by
  unfold TiltPoint.seminorm; rw [dif_pos hf]

theorem coe_isLocalization_mk {Rb : Subalgebra kb Kb} {P : Ideal Rb} [P.IsPrime] (hle : Rb ≤ localizationAt Rb P)
    [Algebra Rb (localizationAt Rb P)] (hA : algebraMap Rb (localizationAt Rb P) = (Subalgebra.inclusion hle).toRingHom)
    [IsLocalization.AtPrime (localizationAt Rb P) P] (a : Rb) (s : P.primeCompl) (hs : (s : Kb) ≠ 0) :
    ((IsLocalization.mk' (localizationAt Rb P) a s : localizationAt Rb P) : Kb) = (a : Kb) / (s : Kb) := by
  have e := IsLocalization.mk'_spec (localizationAt Rb P) a s
  rw [hA] at e
  have e' := congrArg (fun x : localizationAt Rb P => (x : Kb)) e
  simp only [Subalgebra.coe_mul] at e'
  rw [eq_div_iff hs]
  exact e'

theorem exists_inTiltUnitBall_of_isUnitBallPoint (π : IdealSheaf kb Kb) (W : PointSpace kb Kb) (τ : TiltPoint Vp kb Kb) (Rb : Subalgebra kb Kb)
    (hc : IsCenterOfTiltPointIn W τ Rb) (hπ : π Rb ⊆ (Rb : Set Kb)) (φ : Rb →+* FractionRing O) (hφ : IsUnitBallPoint Vp π Rb τ φ) :
    ∃ τ' : TiltPoint Vp kb Kb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.InTiltUnitBall (V := Vp) π W τ τ' ∧ ∃ h : Rb ≤ τ'.R,
       τ'.η.comp (Subalgebra.inclusion h).toRingHom = φ := by
  classical
  have : IsDomain O := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨hR, ϖ, hϖ, hb1, hb2, hcl0, hmono⟩ := hφ
  have hclose : ∀ f : Rb, (fractionNorm Vp (φ f - τ.η (Subalgebra.inclusion hR f)) : ℝ) < 1 := fun f =>
    (hcl0 f).trans_lt (by exact_mod_cast hϖ)
  set P : Ideal Rb := RingHom.ker φ with hPdef
  haveI hP : P.IsPrime := RingHom.ker_isPrime φ
  have hle : Rb ≤ localizationAt Rb P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  letI : Algebra Rb (localizationAt Rb P) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI hloc : IsLocalization.AtPrime (localizationAt Rb P) P := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.isLocalization_atPrime_localizationAt hP hle
  have hunit : ∀ s : P.primeCompl, IsUnit (φ s) := fun s =>
    isUnit_iff_ne_zero.2 fun h0 => s.2 (RingHom.mem_ker.2 h0)
  have hs0 : ∀ s : P.primeCompl, ((s : Rb) : Kb) ≠ 0 := fun s h0 => by
    apply s.2
    have : (s : Rb) = 0 := Subtype.ext h0
    rw [this]; exact P.zero_mem
  let η : localizationAt Rb P →+* FractionRing O := IsLocalization.lift (M := P.primeCompl) (S := localizationAt Rb P) hunit
  have hη : ∀ x : Rb, η (algebraMap Rb (localizationAt Rb P) x) = φ x := fun x => IsLocalization.lift_eq hunit x
  have hA : algebraMap Rb (localizationAt Rb P) = (Subalgebra.inclusion hle).toRingHom := rfl
  have hker : ∀ x : localizationAt Rb P, η x = 0 ↔ ¬ IsUnitIn (localizationAt Rb P) (x : Kb) := by
    intro x
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    have hval : η (IsLocalization.mk' (localizationAt Rb P) a s) = φ a * ((hunit s).unit⁻¹ : (FractionRing O)ˣ) :=
      IsLocalization.lift_mk' hunit a s
    rw [coe_isLocalization_mk hle hA a s (hs0 s)]
    constructor
    · rintro h0 ⟨-, hne, hinv⟩
      have hx : (IsLocalization.mk' (localizationAt Rb P) a s : localizationAt Rb P) * ⟨((a : Kb) / s)⁻¹, hinv⟩ = 1 := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
        rw [coe_isLocalization_mk hle hA a s (hs0 s)]
        exact mul_inv_cancel₀ hne
      have := congrArg η hx
      rw [map_mul, map_one, h0, zero_mul] at this
      exact zero_ne_one this
    · intro hnu
      by_contra hne
      apply hnu
      have ha : φ a ≠ 0 := by
        intro ha0; apply hne; rw [hval, ha0, zero_mul]
      have haP : a ∉ P := fun h => ha (RingHom.mem_ker.1 h)
      have ha0 : (a : Kb) ≠ 0 := by
        intro h; apply haP; have : a = 0 := Subtype.ext h
        rw [this]; exact P.zero_mem
      refine ⟨(coe_isLocalization_mk hle hA a s (hs0 s)) ▸ (IsLocalization.mk' (localizationAt Rb P) a s).2, div_ne_zero ha0 (hs0 s), ?_⟩
      have hmem := (IsLocalization.mk' (localizationAt Rb P) (s : Rb) (⟨a, haP⟩ : P.primeCompl)).2
      rw [coe_isLocalization_mk hle hA (s : Rb) ⟨a, haP⟩ ha0] at hmem
      rw [inv_div]; exact hmem
  let τ' : TiltPoint Vp kb Kb := ⟨localizationAt Rb P, η, hker⟩
  have hres : τ'.η.comp (Subalgebra.inclusion hle).toRingHom = φ := by
    ext x; exact hη x
  have hval' : ∀ (f : Kb) (hf : f ∈ Rb) (h2 : f ∈ τ'.R), τ'.η ⟨f, h2⟩ = φ ⟨f, hf⟩ := by
    intro f hf h2
    have e : (⟨f, h2⟩ : localizationAt Rb P) = algebraMap Rb (localizationAt Rb P) ⟨f, hf⟩ := Subtype.ext rfl
    show η _ = _
    rw [e, hη]
  obtain ⟨hRbW, w0, hw0, hw0c⟩ := hc
  have hcen : ∀ f ∈ Rb, τ'.seminorm f ≤ 1 ∧ (τ'.seminorm f < 1 ↔ ¬ IsUnitIn Rb f) := fun f hf => by
    have hτ := hw0c.2 f hf
    rw [hw0.2 f, seminorm_eq_fractionNorm_residueMap (hR hf)] at hτ
    rw [seminorm_eq_fractionNorm_residueMap (hle hf), hval' f hf (hle hf)]
    have hcl := hclose ⟨f, hf⟩
    have hs := fractionNorm_le_one_and_lt_iff_of_sub_lt hcl hτ.1
    exact ⟨hs.1, hs.2.trans hτ.2⟩
  have hlin' : ∀ c : kb, τ'.seminorm (algebraMap kb Kb c) ≤ 1 := fun c => (hcen _ (Rb.algebraMap_mem c)).1
  refine ⟨τ', ⟨Rb, hRbW, ⟨w0, hw0, hw0c⟩, ⟨localSeminormOfTiltPoint τ' hlin', liesOver_localSeminormOfTiltPoint τ' hlin', hle, hcen⟩,
    ⟨ϖ, hϖ, fun f hf => ⟨hb1 f hf, ?_⟩, ?_⟩, ?_⟩, hle, hres⟩
  · by_cases hfR : f ∈ Rb
    · rw [seminorm_eq_fractionNorm_residueMap (hle hfR), hval' f hfR (hle hfR)]; exact hb2 ⟨f, hfR⟩ hf
    · exact absurd (hπ hf) hfR
  · intro f h1 h2 hf
    rw [hval' f hf h2]
    exact hcl0 ⟨f, hf⟩
  · intro m hm h1 h2
    rw [hval' m hm.1 h2]
    exact hmono ⟨m, hm.1⟩ hm

end TiltPointSeminorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
