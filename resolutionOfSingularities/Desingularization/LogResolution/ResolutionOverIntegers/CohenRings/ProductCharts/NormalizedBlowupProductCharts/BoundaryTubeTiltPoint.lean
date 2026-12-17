import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ChartFormLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RingHomLiftOnProductChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (le_localizationAt coe_ne_zero_of_not_mem mem_localizationAt)

universe u

namespace ProductChartLift

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
  {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_tubeTiltPoint_isRestriction_of_mem_boundaryTube (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (wb : LocalSeminorm kb yy.tiltData.Kb)
    (hwb : wb ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb yy.tiltData.T.Fb.X) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (hτw : τ.LiesOver wb) :
    ∃ (z : TubeTiltPoint Vp yy.A) (ζ : yy.A.Point) (i : yy.D.ι), ζ ∈ yy.A.F.tube yy.A.space ∧ LiesOverSeminormPoint z.1 ζ ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ ∧ yy.D.A i ≤ z.1.R ∧ (∀ b, z.1.seminorm (yy.prod.β b) = 0) ∧
      (∃ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (yy.prod.tiltChart i).Rb, wb.IsCentredAt R) ∧
      ∃ R₀ ∈ yy.A.F.X, ζ.HasCenterOn R₀ ∧ yy.D.A i ≤ R₀ ∧ (1 : yy.A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R₀ := by
  classical
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨hsX, h1π, R, ⟨hRX, hRZ⟩, hcent⟩ := hwb
  obtain ⟨i, hRi⟩ := yy.prod.cover R hRX hRZ
  have hDC := yy.prod.tiltChart_mem i
  obtain ⟨-, -, hRbπ⟩ := yy.tiltData.T.chRb _ hDC
  have hRbR : (yy.prod.tiltChart i).Rb ≤ R := TiltSeminormPointsCoverOfMoveRefinement.le_of_mem_spec_commRing hRi
  have hτR : τ.R = wb.R := hτw.1.symm
  have hRτ : (yy.prod.tiltChart i).Rb ≤ τ.R := fun x hx => hτR ▸ hcent.1 (hRbR hx)
  have hτv : ∀ x, τ.seminorm x = wb.v x := fun x => (hτw.2 x).symm
  have hle : ∀ x ∈ (yy.prod.tiltChart i).Rb, τ.seminorm x ≤ 1 := fun x hx => by
    rw [hτv]; exact (hcent.2 x (hRbR hx)).1
  have hlt : ∀ x ∈ (yy.prod.tiltChart i).Rb, ¬ IsUnitIn R x → wb.v x < 1 := fun x hx hn =>
    ((hcent.2 x (hRbR hx)).2).2 hn
  have hπnu : ¬ IsUnitIn R (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) := by
    rintro ⟨-, hne, hinv⟩
    apply hRZ
    rw [hRbπ R hRi]
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hinv⟩, ?_⟩
    rw [Subalgebra.smul_def]
    exact inv_mul_cancel₀ hne
  obtain ⟨P0, hP0c, hP0, c, hc, hcc⟩ := yy.prod.hh_pol i
  have hu : τ.seminorm (MvPolynomial.constantCoeff P0) = 1 := by
    rw [hτv, hcc]
    have hπR : (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) ∈ (yy.prod.tiltChart i).Rb :=
      ((yy.prod.tiltChart i).πRb).2
    have hx : (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) * c ∈ (yy.prod.tiltChart i).Rb :=
      Subalgebra.mul_mem _ hπR hc
    refine toFun_one_add_of_lt_one wb (hcent.1 (hRbR hx)) ?_
    rw [wb.mul _ (hcent.1 (hRbR hπR)) _ (hcent.1 (hRbR hc))]
    calc wb.v _ * wb.v c ≤ wb.v _ * 1 :=
          mul_le_mul_of_nonneg_left (hcent.2 c (hRbR hc)).1 (wb.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt _ hπR hπnu
  obtain ⟨φ, hφy, hφβ, hφloc⟩ := exists_ringHom_lift_on_productChart Vp yy.ib yy.prod.β yy.prod.indep (yy.prod.tiltChart i).Rb (yy.prod.hh i)
    (yy.D.A i) (yy.prod.A_eq i) P0 hP0c hP0 τ hRτ hle hu
  have hibA : ∀ y ∈ (yy.prod.tiltChart i).Rb, yy.ib y ∈ yy.D.A i := fun y hy => by
    rw [yy.prod.A_eq i]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨y, hy, rfl⟩))
  have hβA : ∀ b, yy.prod.β b ∈ yy.D.A i := fun b => by
    rw [yy.prod.A_eq i]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))
  have hφv : ∀ y (hy : y ∈ (yy.prod.tiltChart i).Rb), (Vp.v (φ ⟨yy.ib y, hibA y hy⟩) : ℝ) = wb.v y := fun y hy => by
    rw [← hτv, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap, hφy y hy]
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm; rw [dif_pos (hRτ hy)]
  obtain ⟨γ, hαγ, hTeq⟩ := yy.prod.T_eq
  have hXb : ∀ a, yy.tiltData.tiltCoord a ∈ (yy.prod.tiltChart i).Rb := fun a => le_tiltAffineRing yy.tiltData hDC (yy.tiltData.XbA a).2
  set g' : yy.tiltData.Kb := ∏ a, yy.tiltData.tiltCoord a ^ γ a with hg'
  set g : yy.tiltData.Kb := ∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a with hg
  have hg'R : g' ∈ (yy.prod.tiltChart i).Rb := prod_mem fun a _ => pow_mem (hXb a) _
  have hgR : g ∈ (yy.prod.tiltChart i).Rb := prod_mem fun a _ => pow_mem (hXb a) _
  have hgg : g = g' ^ yy.D.r₀ := by
    rw [hg, hg', ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hαγ a, ← pow_mul, mul_comm]
  have hTsub : (⟨yy.D.T, yy.D.T_mem i⟩ : yy.D.A i) = ⟨yy.ib g', hibA g' hg'R⟩ := Subtype.ext hTeq
  have hTpow : (Vp.v (φ ⟨yy.D.T, yy.D.T_mem i⟩) : ℝ) ^ yy.D.r₀ = wb.v g := by
    rw [← hφv g hgR, hTsub]
    have : (⟨yy.ib g, hibA g hgR⟩ : yy.D.A i) = ⟨yy.ib g', hibA g' hg'R⟩ ^ yy.D.r₀ :=
      Subtype.ext (by rw [SubmonoidClass.coe_pow]; show yy.ib g = yy.ib g' ^ yy.D.r₀; rw [hgg, map_pow])
    rw [this, map_pow, map_pow, NNReal.coe_pow]
  have hpullg : ∀ R' ∈ yy.tiltData.T.Fb.X, pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π R' = spanIn R' {g} :=
    fun R' hR' => yy.tiltData.clauses.2.2.2.2.2.2.2.1 R' hR'
  have hglt : wb.v g < 1 := by
    refine hlt g hgR ?_
    rintro ⟨-, hne, hinv⟩
    apply hRZ
    rw [hpullg R hRX]
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hinv⟩, ?_⟩
    rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hne
  have hgpos : wb.v g ≠ 0 := by
    have h1 := mem_pullback_of_mem hsX h1π
    rw [hpullg _ hsX] at h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    rw [Subalgebra.smul_def] at hr
    have hr' : (r : yy.tiltData.Kb) * g = 1 := hr
    have hg0 : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr'; exact zero_ne_one hr'
    have hgw : g ∈ wb.R := hcent.1 (hRbR hgR)
    intro h0
    refine ((wb.supp g hgw).1 h0) ⟨hgw, hg0, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left hr']; exact r.2
  have hr₀ : yy.D.r₀ ≠ 0 := Nat.pos_iff_ne_zero.1 yy.D.r₀_pos
  have hT0 : φ ⟨yy.D.T, yy.D.T_mem i⟩ ≠ 0 := fun h0 => by
    rw [h0, map_zero, NNReal.coe_zero, zero_pow hr₀] at hTpow; exact hgpos hTpow.symm
  have hT1 : Vp.v (φ ⟨yy.D.T, yy.D.T_mem i⟩) < 1 := by
    rcases lt_or_eq_of_le (Vp.le_one (φ ⟨yy.D.T, yy.D.T_mem i⟩)) with h | h
    · exact h
    · rw [h, NNReal.coe_one, one_pow] at hTpow; linarith
  obtain ⟨ζ', w, hR', hη', hover, htube, R₀, hR₀X, hcent₀, hAR₀, hpull₀⟩ :=
    exists_tiltPoint_liesOver_boundaryTube_of_ringHom Vp yy.A yy.D i φ hT0 hT1
  have hXAAb := space_eq_spec yy.tiltData
  have hAAbRb : yy.tiltData.AAb ≤ (yy.prod.tiltChart i).Rb := le_tiltAffineRing yy.tiltData hDC
  obtain ⟨q0, hq0, hq0eq⟩ : wb.R ∈ spec yy.tiltData.AAb := hXAAb ▸ hsX
  have hAR' : yy.D.A i ≤ ζ'.R := fun x hx => hR' ▸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.le_localizationAt _ _ hx
  have hζη : ∀ y (hy : y ∈ (yy.prod.tiltChart i).Rb) (h' : yy.ib y ∈ ζ'.R), ζ'.η ⟨yy.ib y, h'⟩ = τ.η ⟨y, hRτ hy⟩ := by
    intro y hy h'
    have e1 := hη' ⟨yy.ib y, hibA y hy⟩ h'
    exact e1.trans (hφy y hy _)
  have hτU : ∀ y (hy : y ∈ τ.R), τ.η ⟨y, hy⟩ ≠ 0 ↔ IsUnitIn τ.R y := fun y hy => by
    rw [Ne, τ.ker ⟨y, hy⟩, not_not]
  have hfrac : ∀ x ∈ τ.R, ∃ a ∈ (yy.prod.tiltChart i).Rb, ∃ b ∈ (yy.prod.tiltChart i).Rb, IsUnitIn τ.R b ∧ x = a / b := by
    intro x hx
    rw [hτR, hq0eq] at hx
    obtain ⟨a, b, hb, hab⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.mem_localizationAt hq0).1 hx
    have hbR : ((b : yy.tiltData.Kb)) ∈ τ.R := by rw [hτR, hq0eq]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.le_localizationAt _ _ b.2
    have hbinv : (b : yy.tiltData.Kb)⁻¹ ∈ τ.R := by
      rw [hτR, hq0eq]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    exact ⟨a, hAAbRb a.2, b, hAAbRb b.2, ⟨hbR, _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.coe_ne_zero_of_not_mem hb, hbinv⟩, hab⟩
  have hR1 : τ.R = ζ'.R.comap yy.ib := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, haRb, b, hbRb, hbU, hab⟩ := hfrac x hx
      have hbk : (⟨yy.ib b, hibA _ hbRb⟩ : yy.D.A i) ∉ RingHom.ker φ := by
        intro hk
        apply (hτU _ (hRτ hbRb)).2 hbU
        rw [← hφy _ hbRb (hibA _ hbRb), RingHom.mem_ker.1 hk, map_zero]
      show yy.ib x ∈ ζ'.R
      rw [hR']
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.mem_localizationAt (RingHom.ker_isPrime φ)).2 ⟨⟨yy.ib a, hibA _ haRb⟩, _, hbk, ?_⟩
      show yy.ib x = yy.ib a / yy.ib b
      rw [hab, map_div₀]
    · intro hx
      have hx2 : yy.ib x ∈ localizationAt (yy.D.A i) (RingHom.ker φ) := hR' ▸ hx
      obtain ⟨c₁, hc₁, c₂, hc₂, hv2, hxc⟩ := hφloc x hx2
      have hc2U : IsUnitIn τ.R c₂ := by
        refine (hτU _ (hRτ hc₂)).1 fun h0 => hv2 ?_
        unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm; rw [dif_pos (hRτ hc₂), h0, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_eq_zero_iff Vp (0 : FractionRing O)).2 rfl]; rfl
      have hx' : x = c₁ * c₂⁻¹ := by rw [← hxc, mul_inv_cancel_right₀ hc2U.2.1]
      rw [hx']; exact τ.R.mul_mem (hRτ hc₁) hc2U.2.2
  have hrestr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib ζ' τ := by
    refine ⟨hR1, fun x hx hx' => ?_⟩
    obtain ⟨a, haRb, b, hbRb, hbU, hab⟩ := hfrac x hx
    have hb0 : (b : yy.tiltData.Kb) ≠ 0 := hbU.2.1
    have e1 := residueMap_mul τ hx (hRτ hbRb) (hRτ haRb) (by rw [hab, div_mul_cancel₀ _ hb0])
    have e2 := residueMap_mul ζ' hx' (hAR' (hibA _ hbRb)) (hAR' (hibA _ haRb))
      (by rw [← map_mul, hab, div_mul_cancel₀ _ hb0])
    rw [hζη _ hbRb, hζη _ haRb, ← e1] at e2
    exact (mul_right_cancel₀ ((hτU _ (hRτ hbRb)).2 hbU) e2).symm
  refine ⟨⟨ζ', w, htube, hover⟩, w, i, ?_, hover, hrestr, hAR', fun b => ?_, ⟨R, hRi, hcent⟩, R₀, hR₀X,
    hcent₀, hAR₀, hpull₀⟩
  · obtain ⟨h1, h2, R', hR'', hc'⟩ := htube
    exact ⟨h1, h2, R', hR''.1, hc'⟩
  · show ζ'.seminorm (yy.prod.β b) = 0
    have e1 := hη' ⟨yy.prod.β b, hβA b⟩ (hAR' (hβA b))
    rw [hφβ, map_zero] at e1
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
    rw [dif_pos (hAR' (hβA b))]
    erw [e1]
    rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_eq_zero_iff Vp (0 : FractionRing O)).2 rfl]; rfl

end ProductChartLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
