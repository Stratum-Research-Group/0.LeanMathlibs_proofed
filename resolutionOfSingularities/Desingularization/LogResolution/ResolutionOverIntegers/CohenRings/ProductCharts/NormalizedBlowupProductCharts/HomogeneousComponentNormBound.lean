import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IdealNormOnGenerators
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift

universe u

namespace TorusGaussPoint

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.toFun_pow {k K : Type u} [CommRing k] [Field K] [Algebra k K] (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (n : ℕ) :
    w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.liftNormEqOfAgreeOnHomogeneous : LiftNormEqOfAgreeOnHomogeneous.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hI w w' hw hw' hag hgen
  classical
  obtain ⟨Rc, R', hcw, hcw', hRcX, hRcZ, hle, hR'X, hR'Z⟩ := hgen
  obtain ⟨τ, hτw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_tiltPoint_liesOver_of_mem_boundaryTube yy.tiltData hstd.2.2.2.2.2.2.1 hstd.2.2.2.2.1 hw
  obtain ⟨τ', hτw'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_tiltPoint_liesOver_of_mem_boundaryTube yy.tiltData hstd.2.2.2.2.2.2.1 hstd.2.2.2.2.1 hw'
  obtain ⟨i, hRci⟩ := yy.prod.cover Rc hRcX hRcZ
  have hDC := yy.prod.tiltChart_mem i
  obtain ⟨-, hRbX, -⟩ := yy.tiltData.T.chRb _ hDC
  have hRbRc : (yy.prod.tiltChart i).Rb ≤ Rc := TiltSeminormPointsCoverOfMoveRefinement.le_of_mem_spec_commRing hRci
  have hR'i : R' ∈ spec (yy.prod.tiltChart i).Rb :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties kb).chart_mem yy.tiltData.T.Fb.var hRbX hR'X (hRbRc.trans hle)
  obtain ⟨z, ζ, hζ, hzζ, hres, hAz, hβ0, -, R₀, hR₀X, hc₀, hAR₀, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_lift_of_tiltPoint_liesOver yy w hw τ hτw i Rc hRci hcw hRcZ
  obtain ⟨z', ζ', hζ', hzζ', hres', hAz', hβ0', -, R₀', hR₀X', hc₀', hAR₀', -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_lift_of_tiltPoint_liesOver yy w' hw' τ' hτw' i R' hR'i hcw' hR'Z
  refine ⟨ζ, ζ', z, z', τ, τ', ⟨hζ, hzζ, hres, hτw⟩, ⟨hζ', hzζ', hres', hτw'⟩, ?_⟩
  obtain ⟨⟨hIdl, hInv, -⟩, -⟩ := hI
  obtain ⟨S, hSA, hShom, hS⟩ := hInv (yy.D.A i) (yy.D.chart i).1 (yy.prod.graded i).1 (yy.D.chart i).2
  obtain ⟨P0r, c, hc, hP0r, hP00⟩ := exists_evalVarsAlgHom_eq_localizingElem yy i
  have hRbw : (yy.prod.tiltChart i).Rb ≤ w.R := fun x hx => hcw.1 (hRbRc hx)
  have hRbw' : (yy.prod.tiltChart i).Rb ≤ w'.R := fun x hx => hcw'.1 (TiltSeminormPointsCoverOfMoveRefinement.le_of_mem_spec_commRing hR'i hx)
  have hRbτ : (yy.prod.tiltChart i).Rb ≤ τ.R := fun x hx => hτw.1 ▸ hRbw hx
  have hRbτ' : (yy.prod.tiltChart i).Rb ≤ τ'.R := fun x hx => hτw'.1 ▸ hRbw' hx
  have hmemA : ∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom yy.ib yy.prod.β (yy.prod.tiltChart i).Rb Q ∈ yy.D.A i := fun Q => by
    rw [yy.prod.A_eq i]; exact evalVarsAlgHom_mem_productChart _ _ _ _ Q
  have hval : ∀ Q, ζ.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom yy.ib yy.prod.β (yy.prod.tiltChart i).Rb Q) =
      w.v ((MvPolynomial.coeff 0 Q : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) := fun Q => by
    rw [hzζ.2, seminorm_evalVarsAlgHom_eq_coeff_zero Vp yy.ib yy.prod.β _ z.1 τ hres hRbτ (fun Q => hAz (hmemA Q)) hβ0 Q, hτw.2]
  have hval' : ∀ Q, ζ'.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom yy.ib yy.prod.β (yy.prod.tiltChart i).Rb Q) =
      w'.v ((MvPolynomial.coeff 0 Q : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) := fun Q => by
    rw [hzζ'.2, seminorm_evalVarsAlgHom_eq_coeff_zero Vp yy.ib yy.prod.β _ z'.1 τ' hres' hRbτ' (fun Q => hAz' (hmemA Q)) hβ0' Q, hτw'.2]
  have hw0 : w.v ((MvPolynomial.coeff 0 P0r : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) = 1 := by
    rw [hP00]; exact toFun_one_add_tiltUniformizer_mul_eq_one yy i w Rc hRci hcw hRcZ hc
  have hw0' : w'.v ((MvPolynomial.coeff 0 P0r : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) = 1 := by
    rw [hP00]; exact toFun_one_add_tiltUniformizer_mul_eq_one yy i w' R' hR'i hcw' hR'Z hc
  have hcoeffpow : ∀ n : ℕ, ((MvPolynomial.coeff 0 (P0r ^ n) : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) =
      ((MvPolynomial.coeff 0 P0r : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) ^ n := fun n => by
    have h : MvPolynomial.coeff 0 (P0r ^ n) = (MvPolynomial.coeff 0 P0r) ^ n :=
      map_pow MvPolynomial.constantCoeff P0r n
    rw [h, SubmonoidClass.coe_pow]
  have hhn : ∀ n : ℕ, ζ.v (yy.prod.hh i ^ n) = 1 := fun n => by
    rw [← hP0r, ← map_pow, hval, hcoeffpow, toFun_pow w (hRbw (MvPolynomial.coeff 0 P0r).2), hw0, one_pow]
  have hhn' : ∀ n : ℕ, ζ'.v (yy.prod.hh i ^ n) = 1 := fun n => by
    rw [← hP0r, ← map_pow, hval', hcoeffpow, toFun_pow w' (hRbw' (MvPolynomial.coeff 0 P0r).2), hw0', one_pow]
  have hh0 : yy.prod.hh i ≠ 0 := by
    intro h0
    rw [h0, ← map_zero (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom yy.ib yy.prod.β (yy.prod.tiltChart i).Rb)] at hP0r
    have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_injective yy.ib yy.prod.β yy.prod.indep _ hP0r
    rw [this] at hw0
    simp only [MvPolynomial.coeff_zero_apply, ZeroMemClass.coe_zero] at hw0
    rw [TorusGaussPoint.toFun_zero w] at hw0
    exact zero_ne_one hw0
  have hhA : yy.prod.hh i ∈ yy.D.A i := hP0r ▸ hmemA P0r
  have hhinvA : (yy.prod.hh i)⁻¹ ∈ yy.D.A i := by
    rw [yy.prod.A_eq i]; exact Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))
  have hsub : (⨆ l, yy.A.F.G.pc l ⊓ Subalgebra.toSubmodule (yy.D.A i)) ≤ ⨆ l, yy.A.F.G.pc l :=
    iSup_mono fun l => inf_le_left
  have hIn : ∀ x ∈ yy.D.A i, x ∈ ⨆ l, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.toGrading yy.A.F.G).pc l := fun x hx =>
    hsub ((yy.prod.graded i).1 (show x ∈ Subalgebra.toSubmodule (yy.D.A i) from hx))
  obtain ⟨mh, hmh⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_mem_piece_of_mul_eq_one (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.toGrading yy.A.F.G) (hIn _ hhA) (hIn _ hhinvA) (mul_inv_cancel₀ hh0)
  let ρ : (Fin (j + yy.tiltData.r) → ℤ) →+ (Fin yy.A.j → ℤ) :=
    AddMonoidHom.mk' (fun l b => l (Fin.cast yy.prod.j_eq b)) (fun _ _ => rfl)
  have hρ : Function.Injective ρ := by
    intro l l' h
    funext a
    have := congrFun h (Fin.cast yy.prod.j_eq.symm a)
    simpa [ρ] using this
  have hib : ∀ l f, f ∈ yy.tiltData.T.Fb.G.pc l → yy.ib f ∈ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.toGrading yy.A.F.G).pc (ρ l) :=
    fun l f hf => yy.prod.G_eq l f hf
  choose wβ hwβ using yy.prod.β_wt
  have key : ∀ s ∈ S, ζ.v s = ζ'.v s := by
    intro s hs
    obtain ⟨ms, hms⟩ := hShom s hs
    have hsA := hSA hs
    obtain ⟨n, Q, hQ⟩ := exists_mul_pow_eq_evalVarsAlgHom_of_mem_productChart yy.ib yy.prod.β _ _ hh0 P0r hP0r (by rw [← yy.prod.A_eq i]; exact hsA)
    have hpowA : yy.prod.hh i ^ n ∈ yy.D.A i := pow_mem hhA n
    have e1 : ζ.v s = w.v ((MvPolynomial.coeff 0 Q : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) := by
      have := ζ.mul s (hzζ.1 ▸ hAz hsA) _ (hzζ.1 ▸ hAz hpowA)
      rw [hQ, hval, hhn n, mul_one] at this; exact this.symm
    have e2 : ζ'.v s = w'.v ((MvPolynomial.coeff 0 Q : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) := by
      have := ζ'.mul s (hzζ'.1 ▸ hAz' hsA) _ (hzζ'.1 ▸ hAz' hpowA)
      rw [hQ, hval', hhn' n, mul_one] at this; exact this.symm
    set m : Fin (j + yy.tiltData.r) → ℤ := fun a => (ms + n • mh) (Fin.cast yy.prod.j_eq.symm a) with hm
    have hρm : ρ m = ms + n • mh := by
      funext b; simp [ρ, m]
    have hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars yy.ib yy.prod.β (MvPolynomial.map (yy.prod.tiltChart i).Rb.val.toRingHom Q) ∈
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.toGrading yy.A.F.G).pc (ρ m) := by
      rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_apply, ← hQ, hρm]
      exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.toGrading yy.A.F.G).mul _ _ _ _ hms (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.pow_mem_piece (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.toGrading yy.A.F.G) hmh n)
    have hQ0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.coeff_zero_mem_piece_of_evalVars_mem_piece yy.tiltData.T.Fb.G (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.toGrading yy.A.F.G) ρ hρ yy.ib hib yy.prod.β wβ hwβ
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars_injective yy.ib yy.prod.β yy.prod.indep) _ m hP
    rw [MvPolynomial.coeff_map] at hQ0
    rw [e1, e2]
    exact ((hag m _ hQ0).2).symm
  have hR₀i : R₀ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i) := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties kb).chart_mem yy.A.F.var (yy.D.chart i).2 hR₀X hAR₀
  have hR₀i' : R₀' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i) :=
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties kb).chart_mem yy.A.F.var (yy.D.chart i).2 hR₀X' hAR₀'
  exact le_antisymm
    (idealNorm_le_of_toFun_le_on_generators yy.A.F.var hIdl (yy.D.chart i).1 (yy.D.chart i).2 hS hSA hR₀i hc₀ hR₀i' hc₀'
      (fun s hs => (key s hs).le))
    (idealNorm_le_of_toFun_le_on_generators yy.A.F.var hIdl (yy.D.chart i).1 (yy.D.chart i).2 hS hSA hR₀i' hc₀' hR₀i hc₀
      (fun s hs => (key s hs).ge))

end TorusGaussPoint

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.homogeneousComponentNormLe : BallRepresentatives.HomogeneousComponentNormLe.{u} := BallRepresentatives.homogeneousComponentNormLe_of_existsTorusGaussPoint TorusGaussPoint.existsTorusGaussPoint TorusGaussPoint.liftNormEqOfAgreeOnHomogeneous

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
