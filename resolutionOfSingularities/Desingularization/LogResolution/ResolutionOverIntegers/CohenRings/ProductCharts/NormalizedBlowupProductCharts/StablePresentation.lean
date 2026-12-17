import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TranslationToPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LeftInverseSum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CoherentIdealSpan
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

open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace BallRepresentatives.RestrictedVariables

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.exists_stablePresentation_translatingVars : ExistsStablePresentationTranslatingVars.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hSt R'' hR''
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  obtain ⟨mA, mB, hM, hchA, -⟩ := yy.chain
  have hmA : mA ∈ yy.A.c.M := by rw [hM]; exact List.mem_cons_self
  obtain ⟨iF, hiF⟩ := mA.cover R'' hR''
  have hqAt : mA.p iF ∈ mA.presentationsAt R'' := ⟨iF, rfl, R'', hiF, le_rfl, fun _ h => h⟩
  obtain ⟨i, ⟨R0, hR0, hdom⟩, hmix⟩ := hchA R'' (mA.p iF) hqAt
  have hR''i : R'' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i) := by
    have := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties.eq_of_dominates_of_mem hB yy.A.F.var hR'' ((yy.D.chart i).2 hR0)
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties.isLocalSubalgebra_of_mem hB yy.A.F.var hR'') ⟨le_rfl, fun _ h => h⟩ hdom
    rw [this]; exact hR0
  have hqE : (mA.p iF).PreservesSubalgebra R'' := by
    have hA' := (mA.chart iF).2.2.1.2.1
    obtain ⟨P, hP, hRP⟩ := hiF
    rw [hRP]; exact preservesSubalgebra_localizationAt hP _ hA'
  have hqSt : ∀ f ∈ I' R'', Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'')) ((mA.p iF).τ f) :=
    fun f hf => hSt.2 mA hmA R'' hR'' _ hqAt f hf
  have hBR : ∀ y ∈ (yy.prod.tiltChart i).Rb, yy.ib y ∈ R'' := by
    intro y hy
    refine le_of_mem_spec hR''i ?_
    rw [yy.prod.A_eq i]
    unfold productChart
    exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨y, hy, rfl⟩))
  obtain ⟨eφ, hE, σc, xb, G, hιb, hXc, hθc, hω1, hGu, hωG⟩ := yy.prod.coord i
  obtain ⟨-, -, e, hτX, hτθ, hτω⟩ := hmix
  let idx : Fin yy.prod.N1 → Fin (yy.D.CA i).e := fun b =>
    Fin.cast ((yy.D.dimN i).2.2.1).symm (Fin.cast hE.symm (Fin.natAdd eφ b))
  let v : Fin yy.prod.N1 → Fin (mA.p iF).N := fun b => e (Sum.inr (idx b))
  have hv : Function.Injective v := by
    intro a b h
    have h1 := e.injective h
    simp only [Sum.inr.injEq, idx, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd] at h1
    exact Fin.ext (by omega)
  let S : Set (Fin (mA.p iF).N) := Set.range v
  let φ : yy.A.K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (Fin (mA.p iF).N) yy.A.K := (restrictVarsAlgHom S).comp (mA.p iF).τ
  have hφ : ∀ f, φ f = restrictVarsAlgHom (k := (⊥ : Subfield kb)) S ((mA.p iF).τ f) := fun f => rfl
  have hφ0 : ∀ f, constantCoeff (φ f) = f := fun f => by rw [hφ, constantCoeff_restrictVarsAlgHom, (mA.p iF).id0]
  have hnot1 : ∀ a, e (Sum.inl a) ∉ S := by
    rintro a ⟨b, hb⟩
    have := e.injective hb
    simp at this
  have hnot2 : ∀ e' : Fin eφ,
      e (Sum.inr (Fin.cast ((yy.D.dimN i).2.2.1).symm (Fin.cast hE.symm (Fin.castAdd yy.prod.N1 e')))) ∉ S := by
    rintro e' ⟨b, hb⟩
    have h1 := e.injective hb
    simp only [Sum.inr.injEq, idx, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd] at h1
    omega
  have hfix : ∀ l, φ (yy.ib (xb l)) = C (yy.ib (xb l)) := by
    intro l
    obtain ⟨s, rfl⟩ := σc.surjective l
    rcases s with a | m | e'
    · rw [hXc a, ← (yy.D.X_eq i).1, hφ, hτX, restrictVarsAlgHom_C]
    · rw [hθc m, hφ, hτθ, map_add, map_mul, restrictVarsAlgHom_C, restrictVarsAlgHom_C, restrictVarsAlgHom_X_of_not_mem (hnot1 _), mul_zero, add_zero]
    · rw [hω1 e', hφ, hτω, map_add, restrictVarsAlgHom_C, restrictVarsAlgHom_X_of_not_mem (hnot2 e'), add_zero]
  let ψ : (yy.prod.tiltChart i).Rb →+* yy.A.K := yy.ib.toRingHom.comp (yy.prod.tiltChart i).Rb.val.toRingHom
  have hψ : ∀ y, ψ y = yy.ib (y : yy.tiltData.Kb) := fun y => rfl
  let gK : Matrix (Fin yy.prod.N1) (Fin yy.prod.N1) yy.A.K := ψ.mapMatrix G
  let giK : Matrix (Fin yy.prod.N1) (Fin yy.prod.N1) yy.A.K := ψ.mapMatrix G⁻¹
  have hGinv : ∀ b b', ∑ c, giK b c * gK c b' = if b = b' then 1 else 0 := by
    intro b b'
    have h1 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGu
    have h2 := congrArg (fun M => ψ (M b b')) h1
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at h2
    simp only [giK, gK, RingHom.mapMatrix_apply, Matrix.map_apply, h2]
    split_ifs <;> simp
  have hfixKb : ∀ x, φ (yy.ib x) = C (yy.ib x) := by
    obtain ⟨ψ', h0, h1, h2⟩ := ProductChartLift.exists_translation_to_mvPowerSeries yy.ib yy.prod.β yy.prod.indep yy.prod.gen
      (fun b => ∑ l, C (giK b l) * X (v l)) (fun b => by simp)
    have e0 : (φ : yy.A.K →+* _) = ψ' := ringHomToPowerSeriesUniqueOnPBasis kb yy.A.K (yy.D.CA i) (yy.D.sep i).1 _ _ hφ0 h0 (by
      rintro (a | m | c)
      · show φ ((yy.D.CA i).X a) = ψ' ((yy.D.CA i).X a)
        rw [(yy.D.X_eq i).1, ← hXc a, hfix, h1]
      · show φ ((yy.D.CA i).θ m) = ψ' ((yy.D.CA i).θ m)
        have := hθc (Fin.cast (yy.D.dimN i).1 m)
        rw [show m = Fin.cast ((yy.D.dimN i).1).symm (Fin.cast (yy.D.dimN i).1 m) from rfl, ← this, hfix, h1]
      · show φ ((yy.D.CA i).ω c) = ψ' ((yy.D.CA i).ω c)
        obtain ⟨c', rfl⟩ : ∃ c', c = Fin.cast ((yy.D.dimN i).2.2.1).symm (Fin.cast hE.symm c') :=
          ⟨Fin.cast hE (Fin.cast (yy.D.dimN i).2.2.1 c), rfl⟩
        induction c' using Fin.addCases with
        | left e' => rw [← hω1 e', hfix, h1]
        | right c =>
          have h3 : φ ((yy.D.CA i).ω (idx c)) = C ((yy.D.CA i).ω (idx c)) + X (v c) := by
            rw [hφ, hτω, map_add, restrictVarsAlgHom_C, restrictVarsAlgHom_X_of_mem (show v c ∈ S from ⟨c, rfl⟩)]
          refine h3.trans ?_
          simp only [idx]
          rw [hωG c, map_sum, map_sum]
          simp only [map_mul, h1, h2, mul_add, Finset.sum_add_distrib]
          congr 1
          have hmul : giK * gK = 1 := Matrix.ext fun b b' => by rw [Matrix.mul_apply, hGinv, Matrix.one_apply]
          have hmul' := mul_eq_one_comm.1 hmul
          exact eq_sum_of_leftInverse_of_sum_mul_eq giK gK (fun b b' => by rw [← Matrix.mul_apply, hmul', Matrix.one_apply]) (fun l => X (v l))
            _ (fun _ => rfl) c)
    exact fun x => (RingHom.congr_fun e0 _).trans (h1 x)
  have hωφ : ∀ c, ∑ b', C (gK c b') * (φ (yy.prod.β b') - C (yy.prod.β b')) = X (v c) := by
    intro c
    have h2 : φ ((yy.D.CA i).ω (idx c)) = C ((yy.D.CA i).ω (idx c)) + X (v c) := by
      rw [hφ, hτω, map_add, restrictVarsAlgHom_C, restrictVarsAlgHom_X_of_mem (show v c ∈ S from ⟨c, rfl⟩)]
    have h1 := hωG c
    simp only [idx] at h2
    rw [h1, map_sum, map_sum] at h2
    simp only [map_mul, hfixKb] at h2
    simp only [gK, RingHom.mapMatrix_apply, Matrix.map_apply, hψ, mul_sub, Finset.sum_sub_distrib]
    rw [h2]
    simp
  have hβφ : ∀ b, φ (yy.prod.β b) = C (yy.prod.β b) + ∑ l, C (giK b l) * X (v l) := fun b =>
    sub_eq_iff_eq_add'.1 (eq_sum_of_leftInverse_of_sum_mul_eq gK giK hGinv (fun b' => φ (yy.prod.β b') - C (yy.prod.β b'))
      (fun c => X (v c)) hωφ b)
  obtain ⟨u, hu⟩ := Matrix.isUnit_nonsing_inv_det G hGu
  have hdet : giK.det = ψ (u : (yy.prod.tiltChart i).Rb) := by rw [hu]; exact (RingHom.map_det ψ G⁻¹).symm
  have huR : ψ (u : (yy.prod.tiltChart i).Rb) ∈ R'' := hBR _ (u : (yy.prod.tiltChart i).Rb).2
  have huR' : ψ ((u⁻¹ : (yy.prod.tiltChart i).Rbˣ) : (yy.prod.tiltChart i).Rb) ∈ R'' := hBR _ (u⁻¹ : (yy.prod.tiltChart i).Rbˣ).1.2
  have huu : ψ (u : (yy.prod.tiltChart i).Rb) * ψ ((u⁻¹ : (yy.prod.tiltChart i).Rbˣ) : (yy.prod.tiltChart i).Rb) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hu0 : ψ (u : (yy.prod.tiltChart i).Rb) ≠ 0 := left_ne_zero_of_mul_eq_one huu
  refine ⟨i, ⟨(mA.p iF).N, φ, hφ0, 0, (mA.p iF).ε, by rw [map_zero, map_zero]⟩, v, giK, hR''i, hv, hfixKb,
    hβφ, fun b l => ⟨hBR _ (G⁻¹ b l).2, ⟨(G⁻¹ b l : yy.tiltData.Kb), rfl⟩⟩, ?_, ?_, ?_⟩
  · rw [hdet]
    refine ⟨huR, hu0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right huu]; exact huR'
  · intro f hf d
    exact hasCoeffsIn_restrictVarsAlgHom (k := (⊥ : Subfield kb)) S R''.zero_mem (hqE f hf) d
  · intro f hf
    exact hasCoeffsIn_restrictVarsAlgHom (k := (⊥ : Subfield kb)) S (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.zero_mem_integralClosureIdeal _ _) (hqSt f hf)

end BallRepresentatives.RestrictedVariables

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
