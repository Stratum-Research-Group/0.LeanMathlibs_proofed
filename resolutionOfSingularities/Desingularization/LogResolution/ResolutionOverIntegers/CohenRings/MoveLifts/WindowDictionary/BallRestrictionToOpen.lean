import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ConnectedBoundaryWindowConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltPointChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryIdealNormPositivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
namespace BallChartLift
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ spanIn R S) (hu : IsUnitIn R x) :
    (1 : K) ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨x⁻¹, hu.2.2⟩ : R) hx
  rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hu.2.1] at this

theorem mem_of_mem_coherentIdeal_of_chartCover {V : PointSpace k K} {J : IdealSheaf k K}
    (hV : ∀ R ∈ V, ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V)
    (hJ : IsCoherentIdeal V J) {R : Subalgebra k K} (hR : R ∈ V) {f : K} (hf : f ∈ J R) : f ∈ R := by
  obtain ⟨A, hA, hRA, hAV⟩ := hV R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  rw [hS R hRA] at hf
  exact (Submodule.span_le (p := Subalgebra.toSubmodule (⊥ : Subalgebra R K))).2
    (fun x hx => ⟨⟨x, le_of_mem_spec hRA (hSA hx)⟩, rfl⟩) hf |>.elim fun r hr => hr ▸ r.2

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_isChartLift_of_isCenter_of_monomial_lt_one (hX : ChartPointExtendsAlongChartMap.{u}) (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) {π : IdealSheaf k K} {U : PointSpace k K}
    (c : ZariskiChart p π U) (P : UntiltPoint V k K t) (R₀ : Subalgebra k K) (hc : IsCenter P R₀) (hc₀ : R₀ ∈ spec c.A)
    (hpos : 0 < P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) (hlt : P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K) < 1) :
    ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c (AlgHom.id k K) P j τ := by
  set ι := AlgHom.id k K
  have hA : ∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1 := fun a ha =>
    ⟨hc.1 (le_of_mem_spec hc₀ ha), (hc.2 a (le_of_mem_spec hc₀ ha)).1⟩
  obtain ⟨hN1, hdom, -, -, hN0, hN6, hN7⟩ := hCy P.ξ P.dist
  have hinj : Function.Injective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) := IsFractionRing.injective _ _
  let ψ : c.A →+* P.R :=
    RingHom.codRestrict ((ι : K →+* K).comp c.A.val.toRingHom) P.R (fun a => (hA a a.2).1)
  let g : c.A →+* UntiltField V P.ξ := (P.η : P.R →+* UntiltField V P.ξ).comp ψ
  have hv : ∀ a : c.A, (untiltFieldNorm V P.ξ (g a) : ℝ) = P.seminorm (ι ((a : c.A) : K)) := by
    intro a
    unfold UntiltPoint.seminorm
    rw [dif_pos (hA _ a.2).1]
    rfl
  have hrange : ∀ a, g a ∈ (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).range := by
    intro a
    have h1 : (untiltFieldNorm V P.ξ (g a) : ℝ) ≤ 1 := by rw [hv]; exact (hA _ a.2).2
    obtain ⟨x, hx⟩ := (hN7 (g a)).1 (by exact_mod_cast h1)
    exact ⟨x, hx⟩
  let e := RingEquiv.ofBijective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let g₀ : c.A →+* UntiltRing V P.ξ := e.symm.toRingHom.comp (g.codRestrict _ hrange)
  have hg₀ : ∀ a, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (g₀ a) = g a := by
    intro a
    have h2 := congrArg Subtype.val (e.apply_symm_apply ⟨g a, hrange a⟩)
    change ((e (g₀ a) : (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).range) : UntiltField V P.ξ) = g a
    exact h2
  set mA : c.A := ∏ i, c.xA i ^ c.C.α i
  set mm : c.S := ∏ i, c.C.coord i ^ c.C.α i
  have hgm : (untiltFieldNorm V P.ξ (g mA) : ℝ) = P.seminorm ((mA : c.A) : K) := hv mA
  change 0 < P.seminorm ((mA : c.A) : K) at hpos
  change P.seminorm ((mA : c.A) : K) < 1 at hlt
  have hgm0 : g mA ≠ 0 := by
    intro h0
    rw [h0, (hN0 0).2 rfl] at hgm
    push_cast at hgm
    linarith
  have hlt₀ : untiltRingNorm V P.ξ (g₀ mA) < 1 := by
    rw [← hN6, hg₀]
    have : (untiltFieldNorm V P.ξ (g mA) : ℝ) < 1 := by rw [hgm]; linarith
    exact_mod_cast this
  obtain ⟨η, hηg⟩ := hX p π U c O V hAC hCy P.ξ P.dist g₀ hlt₀
  have hFF : η (c.C.definingEquation p) = 0 := by
    rw [hηg 0 (c.C.definingEquation p) (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl), map_zero]
  have hmm : η mm = g₀ mA := hηg mA mm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm
  have hti : ∀ i ∈ c.C.xs, η (c.C.coord i) ≠ 0 := by
    intro i hi h0
    apply hgm0
    have hti' : η (c.C.coord i) = g₀ (c.xA i) := hηg (c.xA i) (c.C.coord i) (c.hx i).symm
    have hg0 : g (c.xA i) = 0 := by rw [← hg₀, ← hti', h0, map_zero]
    simp only [mA, map_prod, map_pow]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hg0]; exact zero_pow (by have := c.C.α_pos i hi; omega))
  have hlt' : untiltRingNorm V P.ξ (η mm) < 1 := by rw [hmm]; exact hlt₀
  obtain ⟨j, τ, hlift, hmk, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V c.n c.S hAC c.C P.ξ η P.dist hFF hti hlt'
  refine ⟨j, τ, hA, hlift, fun a s hs => ⟨(hA _ a.2).1, ?_⟩⟩
  rw [hmk s, hηg a s hs, hg₀]
  rfl

end

set_option maxHeartbeats 800000 in
theorem exists_zariskiChart_isChartLift_of_mem_boundaryPoints {k : Type u} [CommRing k] [IsLocalRing k] (hM : ModelProperties k) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension k)
    (hX : ChartPointExtendsAlongChartMap.{u}) {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mt : ℕ}
    {s : Fin e → k} {t : Fin mt → k} {φ : k →+* k} (hB : FrobeniusLiftBase k p κ red s t φ)
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {Vp : PerfectCompleteValuation p O} {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} (hFp : F.p = p) (hsc : BoundaryContainsParameters F t)
    (hpinv : ∀ R ∈ F.X, IsPrincipalAt F.π R) (hCy : UntiltFieldIsValued Vp) (hAC : MonicPolynomialsHaveRoots Vp)
    (hWm : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) (hsnc : ∀ R ∈ V, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R)
    (P : UntiltPoint Vp k K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V) :
    ∃ (c : ZariskiChart p (pullback F.X F.π) V) (jj : c.S →+* WittVector p O) (τ : Fin c.n → O),
      IsChartLift c (AlgHom.id k K) P jj τ := by
  obtain ⟨⟨hPX, hP1, ⟨R₀, hR₀V, hc⟩, hlt⟩, -⟩ := hP
  have hvar := hM.var hWm
  have hR₀W : R₀ ∈ W := hVW.1 hR₀V
  let w := UntiltPointSubalgebra.toLocalSeminorm hCy P
  have hv1 : P.seminorm 1 = 1 := w.one
  have hmemR : ∀ R ∈ F.X, ∀ f ∈ F.π R, f ∈ R := fun R hR f hf => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.idealSheaf_subset F.inv F.idl hR hf
  have h1 : (1 : K) ∉ pullback F.X F.π R₀ := by
    intro h1
    obtain ⟨hX, hπ⟩ := (hvar.2.2.2.2.2 R₀).1 ⟨hR₀W, h1⟩
    have hbdd : BddAbove {t | ∃ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ F.π R, t = P.seminorm f} :=
      ⟨1, by rintro t ⟨R, hR, hcR, f, hf, rfl⟩; exact (hcR.2 f (hmemR R hR f hf)).1⟩
    have := le_csSup hbdd ⟨R₀, hX, hc, 1, hπ, rfl⟩
    change P.seminorm 1 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P at this
    linarith
  obtain ⟨c₀, hc₀, -⟩ := hZ p κ red e mt s t φ hB K j ⟨F, hFp, hsc, hpinv⟩ W V R₀ hWm hVW hR₀V (hsnc R₀ hR₀V) h1
  set m : K := ((∏ i, c₀.xA i ^ c₀.C.α i : c₀.A) : K) with hm
  have hpi : pullback F.X F.π R₀ = spanIn R₀ {m} := c₀.pi R₀ hc₀
  have hmR : m ∈ R₀ := le_of_mem_spec hc₀ (Subtype.property _)
  have hmπ : m ∈ pullback F.X F.π R₀ := by rw [hpi]; exact Submodule.subset_span rfl
  have hlt1 : P.seminorm m < 1 := (hc.2 m hmR).2.2 fun hu => h1 (one_mem_spanIn_of_isUnitIn hmπ hu)
  have hIW : IsCoherentIdeal W (pullback F.X F.π) := hvar.2.2.2.1.1
  have hIV : IsCoherentIdeal V (pullback F.X F.π) := fun A hA hAV => hIW A hA (hAV.trans hVW.1)
  have hCo : IsCosupportedIn V (pullback F.X F.π) (pullback F.X F.π) := by
    intro R hR f hf
    exact ⟨mem_of_mem_coherentIdeal_of_chartCover hVW.2 hIV hR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hwV : w ∈ F.tube V := ⟨hPX, hP1, R₀, hR₀V, hc⟩
  have hwX : w ∈ F.tube F.X := by rw [← hvar.2.2.2.2.1]; exact ⟨hPX, hP1, R₀, hR₀W, hc⟩
  have hpos0 := hM.pos hWm hVW hIV hCo hwV
  have hpos : 0 < P.seminorm m := by
    rcases (w.nonneg m).lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨R', -, huniq⟩ := hM.centre hWm hwX
    have hle : idealNorm V (pullback F.X F.π) w ≤ 0 := by
      refine csSup_le ⟨w.v 0, R₀, hR₀V, hc, 0, zero_mem _, rfl⟩ ?_
      rintro t ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
      have e : R₁ = R₀ := (huniq R₁ ⟨hVW.1 hR₁, hc₁⟩).trans (huniq R₀ ⟨hR₀W, hc⟩).symm
      subst e
      rw [hpi] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      rw [show r • m = (r : K) * m from rfl, w.mul _ (hc.1 r.2) _ (hc.1 hmR), ← h, mul_zero]
    linarith
  obtain ⟨jj, τ, hl⟩ := exists_isChartLift_of_isCenter_of_monomial_lt_one hX hAC hCy c₀ P R₀ hc hc₀ hpos hlt1
  exact ⟨c₀, jj, τ, hl⟩

end BallChartLift

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift in
theorem ballRestrictsToOpenOfBase_of_existsLiftNear {k : Type u} [CommRing k] [IsLocalRing k] (hR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hM : ModelProperties k)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension k) (hX : ChartPointExtendsAlongChartMap.{u}) (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : k →+* κ) {e mt : ℕ} (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k) : BallRestrictsToOpenOfBase k p κ red s t φ := by
  intro hB K _ _ _ j F O _ _ _ Vp hFp hsc hpinv _ hCy _ W V V' hAC hWm hVW hV'V hsnc P hP Q r strict hr hQ
  obtain ⟨c, jP, τP, hlP⟩ := exists_zariskiChart_isChartLift_of_mem_boundaryPoints hM hZ hX hB hFp hsc hpinv hCy hAC hWm ⟨hV'V.1.trans hVW.1, hV'V.2⟩ hsnc P hP
  let cV : ZariskiChart p (pullback F.X F.π) V := { c with sub := c.sub.trans hV'V.1 }
  have hS : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V := fun R hR R' hR' O' hO d1 d2 =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.modelsSeparated k K j F W hWm R (hVW.1 hR) R' (hVW.1 hR') O' hO d1 d2
  obtain ⟨jQ, τQ, hlQ, hnear, hd⟩ := hR K K p O Vp hAC hCy (pullback F.X F.π) V hS (AlgHom.id k K) cV
    P Q jP τP r strict hlP hr.le (fun _ => hr) hQ
  exact ⟨c, jP, jQ, τP, τQ, hlP, hlQ, hnear, hd⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
