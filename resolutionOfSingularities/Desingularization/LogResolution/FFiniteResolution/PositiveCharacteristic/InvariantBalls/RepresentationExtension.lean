import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UniversalAmbientField
import Desingularization.LogResolution.ThickLocalUniformization.SharpFamilyRepresentation
open scoped NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.Evaluations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
universe u

section
variable {K Ω : Type u} [Field K] [NormedField Ω] [IsUltrametricDist Ω] {P : K →+* Ω} {σ : Type} {b : σ → Ω}

theorem isEvaluation_of_approximants (hg : Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.IsGaussPoint P b) {F : MvPowerSeries σ K} {z : Ω} (hF : ∃ t, CoeffsBoundedBy P F t)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ N Q : MvPolynomial σ K, Q.coeff 0 = 1 ∧ CoeffsBoundedBy P (Q : MvPowerSeries σ K) 1 ∧
      CoeffsBoundedBy P (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) ε)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ N Q : MvPolynomial σ K, Q.coeff 0 = 1 ∧
      CoeffsBoundedBy P (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) ε ∧ ‖z * evalHom P b Q - evalHom P b N‖ ≤ ε) :
    HasValueAt P b F z := by
  refine ⟨hF, fun ε hε => ?_⟩
  obtain ⟨N', Q', h1', h3', h4'⟩ := hw ε hε
  obtain ⟨t, ht⟩ := CoeffsBoundedBy.exists_coe_mvPolynomial (P := P) Q'
  have ht0 : 0 ≤ t := ht.nonneg
  have hM : (0 : ℝ) < t + 1 := by linarith
  obtain ⟨N, Q, h1, h2, h3⟩ := hs (ε / (t + 1)) (div_pos hε hM)
  refine ⟨N, Q, h1, h2, h3.mono (div_le_self hε.le (by linarith)), ?_⟩
  have hB : CoeffsBoundedBy P ((Q * N' - N * Q' : MvPolynomial σ K) : MvPowerSeries σ K) ε := by
    have e : ((Q * N' - N * Q' : MvPolynomial σ K) : MvPowerSeries σ K) =
        (Q' : MvPowerSeries σ K) * (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) -
        (Q : MvPowerSeries σ K) * (F * (Q' : MvPowerSeries σ K) - (N' : MvPowerSeries σ K)) := by
      rw [show ((Q * N' - N * Q' : MvPolynomial σ K) : MvPowerSeries σ K) = ((Q * N' : MvPolynomial σ K) : MvPowerSeries σ K) -
          ((N * Q' : MvPolynomial σ K) : MvPowerSeries σ K) from
          map_sub (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial σ K →+* MvPowerSeries σ K) (Q * N') (N * Q'),
        MvPolynomial.coe_mul, MvPolynomial.coe_mul]; ring
    rw [e]
    refine CoeffsBoundedBy.sub ((ht.mul h3).mono ?_) (h2.mul_of_coeffsBoundedBy_one_left h3')
    rw [mul_div_assoc', div_le_iff₀ hM]; nlinarith
  have hev := norm_evalHom_le_of_coeffsBoundedBy hg.1 hB
  have hq := norm_evalHom_le_of_coeffsBoundedBy hg.1 h2
  have hQ'1 := hg.one_le_norm_evalHom_of_coeff_zero_eq_one h1'
  have key : (z * evalHom P b Q - evalHom P b N) * evalHom P b Q' =
      evalHom P b Q * (z * evalHom P b Q' - evalHom P b N') + evalHom P b (Q * N' - N * Q') := by
    rw [map_sub, map_mul, map_mul]; ring
  have h5 : ‖(z * evalHom P b Q - evalHom P b N) * evalHom P b Q'‖ ≤ ε := by
    rw [key]; exact Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.norm_add_le_of_le (by simpa using norm_mul_le_mul_of_le hq h4') hev
  rw [norm_mul] at h5
  have := le_mul_of_one_le_right (norm_nonneg (z * evalHom P b Q - evalHom P b N)) hQ'1
  linarith

theorem isEvaluation_div (hg : Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.IsGaussPoint P b) {F Fx Fy : MvPowerSeries σ K} {zx zy z : Ω} {y : K} (hx : HasValueAt P b Fx zx)
    (hy : HasValueAt P b Fy zy) (hy0 : P y ≠ 0) (hcc : constantCoeff Fy = y) (hn : ‖zy‖ = ‖P y‖) (hF : F * Fy = Fx)
    (hz : z * zy = zx) : HasValueAt P b F z := by
  have hyK : y ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  have hG1 : CoeffsBoundedBy P (C (y⁻¹) * Fy) 1 := by
    have := (CoeffsBoundedBy.of_norm_C_le (σ := σ) (P := P) (y⁻¹) le_rfl).mul (hy.coeffsBoundedBy_norm hg)
    have e1 : ‖P (y⁻¹)‖ * ‖P y‖ = 1 := by rw [map_inv₀ P y, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
    rwa [hn, e1] at this
  have hGc : constantCoeff (C (y⁻¹) * Fy) = 1 := by
    rw [map_mul, constantCoeff_C, hcc, inv_mul_cancel₀ hyK]
  have hFG : F * (C (y⁻¹) * Fy) = C (y⁻¹) * Fx := by rw [← hF]; ring
  have hH : HasValueAt P b (C (y⁻¹) * Fx) (P (y⁻¹) * zx) := (HasValueAt.hasValueAt_C (P := P) (b := b) (y⁻¹)).mul hg.1 hx
  refine hasValueAt_of_approx_quotients hg.1 ⟨_, CoeffsBoundedBy.of_mul_of_constantCoeff_eq_one hG1 hGc (by rw [hFG]; exact hH.coeffsBoundedBy_norm hg)⟩ fun ε hε =>
    ⟨C (y⁻¹) * Fy, C (y⁻¹) * Fx, P (y⁻¹) * zy, P (y⁻¹) * zx, (HasValueAt.hasValueAt_C (P := P) (b := b) (y⁻¹)).mul hg.1 hy, hH, hG1, hGc,
      by rw [hFG, sub_self]; exact CoeffsBoundedBy.zero hε.le, ?_⟩
  rw [← hz, show z * (P (y⁻¹) * zy) - P (y⁻¹) * (z * zy) = 0 by ring, norm_zero]; exact hε.le

theorem isEvaluation_map {K' : Type u} [Field K'] (i : K →+* K') {P' : K' →+* Ω} (hPi : ∀ f, P' (i f) = P f)
    {F : MvPowerSeries σ K} {z : Ω} (h : HasValueAt P b F z) : HasValueAt P' b (MvPowerSeries.map i F) z := by
  have hB : ∀ {G : MvPowerSeries σ K} {t : ℝ}, CoeffsBoundedBy P G t → CoeffsBoundedBy P' (MvPowerSeries.map i G) t := fun hG d => by
    rw [coeff_map, hPi]; exact hG d
  have hc : ∀ Q : MvPolynomial σ K, ((MvPolynomial.map i Q : MvPolynomial σ K') : MvPowerSeries σ K') =
      MvPowerSeries.map i (Q : MvPowerSeries σ K) := fun Q => by
    ext d; rw [MvPolynomial.coeff_coe, coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  have hPc : P'.comp i = P := RingHom.ext fun f => hPi f
  have he : ∀ Q : MvPolynomial σ K, evalHom P' b (MvPolynomial.map i Q) = evalHom P b Q := fun Q => by
    simp only [evalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, hPc]
  refine ⟨h.1.imp fun t ht => hB ht, fun ε hε => ?_⟩
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  refine ⟨MvPolynomial.map i N, MvPolynomial.map i Q, by rw [MvPolynomial.coeff_map, h1, map_one],
    by rw [hc]; exact hB h2, ?_, by rw [he, he]; exact h4⟩
  rw [hc, hc, ← map_mul, ← map_sub]; exact hB h3
end

section
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : SeminormPoint k K} {P : K →ₐ[k] Ω} {R₀ S : Subalgebra k K} {p : LocalPresentation k K}

theorem isEvaluation_of_isFamily (hP : IsIsometricEmbedding η P) (hc : η.HasCenterOn R₀) (hF : IsFamily η R₀ S p) {b : Fin p.N → Ω}
    (hg : Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.IsGaussPoint (P : K →+* Ω) b) {g : Ω ≃+* Ω} (hgi : ∀ f, ‖g (P f)‖ = ‖P f‖) (h : ApproxRepresents η P b p.τ g) (f : K) :
    HasValueAt (P : K →+* Ω) b (p.τ f) (g (P f)) := by
  obtain ⟨hS, -, ⟨t, -, ht, hrat, -⟩, -⟩ := hF.car
  have ht1 : ‖P t‖ < 1 := by rw [hP.2]; exact ((hc.2 t ht.1).2).2 ht.2
  have hweak : ∀ f, ∀ ε : ℝ, 0 < ε → ∃ N Q : MvPolynomial (Fin p.N) K, Q.coeff 0 = 1 ∧
      CoeffsBoundedBy (P : K →+* Ω) (p.τ f * (Q : MvPowerSeries (Fin p.N) K) - (N : MvPowerSeries (Fin p.N) K)) ε ∧
      ‖g (P f) * evalHom (P : K →+* Ω) b Q - evalHom (P : K →+* Ω) b N‖ ≤ ε := fun f ε hε => by
    obtain ⟨N, Q, h1, h3, h4⟩ := h f ε hε
    exact ⟨N, Q, h1, fun d => by have := h3 d; rwa [← hP.2] at this, h4⟩
  have key : ∀ f ∈ S, HasValueAt (P : K →+* Ω) b (p.τ f) (g (P f)) := fun f hf =>
    isEvaluation_of_approximants hg ⟨_, (isBoundedConstantCoeffSection_expansion hP hF).bounded_apply f⟩ (fun ε hε => by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ht1
      obtain ⟨h, Q, G, h1, -, h3, h4, h5⟩ := hrat f hf n
      refine ⟨Q, h, ?_, coeffsBoundedBy_one_of_hasCoeffsIn hP hc hS fun d => by rw [MvPolynomial.coeff_coe]; exact h1 d, ?_⟩
      · have e : constantCoeff (h : MvPowerSeries (Fin p.N) K) = 1 := by rw [constantCoeff_coe_mvPolynomial, h3]
        rwa [constantCoeff_coe_mvPolynomial] at e
      · rw [mul_comm, h5]
        exact (CoeffsBoundedBy.of_norm_C_le _ (by rw [map_pow, norm_pow]; exact hn.le)).mul_of_coeffsBoundedBy_one_right (coeffsBoundedBy_one_of_hasCoeffsIn hP hc hS h4)) (hweak f)
  obtain ⟨x, hx, y, hy, h0, rfl⟩ := hF.frac f
  have hPy : P y ≠ 0 := (map_ne_zero P).2 h0
  exact isEvaluation_div hg (key x hx) (key y hy) hPy (p.id0 y) (hgi y)
    (by rw [← map_mul, div_mul_cancel₀ _ h0]) (by rw [← map_mul, ← map_mul, div_mul_cancel₀ _ h0])
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.Evaluations

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.Evaluations
universe u

theorem representationExtends (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : RepresentationExtendsToGaussExtension k := by
  intro K K' _ _ _ _ Ω _ _ _ s N η η' i v c R₀ S p τ' P P' L' a e g g' hV hG hc hP hP' hL' hPi hGa hcen hF hExt
    hgi hRep hgg hgv
  have hinL : ∀ f, P' f ∈ L' := fun f => (hL' _).2 ⟨f, rfl⟩
  have hg' : Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.IsGaussPoint (P' : K' →+* Ω) (fun j => a (e j)) := (isGaussPoint_of_isGaussTuple (P' : K' →+* Ω) hinL hGa).comp_embedding e
  have hg : Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.IsGaussPoint (P : K →+* Ω) (fun j => a (e j)) :=
    (isGaussPoint_of_isGaussTuple (P : K →+* Ω) (fun f => by have := hinL (i f); rw [hPi] at this; exact this) hGa).comp_embedding e
  have hK := isEvaluation_of_isFamily hP hcen hF hg (fun f => by rw [← hgg f, hgi]) hRep
  have hτi : ∀ f, τ' (i f) = MvPowerSeries.map (i : K →+* K') (p.τ f) := fun f => by
    ext d; rw [coeff_map]; exact hExt.1 f d
  have hmem : ∀ f, HasValueAt (P' : K' →+* Ω) (fun j => a (e j)) (τ' (i f)) (g' (P' (i f))) ∧
      constantCoeff (τ' (i f)) = i f := fun f => by
    refine ⟨?_, ?_⟩
    · rw [hτi, hPi, hgg]; exact isEvaluation_map (i : K →+* K') (fun f => hPi f) (hK f)
    · rw [← coeff_zero_eq_constantCoeff_apply, hExt.1 f 0, coeff_zero_eq_constantCoeff_apply, p.id0]
  have htop : ∀ f' : K', f' ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by
    intro f'; rw [hV.2]; trivial
  have hb := hg'.1
  have hC0 : HasValueAt (P' : K' →+* Ω) (fun j => a (e j)) 0 0 := by
    have := HasValueAt.hasValueAt_C (P := (P' : K' →+* Ω)) (b := fun j => a (e j)) (0 : K')
    simpa using this
  have hC1 : HasValueAt (P' : K' →+* Ω) (fun j => a (e j)) 1 1 := by
    have := HasValueAt.hasValueAt_C (P := (P' : K' →+* Ω)) (b := fun j => a (e j)) (1 : K')
    simpa using this
  have hall : ∀ x, HasValueAt (P' : K' →+* Ω) (fun j => a (e j)) (τ' x) (g' (P' x)) ∧ constantCoeff (τ' x) = x := by
    intro x
    refine IntermediateField.adjoin_induction k
      (motive := fun x _ => HasValueAt (P' : K' →+* Ω) (fun j => a (e j)) (τ' x) (g' (P' x)) ∧ constantCoeff (τ' x) = x)
      (mem := ?_) (algebraMap := ?_) (add := ?_) (inv := ?_) (mul := ?_) (htop x)
    · rintro x (⟨f, rfl⟩ | ⟨t, rfl⟩)
      · exact hmem f
      · rw [hExt.2 t, hgv]; exact ⟨HasValueAt.hasValueAt_C _, constantCoeff_C _⟩
    · intro x; rw [← i.commutes]; exact hmem _
    · intro x y _ _ hx hy
      rw [map_add, map_add, map_add, map_add]; exact ⟨hx.1.add hb hy.1, by rw [hx.2, hy.2]⟩
    · intro x _ hx
      by_cases hx0 : x = 0
      · subst hx0
        rw [inv_zero, map_zero, map_zero, map_zero, map_zero]
        exact ⟨hC0, rfl⟩
      · have hinv : τ' (x⁻¹) * τ' x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
        have hPx : (P' : K' →+* Ω) x ≠ 0 := (map_ne_zero P').2 hx0
        refine ⟨isEvaluation_div hg' hC1 hx.1 hPx hx.2 (hgi _) hinv ?_, ?_⟩
        · rw [← map_mul, ← map_mul, inv_mul_cancel₀ hx0, map_one, map_one]
        · have h2 := congrArg constantCoeff hinv
          rw [map_mul, hx.2, map_one] at h2
          exact eq_inv_of_mul_eq_one_left h2
    · intro x y _ _ hx hy
      rw [map_mul, map_mul, map_mul, map_mul]; exact ⟨hx.1.mul hb hy.1, by rw [hx.2, hy.2]⟩
  exact approxRepresents_of_hasValueAt hP' fun x => (hall x).1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
