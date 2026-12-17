import Desingularization.LogResolution.ThickLocalUniformization.CoeffNormEstimates
import Desingularization.LogResolution.ThickLocalUniformization.ThickOfEtaleBallInvariance
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem inv_mem_closure_of_norm_eq_one (T : Subring Ω) (hT : ∀ x ∈ T, ‖x‖ = 1 → x⁻¹ ∈ T) {x : Ω} (hx : x ∈ closure (T : Set Ω)) (h1 : ‖x‖ = 1) :
    x⁻¹ ∈ closure (T : Set Ω) := by
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨y, hy, hd⟩ := hx (min ε 1) (lt_min hε one_pos)
  rw [dist_eq_norm] at hd
  have hy1 : ‖y‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := -(x - y))
      (by rw [norm_neg, h1]; exact (hd.trans_le (min_le_right _ _)).ne')
    rwa [← sub_eq_add_neg, sub_sub_cancel, norm_neg, h1, max_eq_left (hd.trans_le (min_le_right _ _)).le] at this
  have hx0 : x ≠ 0 := fun h => by simp [h] at h1
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy1
  refine ⟨y⁻¹, hT y hy hy1, ?_⟩
  rw [dist_eq_norm, inv_sub_inv hx0 hy0, norm_div, norm_mul, h1, hy1, mul_one, div_one, norm_sub_rev]
  exact hd.trans_le (min_le_left _ _)

omit [IsUltrametricDist Ω] in
theorem inv_mem_localizationAtNormOne (R : Subring Ω) {N : ℕ} (a : Fin N → Ω) : ∀ x ∈ localizationAtNormOne R a, ‖x‖ = 1 → x⁻¹ ∈ localizationAtNormOne R a := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩ hx
  rw [norm_div, h1, div_one] at hx
  exact ⟨h, hh, g, hg, hx, inv_div _ _⟩

omit [IsUltrametricDist Ω] in
theorem mem_localizationAtNormOne_of_mem (R : Subring Ω) {N : ℕ} (a : Fin N → Ω) {x : Ω} (hx : x ∈ R) : x ∈ localizationAtNormOne R a :=
  ⟨x, Subring.subset_closure (Or.inl hx), 1, one_mem _, norm_one, (div_one x).symm⟩

omit [IsUltrametricDist Ω] in
theorem exists_eval₂_eq_of_mem_closure {A : Type u} [CommRing A] (ψ : A →+* Ω) (R : Subring Ω) (hR : ∀ x ∈ R, ∃ r, ψ r = x) {N : ℕ} (a : Fin N → Ω)
    {x : Ω} (hx : x ∈ Subring.closure ((R : Set Ω) ∪ Set.range a)) : ∃ B : MvPolynomial (Fin N) A, eval₂ ψ a B = x := by
  have : Subring.closure ((R : Set Ω) ∪ Set.range a) ≤ (eval₂Hom ψ a).range := Subring.closure_le.2 <| by
    rintro y (hy | ⟨i, rfl⟩)
    · obtain ⟨r, rfl⟩ := hR y hy; exact ⟨C r, by simp⟩
    · exact ⟨X i, by simp⟩
  exact this hx
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} (R : Subalgebra k K)

theorem exists_map_eq_of_hasCoeffsIn (F : MvPowerSeries σ K) (h : HasCoeffsIn R F) : ∃ F' : MvPowerSeries σ R, MvPowerSeries.map R.val.toRingHom F' = F :=
  ⟨fun d => ⟨MvPowerSeries.coeff d F, h d⟩, MvPowerSeries.ext fun _ => rfl⟩

theorem exists_map_eq_of_coeff_mem (p : MvPolynomial σ K) (h : ∀ d, p.coeff d ∈ R) : ∃ p' : MvPolynomial σ R, map R.val.toRingHom p' = p := by
  classical
  refine ⟨∑ d ∈ p.support, monomial d ⟨p.coeff d, h d⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (as_sum p).symm

theorem mvPowerSeries_map_coe (p : MvPolynomial σ R) : MvPowerSeries.map R.val.toRingHom (p : MvPowerSeries σ R) =
    ((map R.val.toRingHom p : MvPolynomial σ K) : MvPowerSeries σ K) :=
  MvPowerSeries.ext fun d => by rw [MvPowerSeries.coeff_map, coeff_coe, coeff_coe, coeff_map]

theorem mvPowerSeries_map_val_injective : Function.Injective (MvPowerSeries.map (σ := σ) R.val.toRingHom) := fun F G h =>
  MvPowerSeries.ext fun d => Subtype.ext (by
    have := congrArg (MvPowerSeries.coeff d) h
    rwa [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this)

theorem hasCoeffsIn_map (F : MvPowerSeries σ R) : HasCoeffsIn R (MvPowerSeries.map R.val.toRingHom F) := fun d => by
  rw [MvPowerSeries.coeff_map]; exact (MvPowerSeries.coeff d F).2

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) : HasCoeffsIn R (F * G) := by
  obtain ⟨F', rfl⟩ := exists_map_eq_of_hasCoeffsIn R F hF
  obtain ⟨G', rfl⟩ := exists_map_eq_of_hasCoeffsIn R G hG
  rw [← map_mul]; exact hasCoeffsIn_map R _

theorem exists_hasCoeffsIn_mul_eq_one {U : MvPowerSeries σ K} (hU : HasCoeffsIn R U) (h1 : MvPowerSeries.constantCoeff U = 1) :
    ∃ V, HasCoeffsIn R V ∧ U * V = 1 := by
  obtain ⟨U', rfl⟩ := exists_map_eq_of_hasCoeffsIn R U hU
  refine ⟨_, hasCoeffsIn_map R (MvPowerSeries.invOfUnit U' 1), ?_⟩
  rw [← map_mul, MvPowerSeries.mul_invOfUnit U' 1 (Subtype.ext h1), map_one]
end

theorem preservesRingAndMonomialsOfClosure (k : Type u) [Field k] : PreservesRingAndMonomialsOfClosure k := by
  classical
  intro K _ _ Ω _ _ _ N η P L a R₀ S p e g C Rs hP hL hG hc₀ hF hD hg hRep hRs hch hgR hgx
  obtain ⟨hS₀, hKS, ⟨t, htS, ht₀, hrat, -⟩, -⟩ := hF.car
  have hS : S ≤ C.R := hD.1
  let ψ : C.R →+* Ω := (P : K →+* Ω).comp C.R.val.toRingHom
  have hψ : ∀ r : C.R, ‖ψ r‖ = η.v r := fun r => hP.2 r
  have hle : ∀ r : C.R, ‖ψ r‖ ≤ 1 := fun r => by rw [hψ]; exact (C.cen.2 r r.2).1
  have hRs' : ∀ x, x ∈ Rs ↔ ∃ r : C.R, ψ r = x := fun x => by
    rw [← SetLike.mem_coe, hRs]
    exact ⟨fun ⟨r, hr, e⟩ => ⟨⟨r, hr⟩, e⟩, fun ⟨r, e⟩ => ⟨r, r.2, e⟩⟩
  let E : C.R ≃+* Rs := RingEquiv.ofBijective (ψ.codRestrict Rs fun r => (hRs' _).2 ⟨r, rfl⟩)
    ⟨fun x y h => Subtype.ext ((P : K →+* Ω).injective (congrArg Subtype.val h)), fun z => by
      obtain ⟨r, hr⟩ := (hRs' z).1 z.2; exact ⟨r, Subtype.ext hr⟩⟩
  have hRle : ∀ x ∈ Rs, ‖x‖ ≤ 1 := fun x hx => by obtain ⟨r, rfl⟩ := (hRs' x).1 hx; exact hle r
  let m : Ideal C.R := (normLtOneIdeal Rs).map E.symm
  have hm : ∀ r, r ∈ m ↔ ‖ψ r‖ < 1 := fun r => by
    rw [Ideal.mem_map_of_equiv]
    refine ⟨fun ⟨x, hx, e⟩ => ?_, fun h => ⟨E r, (henselValues.mem_normLtOneIdeal_iff hRle _).2 h, E.symm_apply_apply r⟩⟩
    have := (henselValues.mem_normLtOneIdeal_iff hRle _).1 hx
    rwa [← E.apply_symm_apply x, e] at this
  have hu : ∀ r, r ∉ m → IsUnit r := fun r hr => by
    rw [hm, hψ, (C.cen.2 r r.2).2, not_not] at hr
    exact IsUnit.of_mul_eq_one ⟨_, hr.2.2⟩ (Subtype.ext (mul_inv_cancel₀ hr.2.1))
  have hch' : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ r, ‖ψ r‖ < ε → r ∈ m ^ n := fun n => by
    obtain ⟨ε, hε, h⟩ := hch n
    refine ⟨ε, hε, fun r hr => ?_⟩
    have := Ideal.mem_map_of_mem E.symm (h (E r) hr)
    rwa [Ideal.map_pow, E.symm_apply_apply] at this
  haveI : IsNoetherianRing C.R := (LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint C.pt).2.2.2.1
  haveI : IsLocalRing C.R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun r => by
    by_cases h : r ∈ m
    · refine Or.inr (hu _ fun h' => ?_)
      have := (hm 1).1 (by simpa using m.add_mem h h')
      simp at this
    · exact Or.inl (hu r h)
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => (congrArg NNReal.toReal (hG.1 i)).le
  have hGK : ∀ (q : MvPolynomial (Fin N) K) d, ‖(P : K →+* Ω) (q.coeff d)‖ ≤ ‖eval₂ (P : K →+* Ω) a q‖ := fun q d => by
    let φ : K →+* L := (P : K →+* Ω).codRestrict L.toSubfield fun f => (hL _).2 ⟨f, rfl⟩
    have := hG.2 (map φ q) d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, eval₂_map, coeff_map] at this
    exact this
  have hGe : ∀ (q : MvPolynomial (Fin p.N) K) d,
      ‖(P : K →+* Ω) (q.coeff d)‖ ≤ ‖eval₂ (P : K →+* Ω) (fun i => a (e i)) q‖ := fun q d => by
    have := hGK (rename e q) (d.mapDomain e)
    rwa [coeff_rename_mapDomain _ e.injective, eval₂_rename] at this
  have hGA : ∀ (q : MvPolynomial (Fin N) C.R) d, ‖ψ (q.coeff d)‖ ≤ ‖eval₂ ψ a q‖ := fun q d => by
    have := hGK (map C.R.val.toRingHom q) d
    rwa [coeff_map, eval₂_map] at this
  have ht : (⟨t, hS htS⟩ : C.R) ∈ m := (hm _).2 (by rw [hψ]; exact ((hc₀.2 t ht₀.1).2).2 ht₀.2)
  have div : ∀ h ∈ S, ∀ b ∈ C.R, b ≠ 0 → g (P h) / P b ∈ closure (localizationAtNormOne Rs a : Set Ω) →
      ∃ V, HasCoeffsIn C.R V ∧ p.τ h = MvPowerSeries.C b * V := by
    intro h hh b hb hb0 hz
    obtain ⟨F, hFe⟩ := exists_map_eq_of_hasCoeffsIn C.R (p.τ h) fun d => hS (hKS h hh d)
    have := dvd_coeff_of_forall_approximation ψ m hle hm hu hch' a ha hGA e F (g (P h)) _ ht (fun n => ?_) ⟨b, hb⟩
      ((map_ne_zero (P : K →+* Ω)).2 hb0) fun ε hε => ?_
    · choose c hc using this
      obtain ⟨V, hV⟩ : ∃ V : MvPowerSeries (Fin p.N) K, ∀ d, MvPowerSeries.coeff d V = c d := ⟨fun d => c d, fun _ => rfl⟩
      refine ⟨V, fun d => hV d ▸ (c d).2, MvPowerSeries.ext fun d => ?_⟩
      rw [← hFe, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, hc d, hV]
      rfl
    · obtain ⟨Q, N', G, hQ, hN', hQ0, hGc, hE⟩ := hrat h hh n
      obtain ⟨Q', rfl⟩ := exists_map_eq_of_coeff_mem C.R Q fun d => hS (hQ d)
      obtain ⟨N'', rfl⟩ := exists_map_eq_of_coeff_mem C.R N' fun d => hS (hN' d)
      obtain ⟨G', rfl⟩ := exists_map_eq_of_hasCoeffsIn C.R G fun d => hS (hGc d)
      refine ⟨Q', N'', G', Subtype.ext (by rw [coeff_map] at hQ0; exact hQ0), mvPowerSeries_map_val_injective C.R ?_, ?_⟩
      · rw [map_sub, map_mul, map_mul, mvPowerSeries_map_coe, mvPowerSeries_map_coe, hFe, hE, MvPowerSeries.map_C]; rfl
      · have := norm_mul_eval₂_sub_eval₂_le_of_coeff_le (P : K →+* Ω) (fun i => a (e i)) (fun i => ha _) hGe (p.τ h) (g (P h)) (fun ε hε => by
          obtain ⟨N₁, Q₁, h1, h2, h3⟩ := hRep h ε hε
          exact ⟨N₁, Q₁, h1, fun d => (hP.2 _).trans_le (h2 d), h3⟩) (map C.R.val.toRingHom Q')
          (map C.R.val.toRingHom N'') (fun d => by rw [coeff_map]; exact hle _)
          (θ := ‖ψ ⟨t, hS htS⟩‖ ^ n) (by positivity) fun d => by
            rw [hE, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, map_mul, map_pow, norm_mul, norm_pow]
            exact mul_le_of_le_one_right (by positivity) (hle _)
        rwa [eval₂_map, eval₂_map] at this
    · obtain ⟨y, ⟨u, hu', v, hv, h1, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hz ε hε
      obtain ⟨B, rfl⟩ := exists_eval₂_eq_of_mem_closure ψ Rs (fun x hx => (hRs' x).1 hx) a hu'
      obtain ⟨H, rfl⟩ := exists_eval₂_eq_of_mem_closure ψ Rs (fun x hx => (hRs' x).1 hx) a hv
      exact ⟨B, H, h1, by rwa [dist_eq_norm] at hd⟩
  let T := (localizationAtNormOne Rs a).topologicalClosure
  have hT : ∀ x, x ∈ T ↔ x ∈ closure (localizationAtNormOne Rs a : Set Ω) := fun _ => Iff.rfl
  have mon : ∀ b, C.IsMonomial b → b ≠ 0 ∧ g (P b) / P b ∈ T := by
    rintro b ⟨α, hu1, hu0, hu2⟩
    have hx0 : ∏ i, C.x i ^ α i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)
    set w := b / ∏ i, C.x i ^ α i
    have hb : b = w * ∏ i, C.x i ^ α i := (div_mul_cancel₀ b hx0).symm
    refine ⟨hb ▸ mul_ne_zero hu0 hx0, ?_⟩
    have : g (P b) / P b = g (P w) * P w⁻¹ * ∏ i, (g (P (C.x i)) / P (C.x i)) ^ α i := by
      rw [hb]
      simp only [map_mul, map_prod, map_zpow₀, map_inv₀, div_zpow, Finset.prod_div_distrib]
      rw [mul_div_mul_comm, div_eq_mul_inv]
    rw [this]
    refine T.mul_mem (T.mul_mem (hgR w hu1) (subset_closure (mem_localizationAtNormOne_of_mem Rs a ((hRs' _).2 ⟨⟨_, hu2⟩, rfl⟩))))
      (T.prod_mem fun i _ => ?_)
    have h1 : ‖g (P (C.x i)) / P (C.x i)‖ = 1 := by
      rw [norm_div, hg, div_self (norm_ne_zero_iff.2 ((map_ne_zero P).2 (C.x_ne i)))]
    rcases α i with n | n
    · simpa using T.pow_mem (hgx i) n
    · rw [zpow_negSucc, ← inv_pow]
      exact T.pow_mem (inv_mem_closure_of_norm_eq_one _ (inv_mem_localizationAtNormOne Rs a) (hgx i) h1) _
  have scal : ∀ b ∈ S, C.IsMonomial b → ∃ U, HasCoeffsIn C.R U ∧ MvPowerSeries.constantCoeff U = 1 ∧ p.τ b = MvPowerSeries.C b * U := by
    intro b hb hmb
    obtain ⟨h0, h1⟩ := mon b hmb
    obtain ⟨U, hU, e⟩ := div b hb b (hS hb) h0 h1
    refine ⟨U, hU, mul_left_cancel₀ h0 ?_, e⟩
    have := p.id0 b
    rw [e, map_mul, MvPowerSeries.constantCoeff_C] at this
    rw [this, mul_one]
  have hC : ∀ b : K, b ≠ 0 → (MvPowerSeries.C b : MvPowerSeries (Fin p.N) K) ≠ 0 := fun b hb h =>
    hb (by simpa using congrArg MvPowerSeries.constantCoeff h)
  refine ⟨fun f hf => ?_, fun i => ?_⟩
  · obtain ⟨μ, hμ, hm', hn⟩ := hD.2 f hf
    obtain ⟨h0, h1⟩ := mon μ hm'
    obtain ⟨U, hU, hU1, eU⟩ := scal μ hμ hm'
    obtain ⟨V, hV, eV⟩ := div _ hn μ (hS hμ) h0 (by
      rw [map_mul, map_mul, mul_div_assoc]; exact T.mul_mem (hgR f hf) h1)
    obtain ⟨W, hW, eW⟩ := exists_hasCoeffsIn_mul_eq_one C.R hU hU1
    have : p.τ f = V * W := by
      rw [map_mul, eU] at eV
      have h2 : p.τ f * U = V := mul_left_cancel₀ (hC μ h0) (by rw [← eV]; ring)
      rw [← h2, mul_assoc, eW, mul_one]
    rw [this]; exact hasCoeffsIn_mul C.R hV hW
  · have hxR : C.x i ∈ C.R := (show C.x i ∈ nonUnitsIn C.R by
      rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)).1
    obtain ⟨μ, hμ, hm', hn⟩ := hD.2 _ hxR
    have hmn : C.IsMonomial (C.x i * μ) := by
      obtain ⟨α, hα⟩ := hm'
      refine ⟨α + Pi.single i 1, ?_⟩
      have : ∏ j, C.x j ^ (α + Pi.single i (1 : ℤ) : Fin C.r → ℤ) j = C.x i * ∏ j, C.x j ^ α j := by
        simp only [Pi.add_apply, zpow_add₀ (C.x_ne _), Finset.prod_mul_distrib]
        rw [mul_comm, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simp
      rwa [this, mul_div_mul_left _ _ (C.x_ne i)]
    obtain ⟨U, hU, hU1, eU⟩ := scal μ hμ hm'
    obtain ⟨V, hV, hV1, eV⟩ := scal _ hn hmn
    obtain ⟨W, hW, eW⟩ := exists_hasCoeffsIn_mul_eq_one C.R hU hU1
    refine ⟨V * W, hasCoeffsIn_mul C.R hV hW, ?_, ?_⟩
    · have := congrArg MvPowerSeries.constantCoeff eW
      rw [map_mul, hU1, one_mul, map_one] at this
      rw [map_mul, hV1, this, one_mul]
    · rw [map_mul, eU, map_mul] at eV
      have h2 : p.τ (C.x i) * U = MvPowerSeries.C (C.x i) * V :=
        mul_left_cancel₀ (hC μ (mon μ hm').1) (by linear_combination eV)
      rw [← mul_assoc, ← h2, mul_assoc, eW, mul_one]

theorem preservesRingAndMonomialsOfHenselization (k : Type u) [Field k] : PreservesRingAndMonomialsOfHenselization k := by
  intro K _ _ Ω _ _ _ _ _ N η P L a R₀ S p e g C k' _ _ κ R' hP hL hG hc₀ hF hD hg hRep hRs hκ hch hN hst hx
  set B := R' ⊔ Algebra.adjoin k' (Set.range a)
  let T : Subalgebra k' Ω := { Subring.closure ((R'.toSubring : Set Ω) ∪ Set.range a) with
    algebraMap_mem' := fun c => Subring.subset_closure (Or.inl (R'.algebraMap_mem c)) }
  have hBT : B ≤ T := sup_le (fun x hx => Subring.subset_closure (Or.inl hx))
    (Algebra.adjoin_le fun x hx => Subring.subset_closure (Or.inr hx))
  have hsub : (centerSubring (normValuation Ω) B : Set Ω) ⊆ localizationAtNormOne R'.toSubring a := fun x hx => by
    obtain ⟨u, hu, v, hv, h1, rfl⟩ := (henselValues.mem_centerSubring_iff _ B x).1 hx
    exact ⟨u, hBT hu, v, hBT hv, congrArg NNReal.toReal h1, rfl⟩
  have hRB : ∀ x ∈ R', x ∈ centerSubring (normValuation Ω) B := fun x hx =>
    (henselValues.mem_centerSubring_iff _ B x).2 ⟨x, (le_sup_left : R' ≤ B) hx, 1, one_mem _, map_one _, (div_one x).symm⟩
  have hB1 : ∀ x ∈ B, ‖x‖ ≤ 1 := fun x hx => by
    obtain ⟨q, rfl⟩ := exists_eval₂_eq_of_mem_closure R'.toSubring.subtype R'.toSubring (fun y hy => ⟨⟨y, hy⟩, rfl⟩) a (hBT hx)
    refine norm_eval₂_le_of_norm_coeff_le _ a (fun i => (congrArg NNReal.toReal (hG.1 i)).le) q zero_le_one fun d => ?_
    obtain ⟨r, hr, e⟩ := (hRs ▸ (q.coeff d).2 : ((q.coeff d : R'.toSubring) : Ω) ∈ P '' (C.R : Set K))
    change ‖((q.coeff d : R'.toSubring) : Ω)‖ ≤ 1
    rw [← e, hP.2]
    exact (C.cen.2 r hr).1
  have hV := henselValues.isValuationLocal_centerSubring (normValuation Ω) (fun _ => rfl) B hB1
  have hlh : localHenselizationOver κ (normValuation Ω) B ⊆ closure (localizationAtNormOne R'.toSubring a : Set Ω) := by
    rw [henselValues.localHenselizationOver_eq]
    exact ((henselValues.henselValues_subset_completionImage hV.le hN).trans (henselValues.completionImage_subset_closure hV.le hN)).trans (closure_mono hsub)
  refine preservesRingAndMonomialsOfClosure k η P L a R₀ S p e g C R'.toSubring hP hL hG hc₀ hF hD hg hRep hRs hch (fun f hf => ?_)
    fun i => hlh (hx i)
  refine hlh (hst ⟨P f, ?_, rfl⟩)
  rw [henselValues.localHenselizationOver_eq]
  exact henselValues.le_subring (fun c hc => hRB c (hκ c hc)) (hRB _ (by rw [← SetLike.mem_coe, hRs]; exact ⟨f, hf, rfl⟩))

end Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma
