import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.Approximants
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

open Desingularization.FunctorialResolution.FormalTubes Matrix

theorem isUnit_one_add_mul_of_isAdicComplete {R : Type*} [CommRing R] {t : R} (hT : IsAdicComplete (Ideal.span {t}) R) (x : R) :
    IsUnit (1 + t * x) := by
  have hj := IsAdicComplete.le_jacobson_bot (Ideal.span {t}) (Ideal.mem_span_singleton_self t)
  rw [add_comm]
  exact Ideal.mem_jacobson_bot.mp hj x

theorem span_pow_le_span_pow {R : Type*} [CommRing R] (t : R) {a b : ℕ} (h : a ≤ b) :
    Ideal.span {t ^ b} ≤ Ideal.span {t ^ a} := by
  exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t h)

theorem newton_lemma_of_factorization (hK : PowMulMinorMemOfContact.{u}) (hFac : FactorsThroughOfAdicCompatible.{u}) : NewtonLemmaForFamilies.{u} := by
  have hF := hFac
  unfold FactorsThroughOfAdicCompatible at hF
  have hMN := matrix_newton_unique_solution.{u}
  unfold MatrixNewtonLemma at hMN
  unfold NewtonLemmaForFamilies
  intro k B A _ _ _ _ _ F h₃ hh₃ E R _ _ y N M₄ μ h₁ g J δ' e₀ hR hg hδ hμ hM₄h hμh hN hMN' he₀ hM₄
  have hR' : y E.parameter ∈ nonZeroDivisors R ∧ IsAdicComplete (Ideal.span {y E.parameter}) R := hR
  haveI : IsAdicComplete (Ideal.span {y E.parameter}) R := hR'.2
  set t := y E.parameter with ht
  have hμ1 : 1 ≤ μ := by omega
  have mono : ∀ {x : R} {a b : ℕ}, a ≤ b → x ∈ Ideal.span {t ^ b} → x ∈ Ideal.span {t ^ a} :=
    fun h hx => span_pow_le_span_pow t h hx
  have one_of : ∀ {x : R} {a : ℕ}, 1 ≤ a → x ∈ Ideal.span {t ^ a} → x ∈ Ideal.span {t} := by
    intro x a ha hx
    simpa using mono ha hx
  have mulm : ∀ {x z : R} {a b : ℕ}, x ∈ Ideal.span {t ^ a} → z ∈ Ideal.span {t ^ b} →
      x * z ∈ Ideal.span {t ^ (a + b)} := by
    intro x z a b hx hz
    rw [Ideal.mem_span_singleton] at hx hz ⊢
    rw [pow_add]
    exact mul_dvd_mul hx hz
  have hmem : ∀ z : Fin E.codim → R, ∀ j, (t ^ μ • z) j ∈ Ideal.span {t ^ μ} := fun z j => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  
  have hshift : ∀ w : Fin E.codim → R, ∃ y' : A →ₐ[k] R, (∀ j, w j ∈ Ideal.span {t}) →
      y' E.parameter = t ∧ (∀ j, y' (E.coord (J j)) = y (E.coord (J j)) + w j) ∧
      (∀ i, i ∉ Set.range J → y' (E.coord i) = y (E.coord i)) ∧ (∀ a, y' a - y a ∈ Ideal.span {t}) ∧
      ∀ a n, y' a - y a - ∑ j, w j * y (E.derivation (J j) a) ∈
        Ideal.span (Set.range w) ^ 2 ⊔ Ideal.span {t ^ n} := by
    intro w
    by_cases hw : ∀ j, w j ∈ Ideal.span {t}
    · obtain ⟨y', h⟩ := exists_taylor_shift E y hR J w hw
      exact ⟨y', fun _ => h⟩
    · exact ⟨y, fun h => absurd h hw⟩
  choose S hS using hshift
  have huniq : ∀ w, (∀ j, w j ∈ Ideal.span {t}) → ∀ y₂ : A →ₐ[k] R, y₂ E.parameter = t →
      (∀ j, y₂ (E.coord (J j)) = y (E.coord (J j)) + w j) →
      (∀ i, i ∉ Set.range J → y₂ (E.coord i) = y (E.coord i)) →
      (∀ a, y₂ a - y a ∈ Ideal.span {t}) → y₂ = S w := by
    intro w hw y₂ h1 h2 h3 h4
    obtain ⟨s1, s2, s3, s4, -⟩ := hS w hw
    refine algHom_eq_of_coordinates_eq E t inferInstance y₂ (S w) h1 s1 (fun i => ?_) (fun a => ?_)
    · by_cases hi : i ∈ Set.range J
      · obtain ⟨j, rfl⟩ := hi
        rw [h2, s2]
      · rw [h3 i hi, s3 i hi]
    · have := Ideal.sub_mem _ (h4 a) (s4 a)
      convert this using 1
      ring
  have hfirst : ∀ w p, 1 ≤ p → (∀ j, w j ∈ Ideal.span {t ^ p}) → ∀ a, S w a - y a ∈ Ideal.span {t ^ p} := by
    intro w p hp hw a
    obtain ⟨-, -, -, -, s5⟩ := hS w (fun j => one_of hp (hw j))
    exact sub_mem_span_pow_of_taylor E t J y (S w) w p hw (fun a => s5 a p) a
  
  have hlim : ∀ (w : Fin E.codim → R) (i : Fin E.codim), ∃ L : R, (∀ j, w j ∈ Ideal.span {t}) →
      ∀ m, S w (approximant E N g m i) - L ∈ Ideal.span {t ^ (N + m)} := by
    intro w i
    by_cases hw : ∀ j, w j ∈ Ideal.span {t}
    · obtain ⟨L, hL⟩ := exists_limit_approximants E hg t hR (S w) (hS w hw).1 i
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose Gf hGf using hlim
  have hzero : ∀ w, (∀ j, w j ∈ Ideal.span {t}) →
      (∀ n, ∀ a ∈ E.vanishingIdeal n, S w a ∈ Ideal.span {t ^ n}) → Gf w = 0 := by
    intro w hw hV
    funext i
    show Gf w i = 0
    apply MatrixNewton.eq_zero_of_forall_pow_dvd (T := t) inferInstance
    intro n
    rw [← Ideal.mem_span_singleton]
    have h1 := hGf w i hw n
    have h2 := hV (N + n) _ (approximant_mem_preimageIdeal E hg n i)
    have h3 : Gf w i ∈ Ideal.span {t ^ (N + n)} := by
      convert Ideal.sub_mem _ h2 h1 using 1
      ring
    exact mono (by omega) h3
  have hfactor : ∀ ψ : B →ₐ[k] R, (ψ.comp E.restriction) E.parameter = t →
      ∀ n, ∀ a ∈ E.vanishingIdeal n, (ψ.comp E.restriction) a ∈ Ideal.span {t ^ n} := by
    intro ψ hψ n a ha
    rw [preimageIdeal_eq_comap, Ideal.mem_comap, Ideal.mem_span_singleton] at ha
    rw [Ideal.mem_span_singleton, ← hψ, AlgHom.comp_apply, AlgHom.comp_apply, E.restriction_parameter, ← map_pow]
    exact map_dvd ψ ha
  
  set Am : Matrix (Fin E.codim) (Fin E.codim) R := (E.jacobianMatrix g J).map y with hAm
  have hAmdet : Am.det = y (E.jacobianDet g J) := by
    unfold EtaleCoordinateChart.jacobianDet
    rw [AlgHom.map_det]
    rfl
  have hAmadj' : Am.adjugate = (E.jacobianMatrix g J).adjugate.map y :=
    (RingHom.map_adjugate (y : A →+* R) (E.jacobianMatrix g J)).symm
  have hAmadj : ∀ v : Fin E.codim → A, ∀ i,
      Am.adjugate.mulVec (fun j => y (v j)) i = y ((E.jacobianMatrix g J).adjugate.mulVec v i) := by
    intro v i
    rw [hAmadj']
    exact (RingHom.map_mulVec (y : A →+* R) _ v i).symm
  have hmv : ∀ (v : Fin E.codim → R) i, Am.mulVec v i = ∑ j, v j * y (E.derivation (J j) (g i)) := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, hAm, Matrix.map_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_comm]
    rfl
  
  have hS0 : S 0 = y :=
    (huniq 0 (fun _ => Ideal.zero_mem _) y rfl (fun j => by simp) (fun _ _ => rfl) (fun a => by simp)).symm
  have hd : ∀ i, Gf 0 i - y (g i) ∈ Ideal.span {t ^ N} := by
    intro i
    have h0 := hGf 0 i (fun _ => Ideal.zero_mem _) 0
    rw [hS0, add_zero] at h0
    rw [← Ideal.neg_mem_iff]
    convert h0 using 1
    show -(Gf 0 i - y (g i)) = y (g i) - Gf 0 i
    ring
  choose r hr using fun i => Ideal.mem_span_singleton'.mp (hd i)
  set e₁ : Fin E.codim → R := e₀ + (δ' * t ^ (N - h₁ - μ)) • Am.adjugate.mulVec r with he₁
  have hG0 : Am.adjugate.mulVec (Gf 0) = (Am.det * t ^ μ) • e₁ := by
    have hsplit : Gf 0 = (fun i => y (g i)) + t ^ N • r := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(hr i)
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul]
    funext i
    have h1 : Am.adjugate.mulVec (fun j => y (g j)) i = y (E.jacobianDet g J) * t ^ μ * e₀ i := by
      rw [hAmadj]
      exact he₀ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, he₁, hAmdet]
    have ht' : t ^ N = t ^ h₁ * t ^ μ * t ^ (N - h₁ - μ) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [ht', ← hδ]
    ring
  have he₁e₀ : ∀ i, e₁ i - e₀ i ∈ Ideal.span {t ^ (μ - h₁)} := by
    intro i
    apply mono (show μ - h₁ ≤ N - h₁ - μ by omega)
    rw [Ideal.mem_span_singleton]
    refine ⟨δ' * Am.adjugate.mulVec r i, ?_⟩
    simp only [he₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  
  have hcore : ∀ (w w' : Fin E.codim → R) (n : ℕ), (∀ j, w' j ∈ Ideal.span {t ^ μ}) →
      (∀ j, w j - w' j ∈ Ideal.span {t ^ (μ + n)}) → ∀ m i,
      S w (approximant E N g m i) - S w' (approximant E N g m i) - Am.mulVec (w - w') i ∈
        Ideal.span {t ^ (2 * μ + n)} := by
    intro w w' n hw' hv m i
    have hw'1 : ∀ j, w' j ∈ Ideal.span {t} := fun j => one_of hμ1 (hw' j)
    have hv1 : ∀ j, (w - w') j ∈ Ideal.span {t} := fun j => one_of (a := μ + n) (by omega) (hv j)
    have hw1 : ∀ j, w j ∈ Ideal.span {t} := fun j => by
      have := Ideal.add_mem _ (hv1 j) (hw'1 j)
      simpa using this
    obtain ⟨s1', s2', s3', s4', -⟩ := hS w' hw'1
    have hR2 : IsAdicCompleteNonZeroDivisor R ((S w') E.parameter) := by
      rw [s1']
      exact hR
    obtain ⟨y'', h1, h2, h3, h4, h5⟩ :=
      exists_taylor_shift E (S w') hR2 J (w - w') (fun j => by rw [s1']; exact hv1 j)
    have hy'' : y'' = S w := by
      refine huniq w hw1 y'' (h1.trans s1') (fun j => ?_) (fun i hi => ?_) (fun a => ?_)
      · rw [h2, s2']
        simp only [Pi.sub_apply]
        ring
      · rw [h3 i hi, s3' i hi]
      · have h4' : y'' a - S w' a ∈ Ideal.span {t} := by
          rw [← s1']
          exact h4 a
        convert Ideal.add_mem _ h4' (s4' a) using 1
        ring
    rw [← hy'']
    have hq := h5 (approximant E N g m i) (2 * μ + n)
    rw [s1'] at hq
    have hsq : Ideal.span (Set.range (w - w')) ^ 2 ⊔ Ideal.span {t ^ (2 * μ + n)} ≤
        Ideal.span {t ^ (2 * μ + n)} := by
      refine sup_le ?_ le_rfl
      have hle : Ideal.span (Set.range (w - w')) ≤ Ideal.span {t ^ (μ + n)} := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hv j
      calc Ideal.span (Set.range (w - w')) ^ 2 ≤ Ideal.span {t ^ (μ + n)} ^ 2 := Ideal.pow_right_mono hle 2
        _ = Ideal.span {(t ^ (μ + n)) ^ 2} := Ideal.span_singleton_pow _ 2
        _ ≤ Ideal.span {t ^ (2 * μ + n)} := by
          rw [← pow_mul]
          exact span_pow_le_span_pow t (by omega)
    have hq' := hsq hq
    have hsum : ∑ j, (w - w') j * (S w' (E.derivation (J j) (approximant E N g m i)) -
        y (E.derivation (J j) (g i))) ∈ Ideal.span {t ^ (2 * μ + n)} := by
      refine Ideal.sum_mem _ (fun j _ => ?_)
      have hD : y (E.derivation (J j) (approximant E N g m i)) - y (E.derivation (J j) (g i)) ∈
          Ideal.span {t ^ μ} := by
        have hDd := derivation_mem_span_pow E (J j) (approximant_sub_initial_mem E hg m i)
        rw [map_sub] at hDd
        rw [Ideal.mem_span_singleton] at hDd ⊢
        have hy := map_dvd y hDd
        rw [map_pow, map_sub] at hy
        exact (pow_dvd_pow t (by omega : μ ≤ N)).trans hy
      have h6 : S w' (E.derivation (J j) (approximant E N g m i)) - y (E.derivation (J j) (g i)) ∈
          Ideal.span {t ^ μ} := by
        convert Ideal.add_mem _ (hfirst w' μ hμ1 hw' (E.derivation (J j) (approximant E N g m i))) hD using 1
        ring
      have h7 := mulm (hv j) h6
      have e : μ + n + μ = 2 * μ + n := by omega
      rw [e] at h7
      simpa only [Pi.sub_apply] using h7
    convert Ideal.add_mem _ hq' hsum using 1
    rw [hmv]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hTaylor : ∀ (n : ℕ) (ζ ζ' : Fin E.codim → R), (∀ i, ζ i - ζ' i ∈ Ideal.span {t ^ n}) →
      ∀ i, (Gf (t ^ μ • ζ) - Gf (t ^ μ • ζ') - Am.mulVec (t ^ μ • (ζ - ζ'))) i ∈
        Ideal.span {t ^ (2 * μ + n)} := by
    intro n ζ ζ' hζ i
    have hv : ∀ j, (t ^ μ • ζ) j - (t ^ μ • ζ') j ∈ Ideal.span {t ^ (μ + n)} := fun j => by
      convert mulm (Ideal.mem_span_singleton_self (t ^ μ)) (hζ j) using 1
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have h1 := hcore (t ^ μ • ζ) (t ^ μ • ζ') n (hmem ζ') hv (2 * μ + n) i
    have h2 := hGf (t ^ μ • ζ) i (fun j => one_of hμ1 (hmem ζ j)) (2 * μ + n)
    have h3 := hGf (t ^ μ • ζ') i (fun j => one_of hμ1 (hmem ζ' j)) (2 * μ + n)
    rw [smul_sub]
    convert Ideal.add_mem _ (Ideal.sub_mem _ h1 (mono (by omega) h2)) (mono (by omega) h3) using 1
    simp only [Pi.sub_apply]
    ring
  obtain ⟨ζ, ⟨hζ0, hζe⟩, hζu⟩ :=
    hMN R t E.codim Am δ' h₁ μ Gf e₁ hR (by rw [hAmdet]; exact hδ) hμ hG0 hTaylor
  have hw1 : ∀ j, (t ^ μ • ζ) j ∈ Ideal.span {t} := fun j => one_of hμ1 (hmem ζ j)
  obtain ⟨s1, s2, s3, s4, -⟩ := hS _ hw1
  have hRw : IsAdicCompleteNonZeroDivisor R (S (t ^ μ • ζ) E.parameter) := by
    rw [s1]
    exact hR
  have hfac1 : ∀ n, ∀ a ∈ E.vanishingIdeal n,
      S (t ^ μ • ζ) a ∈ Ideal.span {(S (t ^ μ • ζ)) E.parameter ^ n} := by
    refine map_vanishingIdeal_mem_span_pow_of_jacobian hK h₃ hh₃ E R (S (t ^ μ • ζ))
      (fun L => approximant E N g (L - N)) J h₁ (min M₄ μ) M₄ hRw ?_ ?_ ?_ ?_ (by omega)
    · intro L i
      exact vanishingIdeal_antitone E (by omega : L ≤ N + (L - N)) (approximant_mem_preimageIdeal E hg (L - N) i)
    · intro L i
      rw [s1]
      have h0 := hGf _ i hw1 (L - N)
      rw [hζ0, Pi.zero_apply, sub_zero] at h0
      exact mono (by omega) h0
    · intro L
      have hdiff : S (t ^ μ • ζ) (E.jacobianDet (approximant E N g (L - N)) J) - y (E.jacobianDet g J) ∈
          Ideal.span {t ^ μ} := by
        have h1 := hfirst _ μ hμ1 (hmem ζ) (E.jacobianDet (approximant E N g (L - N)) J)
        have h2 : y (E.jacobianDet (approximant E N g (L - N)) J) - y (E.jacobianDet g J) ∈
            Ideal.span {t ^ μ} := by
          have hI := det_sub_det_mem (Ideal.span {E.parameter ^ N})
            (E.jacobianMatrix (approximant E N g (L - N)) J) (E.jacobianMatrix g J) (fun i j => by
              have hDd := derivation_mem_span_pow E (J j) (approximant_sub_initial_mem E hg (L - N) i)
              rw [map_sub] at hDd
              exact hDd)
          rw [Ideal.mem_span_singleton] at hI ⊢
          have hy := map_dvd y hI
          rw [map_pow, map_sub] at hy
          exact (pow_dvd_pow t (by omega : μ ≤ N)).trans hy
        convert Ideal.add_mem _ h1 h2 using 1
        ring
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hdiff
      obtain ⟨u, hu⟩ := isUnit_one_add_mul_of_isAdicComplete hR'.2 (t ^ (μ - h₁ - 1) * c * δ')
      refine ⟨δ' * ↑u⁻¹, ?_⟩
      rw [s1]
      have key : S (t ^ μ • ζ) (E.jacobianDet (approximant E N g (L - N)) J) * δ' = t ^ h₁ * ↑u := by
        rw [hu]
        have e1 : S (t ^ μ • ζ) (E.jacobianDet (approximant E N g (L - N)) J) =
            y (E.jacobianDet g J) + c * t ^ μ := by
          linear_combination -hc
        rw [e1]
        have ht2 : t ^ μ = t ^ h₁ * t * t ^ (μ - h₁ - 1) := by
          rw [← pow_succ, ← pow_add]
          congr 1
          omega
        rw [ht2]
        linear_combination hδ
      rw [← mul_assoc, key, mul_assoc, Units.mul_inv, mul_one]
    · intro a ha
      rw [s1]
      convert Ideal.add_mem _ (mono (min_le_left _ _) (hM₄ a ha))
        (mono (min_le_right _ _) (hfirst _ μ hμ1 (hmem ζ) a)) using 1
      ring
  obtain ⟨ψ, hψ⟩ := hF k B A F E R (S (t ^ μ • ζ)) hRw hfac1
  refine ⟨ζ, ⟨fun i => ?_, ψ, ?_⟩, ?_⟩
  · convert Ideal.sub_mem _ (hζe i) (he₁e₀ i) using 1
    ring
  · rw [hψ]
    refine ⟨s1, fun j => ?_, s3, s4⟩
    rw [s2]
    rfl
  · rintro ζ₂ ⟨hζ₂e, ψ₂, hp, hc, ho, hm⟩
    have hw2 : ∀ j, (t ^ μ • ζ₂) j ∈ Ideal.span {t} := fun j => one_of hμ1 (hmem ζ₂ j)
    have heq : ψ₂.comp E.restriction = S (t ^ μ • ζ₂) :=
      huniq _ hw2 _ hp (fun j => by rw [hc j]; rfl) ho hm
    refine hζu ζ₂ ⟨?_, fun i => ?_⟩
    · apply hzero _ hw2
      rw [← heq]
      exact hfactor ψ₂ hp
    · convert Ideal.add_mem _ (hζ₂e i) (he₁e₀ i) using 1
      ring

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
