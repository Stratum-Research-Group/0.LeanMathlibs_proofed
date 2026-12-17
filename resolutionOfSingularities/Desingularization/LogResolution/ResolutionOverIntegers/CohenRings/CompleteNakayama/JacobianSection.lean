import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.JacobianNormLowerBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def MonomialPowLeJacobianNorm (V : PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S') (T : Finset S) (γ : Fin n → ℕ)
    (I : Finset (Fin n)) (δ : Fin n → ℕ) (f₀ : S),
    (∀ l, l ∉ C'.xs → δ l = 0) →
    f₀ ∈ T → (∀ f ∈ T, ∃ c : S', L.Φ f - L.Φ f₀ * c ∈ Ideal.span {C'.definingEquation p}) →
    (∀ (s' : S') (N : ℕ), ∃ (m : ℕ) (u : S') (a a₁ : S) (y : S'), IsUnit (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) u) ∧
      L.Φ f₀ ^ m * u - L.Φ a₁ ∈ Ideal.span {C'.definingEquation p} ∧
      L.Φ f₀ ^ m * u * (s' - C'.monomial ^ N * y) - L.Φ a ∈ Ideal.span {C'.definingEquation p} ∧
      ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p)) →
        (untiltNorm V (j (C.definingEquation p)) (j a) : ℝ) ≤ (⨆ f ∈ T, (untiltNorm V (j (C.definingEquation p)) (j f) : ℝ)) ^ m ∧
        (untiltNorm V (j (C.definingEquation p)) (j a₁) : ℝ) ≤ (⨆ f ∈ T, (untiltNorm V (j (C.definingEquation p)) (j f) : ℝ)) ^ m) →
    (∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      IsLift V C' j' τ' → IsFormalExpansionMap C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * E i) →
      jacobianDet E = j' Del) →
    (∀ (j j'' : S →+* WittVector p O) (τ₀ τ₀'' : Fin n → O), IsLift V C j τ₀ → IsLift V C j'' τ₀'' →
      IsDistinguished V (j (C.definingEquation p)) →
      IsDistinguished V (j'' (C.definingEquation p)) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C j j''
        (fun i => if i ∈ I then (untiltNorm V (j (C.definingEquation p)) (j (∏ l, C.coord l ^ γ l)) : ℝ) else 1) →
      (⨆ f ∈ T, (untiltNorm V (j'' (C.definingEquation p)) (j'' f) : ℝ)) = ⨆ f ∈ T, (untiltNorm V (j (C.definingEquation p)) (j f) : ℝ)) →
    (∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
      (⨆ f ∈ T, (untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ f)) : ℝ)) = untiltNorm V (j' (C'.definingEquation p)) (j' (∏ l, C'.coord l ^ δ l))) →
    NormBoundOnPolydiscOfMemSpan V C C' L f₀ γ I →
    ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
      untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ I.card ≤ untiltNorm V (j' (C'.definingEquation p)) (j' Del)

def JacobianSectionOfPolydisc (V : PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (Del : S') (T : Finset S) (γ : Fin n → ℕ)
    (I : Finset (Fin n)) (δ : Fin n → ℕ) (f₀ : S),
    (∀ l, l ∉ C'.xs → δ l = 0) →
    f₀ ∈ T → (∀ f ∈ T, ∃ c : S', L.Φ f - L.Φ f₀ * c ∈ Ideal.span {C'.definingEquation p}) →
    (∀ (s' : S') (N : ℕ), ∃ (m : ℕ) (u : S') (a a₁ : S) (y : S'), IsUnit (Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) u) ∧
      L.Φ f₀ ^ m * u - L.Φ a₁ ∈ Ideal.span {C'.definingEquation p} ∧
      L.Φ f₀ ^ m * u * (s' - C'.monomial ^ N * y) - L.Φ a ∈ Ideal.span {C'.definingEquation p} ∧
      ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p)) →
        (untiltNorm V (j (C.definingEquation p)) (j a) : ℝ) ≤ (⨆ f ∈ T, (untiltNorm V (j (C.definingEquation p)) (j f) : ℝ)) ^ m ∧
        (untiltNorm V (j (C.definingEquation p)) (j a₁) : ℝ) ≤ (⨆ f ∈ T, (untiltNorm V (j (C.definingEquation p)) (j f) : ℝ)) ^ m) →
    (∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      IsLift V C' j' τ' → IsFormalExpansionMap C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * E i) →
      jacobianDet E = j' Del) →
    (∀ (j j'' : S →+* WittVector p O) (τ₀ τ₀'' : Fin n → O), IsLift V C j τ₀ → IsLift V C j'' τ₀'' →
      IsDistinguished V (j (C.definingEquation p)) →
      IsDistinguished V (j'' (C.definingEquation p)) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C j j''
        (fun i => if i ∈ I then (untiltNorm V (j (C.definingEquation p)) (j (∏ l, C.coord l ^ γ l)) : ℝ) else 1) →
      (⨆ f ∈ T, (untiltNorm V (j'' (C.definingEquation p)) (j'' f) : ℝ)) = ⨆ f ∈ T, (untiltNorm V (j (C.definingEquation p)) (j f) : ℝ)) →
    (∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
      (⨆ f ∈ T, (untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ f)) : ℝ)) = untiltNorm V (j' (C'.definingEquation p)) (j' (∏ l, C'.coord l ^ δ l))) →
    NormBoundOnPolydiscOfMemSpan V C C' L f₀ γ I →
    ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), IsLift V C' j' τ' → IsDistinguished V (j' (C'.definingEquation p)) →
    ∀ (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
      (ρ : Fin n → O),
      IsFormalExpansionMap C (j'.comp L.Φ) J → J (C.definingEquation p) = distinguishedPowerSeries π₀ h → V.v π₀ < 1 → (∀ i, ρ i ≠ 0) →
      (∀ i, V.v (ρ i) = if i ∈ I then untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) else 1) →
      ∃ σ : S' →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)}),
        (∀ s, σ (L.Φ s) = Ideal.Quotient.mk _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J s))) ∧ σ (C'.definingEquation p) = 0 ∧
        (∀ (s' : S') (g : MvPowerSeries (Fin n) (WittVector p O)), Ideal.Quotient.mk _ g = σ s' →
          MvPowerSeries.constantCoeff g - j' s' ∈ Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)}) ∧
        (∀ i ∈ C'.xs, ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
          (g : MvPowerSeries (Fin n) (WittVector p O)),
          IsOpenUnitBallPoint V ε ψ → Ideal.Quotient.mk _ g = σ (C'.coord i) →
          untiltNorm V (ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h))) (ψ g - j' (C'.coord i)) ≤ V.v (τ' i))

end

section
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis MvPowerSeries NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TeichmullerMonomialUnits Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.AdicSectionValue Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltNormRescaling

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem jacobianSectionOfPolydisc (V : PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] :
    JacobianSectionOfPolydisc V n S S' := by
  classical
  intro _hAC C C' L _Del T γ I δ f₀ hδ h1 h2 h3 _hDel h5 h6 hII j' τ' hL hD J π₀ h ρ hJ hJFF hπ hρ0 hρv
  have hdom := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  obtain ⟨⟨J', hJ'⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S' C' j'
  obtain ⟨⟨τ, hLj, -⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.logLiftFormalExpansionFunctorial V n n S S' C C' L j' τ' J' J hL hJ' hJ
  have hDj : IsDistinguished V ((j'.comp L.Φ) (C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (isDistinguishedSubTeichmuller V) C _ τ hLj
  have hspan : Ideal.span {(j'.comp L.Φ) (C.definingEquation p)} = Ideal.span {j' (C'.definingEquation p)} := by
    rw [RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]; exact Ideal.span_singleton_mul_left_unit (L.v_unit.map j') _
  have hcong : ∀ x, untiltNorm V (j' (L.Φ (C.definingEquation p))) x = untiltNorm V (j' (C'.definingEquation p)) x := untiltNorm_congr_span V hspan
  have hcc : constantCoeff (distinguishedPowerSeries π₀ h) = (j'.comp L.Φ) (C.definingEquation p) := by rw [← hJFF, hJ.1]
  obtain ⟨hT, hmul, hadd, -, hzero, hle1, hcg, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hDj
  have hmemI : ∀ s', s' ∈ Ideal.span {C'.definingEquation p} → j' s' ∈ Ideal.span {(j'.comp L.Φ) (C.definingEquation p)} := by
    intro s' hs
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [hspan, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hTle : ∀ f ∈ T, untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) f) ≤
      untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) f₀) := by
    intro f hf
    obtain ⟨c, hc⟩ := h2 f hf
    have e := hcg ((j'.comp L.Φ) f) ((j'.comp L.Φ) f₀ * j' c) (by
      have := hmemI _ hc; rwa [map_sub, map_mul] at this)
    rw [e, hmul]; exact mul_le_of_le_one_right (by positivity) (hle1 _)
  have hsup : (⨆ f ∈ T, (untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) f) : ℝ)) =
      untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) f₀) := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.iSup_mem_eq_of_forall_le T _ f₀ h1 hTle
  have hf0pos : untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) f₀) ≠ 0 := by
    have e6 := h6 j' τ' hL hD
    have e6' : (⨆ f ∈ T, (untiltNorm V (j' (C'.definingEquation p)) (j' (L.Φ f)) : ℝ)) =
        ⨆ f ∈ T, (untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) f) : ℝ) := by
      simp only [RingHom.comp_apply, hcong]
    rw [e6', hsup] at e6
    obtain ⟨w, hw, hwe⟩ := exists_isUnit_prod_coord_pow_eq_teichmuller_mul V C' j' τ' hL δ hδ
    obtain ⟨hT', hmul', -, -, -, -, -, -, -, hunit', -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hD
    rw [hwe, hmul', hT', hunit' w hw, mul_one] at e6
    intro h0
    rw [h0] at e6
    have : V.v (∏ l, τ' l ^ δ l) = 0 := by exact_mod_cast e6.symm
    exact prod_pow_ne_zero_of_isLift V C' j' τ' hL δ hδ (V.eq_zero _ this)
  obtain ⟨c, hcv⟩ := V.exists_val _ (pos_iff_ne_zero.2 hf0pos) (hle1 _)
  have hc0 : c ≠ 0 := fun h0 => hf0pos (by rw [← hcv, h0, map_zero])
  set π₁ : O := ∏ i, τ i ^ C.α i with hπ₁
  have hπ₁0 : π₁ ≠ 0 := hLj.2.1
  have hπ₁1 : V.v π₁ < 1 := hLj.2.2
  have hXnorm : ∀ (j'' : S →+* WittVector p O), IsLift V C j'' τ → IsDistinguished V (j'' (C.definingEquation p)) →
      untiltNorm V (j'' (C.definingEquation p)) (j'' C.monomial) = V.v π₁ := by
    intro j'' hl hd
    obtain ⟨W, hW, hWe⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_isUnit_monomial_eq_teichmuller_prod_mul hl
    obtain ⟨hT'', hmul'', -, -, -, -, -, -, -, hunit'', -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hd
    rw [hWe, hmul'', hT'', hunit'' W hW, mul_one]
  let R := MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)}
  let κ : S →+* R := (Ideal.Quotient.mk _).comp ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ).comp J)
  let z : R := Ideal.Quotient.mk (Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)})
    (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p c))
  let ϖ : R := Ideal.Quotient.mk (Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)})
    (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p π₁))
  have hz : ∀ x, z * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries]
    exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.mem_span_distinguishedPowerSeries_of_algebraMap_mul_mem V π₀ c _ y hπ hc0 hx
  let r : Fin n → ℝ := fun i =>
    if i ∈ I then (untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) (∏ l, C.coord l ^ γ l)) : ℝ) else 1
  have hr : ∀ i, (V.v (ρ i) : ℝ) = r i := by
    intro i
    simp only [r]
    rw [hρv i]
    split_ifs with hi
    · simp only [RingHom.comp_apply, hcong]
    · simp
  have hwin : ∀ (a : S) (B : O), B ≠ 0 → (∀ j'' : S →+* WittVector p O, IsLift V C j'' τ →
      IsDistinguished V (j'' (C.definingEquation p)) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C (j'.comp L.Φ) j'' r → untiltNorm V (j'' (C.definingEquation p)) (j'' a) ≤ V.v B) →
      ∃ q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J a) - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p B) * q ∈ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)} := by
    intro a B hB ha
    obtain ⟨q, hq⟩ := exists_sub_teichmuller_pow_mul_mem_span_of_untiltNorm_le V π₀ B h (J a) ρ 1 hπ hB (fun ε ψ hψ => by
      have := untiltNorm_rescale_le_of_forall_inOpenPolydiscUntilt V C (j'.comp L.Φ) τ hLj J hJ r ρ hρ0 hr a (V.v B) ha ε ψ hψ
      rw [hJFF] at this; rwa [pow_one])
    exact ⟨q, by rwa [pow_one] at hq⟩
  have hpolyT : ∀ j'' : S →+* WittVector p O, IsLift V C j'' τ → IsDistinguished V (j'' (C.definingEquation p)) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C (j'.comp L.Φ) j'' r →
      (⨆ f ∈ T, (untiltNorm V (j'' (C.definingEquation p)) (j'' f) : ℝ)) = V.v c := by
    intro j'' hl hd hin
    rw [h5 (j'.comp L.Φ) j'' τ τ hLj hl hDj hd hin, hsup, hcv]
  have hf0le : ∀ j'' : S →+* WittVector p O, IsLift V C j'' τ → IsDistinguished V (j'' (C.definingEquation p)) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) C (j'.comp L.Φ) j'' r → untiltNorm V (j'' (C.definingEquation p)) (j'' f₀) ≤ V.v c := by
    intro j'' hl hd hin
    have := le_biSup_of_mem T (fun f => untiltNorm V (j'' (C.definingEquation p)) (j'' f)) f₀ h1
    rw [hpolyT j'' hl hd hin] at this
    exact_mod_cast this
  have hwinm : ∀ (a : S) (m : ℕ), (∀ (j'' : S →+* WittVector p O) (τ'' : Fin n → O), IsLift V C j'' τ'' →
      IsDistinguished V (j'' (C.definingEquation p)) →
      (untiltNorm V (j'' (C.definingEquation p)) (j'' a) : ℝ) ≤ (⨆ f ∈ T, (untiltNorm V (j'' (C.definingEquation p)) (j'' f) : ℝ)) ^ m) →
      ∃ q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J a) - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p c) ^ m * q ∈ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)} := by
    intro a m ha
    obtain ⟨q, hq⟩ := hwin a (c ^ m) (pow_ne_zero m hc0) (fun j'' hl hd hin => by
      have e := ha j'' τ hl hd
      rw [hpolyT j'' hl hd hin] at e
      rw [map_pow]; exact_mod_cast e)
    exact ⟨q, by rwa [map_pow, map_pow] at hq⟩
  have hpowN : ∀ (x : WittVector p O) (m : ℕ), untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) (x ^ m) =
      untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) x ^ m := by
    intro x m
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact hunit 1 isUnit_one
    | succ m ih => rw [pow_succ, hmul, ih, pow_succ]
  have hdata : ∀ s' N, ∃ (D : SectionApproxData L.Φ κ (C'.definingEquation p) (L.Φ f₀) C'.monomial z s' N)
      (q q₁ : MvPowerSeries (Fin n) (WittVector p O))
      (β : S'), D.q = Ideal.Quotient.mk _ q ∧ D.q₁ = Ideal.Quotient.mk _ q₁ ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J D.a) - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p c) ^ D.m * q ∈ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)} ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J D.a₁) - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p c) ^ D.m * q₁ ∈ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)} ∧
      untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) D.a₁) = V.v c ^ D.m ∧
      L.Φ D.a - L.Φ D.a₁ * s' - β * (L.Φ f₀ ^ D.m * C'.monomial ^ N) ∈ Ideal.span {C'.definingEquation p} := by
    intro s' N
    obtain ⟨m, u, a, a₁, y, hu, hua₁, hua, hnorm⟩ := h3 s' N
    obtain ⟨q, hq⟩ := hwinm a m (fun j'' τ'' hl hd => (hnorm j'' τ'' hl hd).1)
    obtain ⟨q₁, hq₁⟩ := hwinm a₁ m (fun j'' τ'' hl hd => (hnorm j'' τ'' hl hd).2)
    have hn₁ : untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) ((j'.comp L.Φ) a₁) = V.v c ^ m := by
      obtain ⟨U, hU⟩ := hu
      obtain ⟨v', hv'⟩ := Ideal.Quotient.mk_surjective (↑U⁻¹ : S' ⧸ Ideal.span {C'.definingEquation p})
      have k1 : Ideal.Quotient.mk (Ideal.span {C'.definingEquation p}) (u * v') = Ideal.Quotient.mk _ 1 := by
        rw [map_mul, hv', ← hU, Units.mul_inv, map_one]
      have k2 := hmemI _ (Ideal.Quotient.eq.1 k1)
      rw [map_sub, map_mul, map_one] at k2
      have e1 := hcg _ _ k2
      rw [hmul, hunit 1 isUnit_one] at e1
      have hu1 : untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) (j' u) = 1 := by
        refine le_antisymm (hle1 _) ?_
        calc (1 : ℝ≥0) = untiltNorm V _ (j' u) * untiltNorm V _ (j' v') := e1.symm
          _ ≤ untiltNorm V _ (j' u) * 1 := mul_le_mul_of_nonneg_left (hle1 _) (by positivity)
          _ = _ := mul_one _
      have k3 := hmemI _ hua₁
      rw [map_sub, map_mul, map_pow] at k3
      have e2 := hcg _ _ k3
      rw [hmul, hpowN, hu1, mul_one] at e2
      rw [hcv]; exact e2.symm
    obtain ⟨k1, hk1⟩ := Ideal.mem_span_singleton'.1 hua
    obtain ⟨k2, hk2⟩ := Ideal.mem_span_singleton'.1 hua₁
    refine ⟨⟨m, a, a₁, Ideal.Quotient.mk _ q, Ideal.Quotient.mk _ q₁,
      isUnit_quotient_mk_of_untiltNorm_eq_pow V π₀ c h (J a₁) q₁ ρ m hπ hc0 hq₁ (by rw [hcc, hJ.1]; exact hn₁), ?_, ?_, ?_, ?_⟩,
      q, q₁, -(u * y), rfl, rfl, hq, hq₁, hn₁, ?_⟩
    · exact Ideal.mem_span_pair.2 ⟨-k1 + k2 * s', -(u * y), by linear_combination (-1 : S') * hk1 + s' * hk2⟩
    · exact Ideal.mem_span_pair.2 ⟨-k2, u, by linear_combination (-1 : S') * hk2⟩
    · show Ideal.Quotient.mk (Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)})
          (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p c)) ^ m *
        Ideal.Quotient.mk _ q = Ideal.Quotient.mk _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J a))
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq, ← neg_sub]; exact Submodule.neg_mem _ hq
    · show Ideal.Quotient.mk (Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)})
          (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p c)) ^ m *
        Ideal.Quotient.mk _ q₁ = Ideal.Quotient.mk _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J a₁))
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq, ← neg_sub]; exact Submodule.neg_mem _ hq₁
    · exact Ideal.mem_span_singleton'.2 ⟨-k1 + k2 * s', by linear_combination (-1 : S') * hk1 + s' * hk2⟩
  have hd : ∀ s' N, Nonempty (SectionApproxData L.Φ κ (C'.definingEquation p) (L.Φ f₀) C'.monomial z s' N) :=
    fun s' N => (hdata s' N).elim fun D _ => ⟨D⟩
  have hpull : ∀ (e : S) (M N : ℕ), L.Φ e ∈ Ideal.span ({C'.definingEquation p, L.Φ f₀ ^ M * C'.monomial ^ N} : Set S') →
      ∃ r', κ e = z ^ M * ϖ ^ N * r' := by
    intro e M N he
    have hB : c ^ M * π₁ ^ N ≠ 0 := mul_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero _ hπ₁0)
    obtain ⟨q, hq⟩ := hwin e (c ^ M * π₁ ^ N) hB (fun j'' hl hd hin => by
      have k := hII j' τ' hL hD j'' τ hl hd hin e M N he
      rw [hXnorm j'' hl hd] at k
      refine k.trans ?_
      rw [map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hf0le j'' hl hd hin) M) (by positivity))
    refine ⟨Ideal.Quotient.mk _ q, ?_⟩
    show Ideal.Quotient.mk _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J e)) = _
    rw [Ideal.Quotient.eq.2 hq]
    simp only [z, ϖ, map_mul, map_pow]
  have hRc : IsAdicComplete (Ideal.span {ϖ}) R := by
    refine isAdicComplete_quotient_span_distinguished V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)) ?_ π₁ hπ₁0 hπ₁1
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_rescaleByPolyradius, hcc]; exact hDj
  obtain ⟨σ, hσΦ, hσI, hσspec⟩ := exists_ringHom_section_of_isAdicComplete L.Φ κ (C'.definingEquation p) (L.Φ f₀) C'.monomial z ϖ hz hpull hd
  have hccl : ∀ (s' : S') (g : MvPowerSeries (Fin n) (WittVector p O)), Ideal.Quotient.mk _ g = σ s' →
      constantCoeff g - j' s' ∈ Ideal.span {(j'.comp L.Φ) (C.definingEquation p)} := by
    intro s' g hg
    rw [← hzero]
    refine eq_zero_of_forall_le_pow_of_lt_one hπ₁1 fun N => ?_
    obtain ⟨D, q, q₁, β, hDq, hDq₁, hq, hq₁, hn₁, hrel⟩ := hdata s' N
    have hs := hσspec s' N D
    rw [← hg, hDq, hDq₁, Ideal.mem_span_singleton'] at hs
    obtain ⟨k, hk⟩ := hs
    obtain ⟨K, rfl⟩ := Ideal.Quotient.mk_surjective k
    have hk' : K * algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p π₁) ^ N - (g * q₁ - q) ∈
        Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)} := by
      rw [← Ideal.Quotient.eq, map_mul, map_pow, map_sub, map_mul]; exact hk
    have k1 : constantCoeff K * WittVector.teichmuller p π₁ ^ N -
        (constantCoeff g * constantCoeff q₁ - constantCoeff q) ∈
        Ideal.span {(j'.comp L.Φ) (C.definingEquation p)} := by
      have := constantCoeff_mem_span_singleton hk'
      simpa only [map_sub, map_mul, map_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_rescaleByPolyradius, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_algebraMap, hcc]
        using this
    have k2 : (j'.comp L.Φ) D.a - WittVector.teichmuller p c ^ D.m * constantCoeff q ∈
        Ideal.span {(j'.comp L.Φ) (C.definingEquation p)} := by
      have := constantCoeff_mem_span_singleton hq
      simpa only [map_sub, map_mul, map_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_rescaleByPolyradius, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_algebraMap, hcc,
        hJ.1] using this
    have k3 : (j'.comp L.Φ) D.a₁ - WittVector.teichmuller p c ^ D.m * constantCoeff q₁ ∈
        Ideal.span {(j'.comp L.Φ) (C.definingEquation p)} := by
      have := constantCoeff_mem_span_singleton hq₁
      simpa only [map_sub, map_mul, map_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_rescaleByPolyradius, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_algebraMap, hcc,
        hJ.1] using this
    have k4 : (j'.comp L.Φ) D.a - (j'.comp L.Φ) D.a₁ * j' s' - j' β * (j' (L.Φ f₀) ^ D.m * j' C'.monomial ^ N) ∈
        Ideal.span {(j'.comp L.Φ) (C.definingEquation p)} := by
      have := hmemI _ hrel
      simpa only [map_sub, map_mul, map_pow, RingHom.comp_apply] using this
    have q1 := Ideal.Quotient.eq_zero_iff_mem.2 k1
    have q2 := Ideal.Quotient.eq_zero_iff_mem.2 k2
    have q3 := Ideal.Quotient.eq_zero_iff_mem.2 k3
    have q4 := Ideal.Quotient.eq_zero_iff_mem.2 k4
    simp only [map_sub, map_mul, map_pow] at q1 q2 q3 q4
    have key : (constantCoeff g - j' s') * (j'.comp L.Φ) D.a₁ -
        (WittVector.teichmuller p c ^ D.m * (WittVector.teichmuller p π₁ ^ N * constantCoeff K) +
          j' β * ((j' (L.Φ f₀)) ^ D.m * (j' C'.monomial) ^ N)) ∈
        Ideal.span {(j'.comp L.Φ) (C.definingEquation p)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, map_mul, map_add, map_pow]
      linear_combination (Ideal.Quotient.mk (Ideal.span {(j'.comp L.Φ) (C.definingEquation p)}) (constantCoeff g)) * q3 -
        (Ideal.Quotient.mk (Ideal.span {(j'.comp L.Φ) (C.definingEquation p)}) (WittVector.teichmuller p c)) ^ D.m * q1 - q2 + q4
    have hkey := hcg _ _ key
    rw [hmul, hn₁] at hkey
    have hb1 : untiltNorm V ((j'.comp L.Φ) (C.definingEquation p))
        (WittVector.teichmuller p c ^ D.m * (WittVector.teichmuller p π₁ ^ N * constantCoeff K)) ≤
        V.v c ^ D.m * V.v π₁ ^ N := by
      rw [hmul, hmul, hpowN, hpowN, hT, hT]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (hle1 _)) (by positivity)
    have hF : untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) (j' (L.Φ f₀)) = V.v c := hcv.symm
    have hX' : untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) (j' C'.monomial) = V.v π₁ := by
      have e5 : (j'.comp L.Φ) C.monomial = j' C'.monomial * j' L.wπ := by
        show j' (L.Φ C.monomial) = _
        rw [StrictLogChart.monomial, L.hπ, map_mul, StrictLogChart.monomial]
      have h0 := hXnorm (j'.comp L.Φ) hLj hDj
      rw [e5, hmul, hunit _ (L.wπ_unit.map j'), mul_one] at h0
      exact h0
    have hb2 : untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) (j' β * ((j' (L.Φ f₀)) ^ D.m * (j' C'.monomial) ^ N)) ≤
        V.v c ^ D.m * V.v π₁ ^ N := by
      rw [hmul, hmul, hpowN, hpowN, hF, hX']
      exact mul_le_of_le_one_left (by positivity) (hle1 _)
    have hsum := (hadd _ _).trans (max_le hb1 hb2)
    rw [← hkey] at hsum
    have hcm : 0 < V.v c ^ D.m := pow_pos (pos_iff_ne_zero.2 fun h0 => hc0 (V.eq_zero _ h0)) _
    rw [mul_comm (V.v c ^ D.m)] at hsum
    exact le_of_mul_le_mul_right hsum hcm
  refine ⟨σ, hσΦ, hσI _ (Ideal.mem_span_singleton_self _), fun s' g hg => by rw [hcc]; exact hccl s' g hg, ?_⟩
  intro i hi ε ψ g hψ hg
  have hα : 1 ≤ C'.α i := C'.α_pos i hi
  obtain ⟨g', hg'⟩ := Ideal.Quotient.mk_surjective
    (σ (C'.coord i ^ (C'.α i - 1) * (∏ l ∈ Finset.univ.erase i, C'.coord l ^ C'.α l) * L.wπ))
  have hprod : C'.coord i * (C'.coord i ^ (C'.α i - 1) * (∏ l ∈ Finset.univ.erase i, C'.coord l ^ C'.α l) * L.wπ) =
      L.Φ (∏ l, C.coord l ^ C.α l) := by
    rw [L.hπ, ← Finset.mul_prod_erase Finset.univ (fun l => C'.coord l ^ C'.α l) (Finset.mem_univ i)]
    have e : C'.coord i ^ C'.α i = C'.coord i * C'.coord i ^ (C'.α i - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]; ring
  have hmk : Ideal.Quotient.mk (Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)}) (g * g') =
      Ideal.Quotient.mk (Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)})
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (J (∏ l, C.coord l ^ C.α l))) := by
    rw [map_mul, hg, hg', ← map_mul, hprod]; exact hσΦ _
  obtain ⟨W, hW, hWe⟩ := exists_isUnit_formalExpansion_prod_coord_pow_exponent V C (j'.comp L.Φ) τ hLj J hJ
  rw [hWe, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ).map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_algebraMap] at hmk
  have hmem := Ideal.Quotient.eq.1 hmk
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries] at hmem
  obtain ⟨hmc, -⟩ := ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst V n π₀ (∏ l, τ l ^ C.α l) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ h) g g'
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ W) hπ hLj.2.1 (hW.map _) hmem ε ψ hψ
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries]
  have hξψ : IsDistinguished V (ψ (distinguishedPowerSeries π₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ h))) := by
    rw [OpenUnitBallEvaluation.map_distinguishedPowerSeries]; exact isDistinguishedSubTeichmuller V _ _ hπ
  obtain ⟨w, hw, he⟩ := hL.1 i hi
  refine (SchwarzConstantTerm.untiltNorm_sub_le (ChartDistanceProperties.untiltNormIsValuation V) hξψ _ _).trans (max_le ?_ ?_)
  · rw [hmc, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.rescaleByPolyradius_distinguishedPowerSeries, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PolyradiusRescaling.constantCoeff_rescaleByPolyradius, hcc, hcg _ _ (hccl _ g hg), he,
      hmul, hT, hunit w hw, mul_one]
  · obtain ⟨hTψ, hmulψ, -, -, -, -, -, -, -, hunitψ, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hξψ
    rw [he, hmulψ, hTψ, hunitψ w hw, mul_one]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
