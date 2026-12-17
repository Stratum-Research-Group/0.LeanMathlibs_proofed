import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.PolydiscNormBound
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValueLeLiftsGivenEvalSeminorm.UntiltValuationLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UnitMulMonomialOfNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UnitMulMonomialOfNormBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialExponents
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.CenteredValuationBound
section
open NNReal IsLocalRing
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.prod_orderEmbOfFin_eq_prod_finset {M : Type*} [CommMonoid M] {n : ℕ} (xs : Finset (Fin n)) (g : Fin n → M) :
    ∏ i : Fin xs.card, g (xs.orderEmbOfFin rfl i) = ∏ l ∈ xs, g l := by
  rw [← Finset.prod_coe_sort xs]
  exact Fintype.prod_equiv (xs.orderIsoOfFin rfl).toEquiv _ _ (fun i => by simp [Finset.coe_orderIsoOfFin_apply])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.prod_pow_eq_prod_over_support {M : Type*} [CommMonoid M] {n : ℕ} (xs : Finset (Fin n)) (f : Fin n → M) (b : Fin n → ℕ)
    (hb : ∀ l, l ∉ xs → b l = 0) :
    ∏ l, f l ^ b l = ∏ i : Fin xs.card, f (xs.orderEmbOfFin rfl i) ^ b (xs.orderEmbOfFin rfl i) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.prod_orderEmbOfFin_eq_prod_finset xs (fun l => f l ^ b l)]
  symm
  exact Finset.prod_subset (Finset.subset_univ _) (fun l _ hl => by rw [hb l hl, pow_zero])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport {n : ℕ} (xs : Finset (Fin n)) (μ : Fin xs.card → ℕ) : Fin n → ℕ :=
  fun l => if h : l ∈ xs then μ ((xs.orderIsoOfFin rfl).symm ⟨l, h⟩) else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.orderEmbOfFin_orderIsoOfFin_symm {n : ℕ} (xs : Finset (Fin n)) {l : Fin n} (hl : l ∈ xs) :
    xs.orderEmbOfFin rfl ((xs.orderIsoOfFin rfl).symm ⟨l, hl⟩) = l := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport_orderEmbOfFin {n : ℕ} (xs : Finset (Fin n)) (μ : Fin xs.card → ℕ) (i : Fin xs.card) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport xs μ (xs.orderEmbOfFin rfl i) = μ i := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport
  rw [dif_pos (Finset.orderEmbOfFin_mem xs rfl i)]
  congr 1
  apply (xs.orderIsoOfFin rfl).symm_apply_eq.2
  exact Subtype.ext (by simp [Finset.coe_orderIsoOfFin_apply])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport_of_not_mem {n : ℕ} (xs : Finset (Fin n)) (μ : Fin xs.card → ℕ) (l : Fin n) (hl : l ∉ xs) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport xs μ l = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport; rw [dif_neg hl]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.unit_in_of_isUnit {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {R : Subalgebra Λ K} (x : R)
    (hx : IsUnit x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x : K) := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have h1 : (x : K) * (y : K) = 1 := by rw [← Subalgebra.coe_mul, hy]; rfl
  refine ⟨x.2, fun h0 => ?_, ?_⟩
  · rw [h0, zero_mul] at h1; exact zero_ne_one h1
  · rw [inv_eq_of_mul_eq_one_right h1]; exact y.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.centered_valuation_bound (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {Λ K : Type u} [CommRing Λ] [Field K]
    [Algebra Λ K] [FaithfulSMul Λ K] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hVar : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ)
    {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (A' : Subalgebra Λ K) (σ' : S' →+* A')
    (R : Subalgebra Λ K) (z : Ideal S')
    (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A') (hRA : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A') (hsurj : Function.Surjective σ')
    (hker : RingHom.ker σ' = Ideal.span {C'.equation p})
    (hiff : ∀ a : A', (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔ ∃ s ∈ z, σ' s = a) (hxα : (∏ l, C'.coord l ^ C'.α l) ∈ z)
    (hAR : A' ≤ R) (hloc : IsLocalRing R) (hreg : IsRegularLocalRing R)
    (hrsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => (⟨((σ' (C'.coord (C'.xs.orderEmbOfFin rfl i)) : A') : K),
      hAR (σ' (C'.coord (C'.xs.orderEmbOfFin rfl i))).2⟩ : R)))
    (G wπ Del : S') (r₀ k : ℕ) (hr₀ : 1 ≤ r₀) (hwπ : IsUnit wπ) (hG : G ^ r₀ = (∏ l, C'.coord l ^ C'.α l) * wπ)
    (hle : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' G) ^ k ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' Del)) :
    ∃ (μ : Fin n → ℕ) (h₀ u₀ d : S'), h₀ ∉ z ∧ u₀ ∉ z ∧ Del * h₀ = (∏ l, C'.coord l ^ μ l) * u₀ + C'.equation p * d ∧
      (∀ l, l ∉ C'.xs → μ l = 0) ∧ ∀ l ∈ C'.xs, ∃ g : ℕ, C'.α l = r₀ * g ∧ μ l ≤ k * g := by
  classical
  set s := C'.xs.card with hs
  set e := C'.xs.orderEmbOfFin rfl with he
  let φ : S' →+* R := (Subalgebra.inclusion hAR).toRingHom.comp σ'
  set xR : Fin s → R := fun i => φ (C'.coord (e i)) with hxR
  have hrsp' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters xR := hrsp
  have : IsDomain R := _root_.IsRegularLocalRing.isDomain R
  obtain ⟨hpr, hnd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters xR hrsp'
  have hmono : ∀ b : Fin n → ℕ, (∀ l, l ∉ C'.xs → b l = 0) → φ (∏ l, C'.coord l ^ b l) = ∏ i, xR i ^ b (e i) := by
    intro b hb; rw [map_prod]; simp_rw [map_pow]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.prod_pow_eq_prod_over_support C'.xs _ b hb
  have hG' : φ G ^ r₀ = (∏ i, xR i ^ C'.α (e i)) * φ wπ := by
    rw [← map_pow, hG, map_mul, hmono _ C'.α_zero]
  have hwu : IsUnit (φ wπ) := hwπ.map φ
  have hdvd : φ G ∣ ∏ i, xR i ^ C'.α (e i) := by
    have h1 : φ G ∣ (∏ i, xR i ^ C'.α (e i)) * φ wπ := hG' ▸ dvd_pow_self _ (by omega)
    exact (hwu.dvd_mul_right).1 h1
  obtain ⟨γ', w₁, hw₁, hGe, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial R s xR (fun i => C'.α (e i)) (φ G) hrsp' hdvd
  set v₁ := hw₁.unit with hv₁
  have hr : (fun i => r₀ * γ' i) = fun i => C'.α (e i) := by
    have e1 : (w₁ * ∏ i, xR i ^ γ' i) ^ r₀ = (∏ i, xR i ^ C'.α (e i)) * φ wπ := hGe ▸ hG'
    have h3 : ∏ i, xR i ^ (r₀ * γ' i) = (∏ i, xR i ^ γ' i) ^ r₀ := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
    have h2 : (∏ i, xR i ^ (r₀ * γ' i)) = (φ wπ * (((v₁⁻¹ : Rˣ) : R) ^ r₀)) * ∏ i, xR i ^ C'.α (e i) := by
      have hvw : ((v₁⁻¹ : Rˣ) : R) * w₁ = 1 := by rw [hv₁]; exact hw₁.val_inv_mul
      calc (∏ i, xR i ^ (r₀ * γ' i)) = (((v₁⁻¹ : Rˣ) : R) * w₁) ^ r₀ * (∏ i, xR i ^ γ' i) ^ r₀ := by
            rw [hvw, one_pow, one_mul, h3]
        _ = ((v₁⁻¹ : Rˣ) : R) ^ r₀ * (w₁ * ∏ i, xR i ^ γ' i) ^ r₀ := by ring
        _ = _ := by rw [e1]; ring
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.exponents_eq_of_prod_pow_eq_unit_mul xR hpr hnd _ _ _ rfl _ (hwu.mul ((Units.isUnit _).pow r₀)) h2
  have hσne : ∀ i ∈ C'.xs, ((σ' (C'.coord i) : A') : K) ≠ 0 := by
    intro i hi h0
    apply (hpr ((C'.xs.orderIsoOfFin rfl).symm ⟨i, hi⟩)).ne_zero
    apply Subtype.ext
    show ((σ' (C'.coord (e ((C'.xs.orderIsoOfFin rfl).symm ⟨i, hi⟩))) : A') : K) = 0
    rw [he, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.orderEmbOfFin_orderIsoOfFin_symm C'.xs hi]; exact h0
  have hπN : ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R := (hiff _).2 ⟨_, hxα, rfl⟩
  have hval := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untilt_valuation_lifts V Λ hF1 hAC K n S' C' A' σ' R (G ^ k) Del hsurj hker hRA hσne hπN
    (fun j' τ' hj hd => by rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_pow V hd]; exact hle j' τ' hj hd)
  have hU1 : ∀ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ K, w.IsCentredAt R → ∀ x : R, IsUnit x → w.v (x : K) = 1 := by
    intro w hc x hx
    obtain ⟨h1, h2⟩ := hc.2 x x.2
    exact le_antisymm h1 (not_lt.1 (fun h => (h2.1 h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.unit_in_of_isUnit x hx)))
  have hw : ∀ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ K, w.R = ⊤ → w.IsCentredAt R →
      w.v ((∏ i, xR i ^ (k * γ' i) : R) : K) ≤ w.v ((φ Del : R) : K) := by
    intro w hwt hc
    have hv := hval w hwt hc
    have e2 : ((σ' (G ^ k) : A') : K) = ((w₁ ^ k : R) : K) * ((∏ i, xR i ^ (k * γ' i) : R) : K) := by
      rw [← Subalgebra.coe_mul]
      show ((φ (G ^ k) : R) : K) = _
      have hprod : (∏ i, xR i ^ γ' i) ^ k = ∏ i, xR i ^ (k * γ' i) := by
        rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
      rw [map_pow, hGe, mul_pow, hprod]
    have hmem : ∀ x : K, x ∈ w.R := fun x => by rw [hwt]; exact Algebra.mem_top
    rw [e2, w.mul _ (hmem _) _ (hmem _), hU1 w hc _ (hw₁.pow k), one_mul] at hv
    exact hv
  obtain ⟨μR, u, hu, hDel, hμ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.isUnitMulMonomialOfNormGe_of_valuativeCriterion Λ hVT K (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A') R (hVar.spec_var hch) hRA hloc hreg s xR
    (fun i => k * γ' i) (φ Del) hrsp' hw
  obtain ⟨q, hq, hqU, -, hloc'⟩ := hB.atPrime hAR hRA
  let _ : Algebra A' R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective q.primeCompl u
  have hab' : IsLocalization.mk' R a b = u := hab
  have hspec := IsLocalization.mk'_spec R a b
  rw [hab'] at hspec
  have hbU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((b : A') : K) := by
    by_contra hn; exact b.2 ((hqU b).2 hn)
  have haU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((a : A') : K) := by
    have : IsUnit (algebraMap A' R a) := by
      rw [← hspec]; refine hu.mul ?_
      have hbu := hbU
      refine isUnit_iff_exists_inv.2 ⟨⟨((b : A') : K)⁻¹, hbu.2.2⟩, Subtype.ext ?_⟩
      show ((b : A') : K) * ((b : A') : K)⁻¹ = 1
      exact mul_inv_cancel₀ hbu.2.1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.unit_in_of_isUnit _ this
  obtain ⟨h₀, hh₀⟩ := hsurj b
  obtain ⟨u₀, hu₀⟩ := hsurj a
  have hnz : ∀ (x : S') (y : A'), σ' x = y → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (y : K) → x ∉ z := by
    intro x y hxy hy hz
    exact ((hiff y).2 ⟨x, hz, hxy⟩).2 hy
  set μN := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport C'.xs μR with hμN
  have hmonoN : φ (∏ l, C'.coord l ^ μN l) = ∏ i, xR i ^ μR i := by
    rw [hmono μN (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport_of_not_mem C'.xs μR)]
    exact Finset.prod_congr rfl fun i _ => by rw [hμN, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport_orderEmbOfFin]
  have hker0 : Del * h₀ - (∏ l, C'.coord l ^ μN l) * u₀ ∈ Ideal.span {C'.equation p} := by
    rw [← hker, RingHom.mem_ker]
    have h0 : φ (Del * h₀ - (∏ l, C'.coord l ^ μN l) * u₀) = 0 := by
      have hφh : φ h₀ = algebraMap A' R (b : A') := by
        show Subalgebra.inclusion hAR (σ' h₀) = _; rw [hh₀]; rfl
      have hφu : φ u₀ = algebraMap A' R a := by
        show Subalgebra.inclusion hAR (σ' u₀) = _; rw [hu₀]; rfl
      rw [map_sub, map_mul, map_mul, hDel, hmonoN, hφh, hφu, ← hspec]
      ring
    apply Subtype.ext
    have := congrArg (fun x : R => (x : K)) h0
    exact this
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hker0
  refine ⟨μN, h₀, u₀, d, hnz h₀ _ hh₀ hbU, hnz u₀ a hu₀ haU, by linear_combination hd.symm,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport_of_not_mem C'.xs μR, fun l hl => ⟨γ' ((C'.xs.orderIsoOfFin rfl).symm ⟨l, hl⟩), ?_, ?_⟩⟩
  · have := congrFun hr ((C'.xs.orderIsoOfFin rfl).symm ⟨l, hl⟩)
    rw [this, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.orderEmbOfFin_orderIsoOfFin_symm C'.xs hl]
  · have h1 : μN l = μR ((C'.xs.orderIsoOfFin rfl).symm ⟨l, hl⟩) := by
      rw [hμN]; conv_lhs => rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.orderEmbOfFin_orderIsoOfFin_symm C'.xs hl]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.extendOffSupport_orderEmbOfFin C'.xs μR _
    rw [h1]; exact hμ _

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.CenteredValuationBound
