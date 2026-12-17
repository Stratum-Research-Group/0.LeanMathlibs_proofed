import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaDefs
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleCenterRing
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
open scoped NNReal
open MvPolynomial Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ValuationNorm Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
universe u
namespace Desingularization.LogResolution.PushedBall.PushedBall

theorem spansByPMonomials_sumElim_C_X (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] {ι σ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (t : ι → R) (ht : DualDerivations.SpansByPMonomials p t) :
    DualDerivations.SpansByPMonomials p (Sum.elim (fun i => (C (t i) : MvPolynomial σ R)) X) := by
  classical
  set z : ι ⊕ σ → MvPolynomial σ R := Sum.elim (fun i => C (t i)) X
  let V : AddSubmonoid (MvPolynomial σ R) :=
    { carrier := {f | ∃ a : (ι ⊕ σ → Fin p) → MvPolynomial σ R, f = ∑ I, pMonomial p z I * a I ^ p}
      zero_mem' := ⟨0, by simp [hp.out.ne_zero]⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]⟩ }
  have hmon : ∀ (n : ι ⊕ σ → ℕ) (c : MvPolynomial σ R), (∏ i, z i ^ n i) * c ^ p ∈ V := fun n c => by
    let I₀ : ι ⊕ σ → Fin p := fun i => ⟨n i % p, Nat.mod_lt _ hp.out.pos⟩
    refine ⟨Pi.single I₀ (c * ∏ i, z i ^ (n i / p)), ?_⟩
    rw [Finset.sum_eq_single I₀ (fun I _ hI => by simp [Pi.single_eq_of_ne hI, hp.out.ne_zero]) (by simp),
      Pi.single_eq_same, mul_pow, ← Finset.prod_pow, pMonomial, mul_left_comm, ← Finset.prod_mul_distrib, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add]; congr 1
    show n i = n i % p + n i / p * p
    rw [mul_comm, Nat.mod_add_div]
  intro f
  show f ∈ V
  rw [f.as_sum]
  refine sum_mem fun d _ => ?_
  obtain ⟨a, ha⟩ := ht (f.coeff d)
  rw [monomial_eq, ha, map_sum, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have := hmon (Sum.elim (fun i => (I i : ℕ)) d) (C (a I))
  convert this using 1
  rw [Fintype.prod_sum_type, Finsupp.prod_fintype _ _ (by simp)]
  simp only [pMonomial, map_mul, map_prod, map_pow, z, Sum.elim_inl, Sum.elim_inr]
  ring

theorem norm_eval₂_sub_eval₂_le_of_close {A Ω : Type u} [CommRing A] [NormedField Ω] [IsUltrametricDist Ω] {σ : Type} (φ φ' : A →+* Ω) (x x' : σ → Ω)
    (θ : ℝ) (h2 : ∀ c, ‖φ' c‖ ≤ 1) (h3 : ∀ c, ‖φ c - φ' c‖ ≤ θ) (hx' : ∀ i, ‖x' i‖ ≤ 1) (hxx : ∀ i, ‖x i - x' i‖ ≤ θ)
    (hθ : θ < 1) (P : MvPolynomial σ A) :
    ‖eval₂ φ x P‖ ≤ 1 ∧ ‖eval₂ φ' x' P‖ ≤ 1 ∧ ‖eval₂ φ x P - eval₂ φ' x' P‖ ≤ θ := by
  have near : ∀ a b : Ω, ‖b‖ ≤ 1 → ‖a - b‖ ≤ θ → ‖a‖ ≤ 1 := fun a b hb h => by
    have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at this; exact this.trans (max_le (h.trans hθ.le) hb)
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval₂_C]; exact ⟨near _ _ (h2 c) (h3 c), h2 c, h3 c⟩
  | add P Q hP hQ =>
    simp only [eval₂_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.1 hQ.1),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.2.1 hQ.2.1), ?_⟩
    rw [show eval₂ φ x P + eval₂ φ x Q - (eval₂ φ' x' P + eval₂ φ' x' Q) =
      (eval₂ φ x P - eval₂ φ' x' P) + (eval₂ φ x Q - eval₂ φ' x' Q) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.2.2 hQ.2.2)
  | mul_X P i hP =>
    simp only [eval₂_mul, eval₂_X]
    have hxi := near _ _ (hx' i) (hxx i)
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hP.1 (norm_nonneg _) hxi,
      by rw [norm_mul]; exact mul_le_one₀ hP.2.1 (norm_nonneg _) (hx' i), ?_⟩
    rw [show eval₂ φ x P * x i - eval₂ φ' x' P * x' i =
      (eval₂ φ x P - eval₂ φ' x' P) * x i + eval₂ φ' x' P * (x i - x' i) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hxi).trans hP.2.2
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hP.2.1).trans (hxx i)

theorem pushedBallLemmaOfMemAt_of_isTrivialOn {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] {Ω : Type u} [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω]
    [Algebra k Ω] [CompleteSpace Ω] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ}
    (a : Fin N → Ω) (FF : Fin n → AutomorphismFamily κg K a) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1) :
    PushedBallLemmaOfMemAt p K a FF ℓA := by
  classical
  intro Xt Y m b Qb R₁ hR e d τ ν hd hτ hν hj hMono hMu hMb huR hbR J hJ P hPpt π ζ δ ⟨θu, hθu, hπ1⟩ hπδ hζ hδ
  obtain ⟨_, _⟩ := LogNormalizer.ringExpChar_prime_and_charP k Ω
  have hS := TrivialOnGroundField.chartParamsSpanAndTrdeg_of_isTrivialOn hw
  have hM := TrivialOnGroundField.chartMonomialProperties_of_isTrivialOn hw
  have hD := TrivialOnGroundField.dualDerivationsExistUnique_of_isTrivialOn hw
  haveI := charP_centerRing Xt.C₁ (ringExpChar Ω)
  haveI := charP_centerRing R₁ (ringExpChar Ω)
  have hCV : Xt.C₁.R ≤ (adjoinTuple (adjoinTuple K ![Y.u]) b).toSubalgebra := fun f hf =>
    (le_trans le_sup_left le_sup_left : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) (Xt.C₁.mem_of_mem_centerRing hf)
  let gV : Xt.C₁.R → adjoinTuple (adjoinTuple K ![Y.u]) b := fun f => ⟨f, hCV f.2⟩
  let ιR : Xt.C₁.R →ₐ[k] R₁.R := (Qb.comp (Subalgebra.inclusion hCV)).codRestrict R₁.R (fun f => hR (gV f) f.2)
  have hzR : ∀ j, (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∈ R₁.R := fun j => Fin.cases huR hbR j
  have hzM : ∀ j, R₁.IsMonomial ((Fin.cons Y.u b : Fin (m + 1) → Ω) j) := fun j => Fin.cases hMu hMb j
  let zR : Fin (m + 1) → R₁.R := fun j => ⟨_, hzR j⟩
  let φ : MvPolynomial (Fin (m + 1)) Xt.C₁.R →+* R₁.R := eval₂Hom (ιR : Xt.C₁.R →+* R₁.R) zR
  let t : Xt.C₁.CoordinateIndex ⊕ Fin (m + 1) → MvPolynomial (Fin (m + 1)) Xt.C₁.R := Sum.elim (fun i => C (ValuationNorm.coordInRing Xt.C₁ i)) X
  let nu : Xt.C₁.CoordinateIndex ⊕ Fin (m + 1) → MvPolynomial (Fin (m + 1)) Xt.C₁.R := Sum.elim (fun i => C (nuInRing Xt.C₁ i)) X
  have hφt : ∀ i, (φ (t i) : Ω) = τ i := by
    rintro (i | j)
    · rw [hτ i (gV (ValuationNorm.coordInRing Xt.C₁ i)) rfl]; simp [φ, t]; rfl
    · rw [(hj j).1]; simp [φ, t, zR]
  have hφn : ∀ i, (φ (nu i) : Ω) = ν i := by
    rintro (i | j)
    · rw [hν i (gV (nuInRing Xt.C₁ i)) rfl]; simp [φ, nu]; rfl
    · rw [(hj j).2]; simp [φ, nu, zR]
  have hcase : ∀ i, nu i = 1 ∨ (nu i = t i ∧ R₁.IsMonomial (φ (t i) : Ω)) := by
    rintro ((i | i) | j)
    · refine Or.inr ⟨rfl, ?_⟩
      rw [hφt, hτ _ (gV (ValuationNorm.coordInRing Xt.C₁ (Sum.inl i))) rfl]
      exact hMono _ (Xt.C₁.x_mem i).1 (Xt.C₁.isMonomial_monomialCoords i)
    · exact Or.inl (map_one C)
    · exact Or.inr ⟨rfl, by rw [hφt, (hj j).1]; exact hzM j⟩
  have hP1 : ∀ f, normValuation Ω (P f) ≤ 1 := fun f => by have := (hPpt.1 f).1; exact_mod_cast this
  have hPx : ∀ l, P (ValuationNorm.coordInRing R₁ (Sum.inl l)) ≠ 0 := fun l h0 => by
    have := hPpt.2 l (ValuationNorm.coordInRing R₁ (Sum.inl l)) rfl
    rw [h0, norm_zero, eq_comm, norm_eq_zero] at this
    exact R₁.monomialCoords_ne_zero l this
  obtain ⟨d', hd'⟩ := DualDerivations.existsDualDerivations (ringExpChar Ω) R₁.R (ValuationNorm.coordInRing R₁) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ValuationNorm.isPBasis_coordInRing hS R₁)
  have hν0 : ∀ i, (ν i : Ω) ≠ 0 := fun i => by
    rw [← hφn]
    rcases hcase i with h | ⟨h, hm⟩
    · rw [h, map_one]; exact one_ne_zero
    · rw [h]; exact hm.ne_zero
  have hent : ∀ i l, d l (τ i) / (ν i : Ω) ∈ R₁.R := fun i l => by
    rcases hcase i with h | ⟨h, hm⟩
    · rw [← hφn, h, map_one, OneMemClass.coe_one, div_one]
      exact ((hD _ R₁).2 d hd).1 l (τ i) (by rw [← hφt]; exact (φ (t i)).2)
    · rw [← hφn, h, hφt]; exact logDeriv_mem_centerRing_of_isMonomial hD R₁ hd l (τ i) (by rw [← hφt]; exact hm)
  let A : Matrix (Xt.C₁.CoordinateIndex ⊕ Fin (m + 1)) (Xt.C₁.CoordinateIndex ⊕ Fin (m + 1)) R₁.R := Matrix.of fun i j => ⟨_, hent i (e j)⟩
  have hA : A.det = J := Subtype.ext (by rw [hJ]; exact RingHom.map_det R₁.R.val.toRingHom A)
  have hlog : ∀ i, nu i = 1 ∨ (nu i = t i ∧ φ (t i) ∈ DualDerivations.logMonomialSubmonoid (ValuationNorm.coordInRing R₁) (nuInRing R₁)) := fun i => by
    refine (hcase i).imp id fun ⟨h1, hm⟩ => ⟨h1, ?_⟩
    obtain ⟨u, a, hu, h⟩ := exists_eq_mul_prod_pow_of_isMonomial hM R₁ _ hm
    rw [h]
    have hl : ∀ l, ValuationNorm.coordInRing R₁ (Sum.inl l) ∈ DualDerivations.logMonomialSubmonoid (ValuationNorm.coordInRing R₁) (nuInRing R₁) := fun l =>
      Submonoid.subset_closure (Or.inr ⟨Sum.inl l, rfl, rfl⟩)
    refine mul_mem (Submonoid.subset_closure (Or.inl ?_)) (prod_mem fun l _ => pow_mem (hl l) _)
    have hu0 : (u : Ω) ≠ 0 := by intro h0; rw [h0] at hu; simp at hu
    exact IsUnit.of_mul_eq_one ⟨(u : Ω)⁻¹, R₁.inv_mem u.2 hu⟩ (Subtype.ext (mul_inv_cancel₀ hu0))
  have hAe : ∀ i j, φ (nu i) * A i j = nuInRing R₁ (e j) * d' (e j) (φ (t i)) := fun i j => by
    apply Subtype.ext
    have h := isDualDerivations_apply_eq_logNormalizer_mul hS R₁ hd hd' (e j) (φ (t i))
    change (φ (nu i) : Ω) * (d (e j) (τ i) / ν i) = R₁.logNormalizer (e j) * _
    rw [hφn, mul_div_cancel₀ _ (hν0 i), ← h]
    congr 1; exact Subtype.ext (hφt i).symm
  have hne : ∀ i, P (φ (nu i)) ≠ 0 := fun i => by
    rcases hcase i with h | ⟨h, hm⟩
    · rw [h, map_one, map_one]; exact one_ne_zero
    · obtain ⟨u, a, hu, h'⟩ := exists_eq_mul_prod_pow_of_isMonomial hM R₁ _ hm
      rw [h, h', map_mul, map_prod]
      refine mul_ne_zero (fun h0 => ?_) (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
      · have := valuation_map_eq_one_of_valuation_eq_one (normValuation Ω) P hP1 u hu
        rw [h0] at this; simp at this
      · rw [map_pow]; exact pow_ne_zero _ (hPx l)
  have hJ1 : ‖P J‖₊ ≤ 1 := hP1 J
  have hδ1 : δ < 1 := hδ.trans_le (pow_le_one₀ bot_le hJ1)
  let Q : MvPolynomial (Fin (m + 1)) Xt.C₁.R →+* Ω := eval₂Hom (π : Xt.C₁.R →+* Ω) ζ
  have hPφ : ∀ f, P (φ f) = eval₂ ((P : R₁.R →+* Ω).comp (ιR : Xt.C₁.R →+* R₁.R)) (fun j => P (zR j)) f := fun f =>
    eval₂_comp_left (P : R₁.R →+* Ω) _ _ f
  have hζ' : ∀ j, ‖ζ j - P (zR j)‖ ≤ δ * ‖P (zR j)‖ := fun j => by exact_mod_cast hζ j (zR j) rfl
  have hU := norm_eval₂_sub_eval₂_le_of_close (π : Xt.C₁.R →+* Ω) ((P : R₁.R →+* Ω).comp (ιR : Xt.C₁.R →+* R₁.R)) ζ (fun j => P (zR j)) (max θu δ)
    (fun c => (hPpt.1 _).1) (fun c => (hπ1 c (gV c) (ιR c) rfl rfl).trans (le_max_left _ _)) (fun j => (hPpt.1 _).1)
    (fun j => ((hζ' j).trans (mul_le_of_le_one_right δ.2 (hPpt.1 _).1)).trans (le_max_right _ _))
    (max_lt hθu (by exact_mod_cast hδ1))
  obtain ⟨Q', h1, -, h3, h4⟩ := DualDerivations.existsLiftInBall (ringExpChar Ω) _ R₁.R Ω φ t nu (ValuationNorm.coordInRing R₁) (nuInRing R₁) e d' A
    (spansByPMonomials_sumElim_C_X _ _ (spansByPMonomials_coordInRing hS Xt.C₁)) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ValuationNorm.isPBasis_coordInRing hS R₁) hd' hlog hAe (P : R₁.R →+* Ω) Q (max θu δ) δ
    (fun f => (hPpt.1 f).1) (fun f => (hU f).1) hne (max_lt hθu (by exact_mod_cast hδ1))
    (fun f => by have := (hU f).2.2; rw [← hPφ] at this; exact this) δ.2
    (by
      rintro (i | j)
      · have := hπδ i (ValuationNorm.coordInRing Xt.C₁ i) (nuInRing Xt.C₁ i) (gV _) (gV _) (ιR (ValuationNorm.coordInRing Xt.C₁ i)) (ιR (nuInRing Xt.C₁ i)) rfl rfl rfl rfl rfl rfl
        simp only [Q, φ, t, nu, Sum.elim_inl, coe_eval₂Hom, eval₂_C]
        exact_mod_cast this
      · simp only [Q, φ, t, nu, Sum.elim_inr, coe_eval₂Hom, eval₂_X]; exact hζ' j)
    (by rw [hA]; exact_mod_cast hδ)
  rw [hA] at h3 h4
  have hC : ∀ f, Q' (ιR f) = π f := fun f => by simpa [φ, Q] using RingHom.congr_fun h1 (C f)
  have hJ0 : 0 < ‖P J‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    rw [h0] at hδ; simp at hδ
  refine ⟨⟨Q', fun c => ?_⟩, fun f g g' hg hg' => ?_, fun j G hG => ?_, ⟨δ / ‖P J‖, ?_, fun f => ?_⟩, fun i f n hf hn => ?_⟩
  · have := hC (algebraMap k _ c)
    rw [ιR.commutes, π.commutes] at this; exact this
  · have e3 : g' = ιR f := Subtype.ext (by rw [hg']; exact congrArg Qb (Subtype.ext hg))
    rw [e3]; exact hC f
  · have e4 : G = zR j := Subtype.ext hG
    rw [e4]; simpa [φ, Q] using RingHom.congr_fun h1 (X j)
  · rw [div_lt_one hJ0]
    have : (δ : ℝ) < ‖P J‖ ^ 2 := by exact_mod_cast hδ
    nlinarith [(hPpt.1 J).1]
  · rw [le_div_iff₀ hJ0]; exact h3 f
  · have e1 : f = ValuationNorm.coordInRing R₁ i := Subtype.ext hf
    have e2 : n = nuInRing R₁ i := Subtype.ext hn
    rw [e1, e2]; exact_mod_cast h4 i

theorem pushedBallLemmaOfMem : PushedBallLemmaOfMem.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K _ _ N a _ n FF nA ℓA
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hB := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  haveI : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := hB.2
  exact pushedBallLemmaOfMemAt_of_isTrivialOn (k := k) (Ω := Desingularization.AbsorbingWords.RealHahnSeries κ) hB.1.normValuation_algebraMap_eq_one p K a FF ℓA

end Desingularization.LogResolution.PushedBall.PushedBall
