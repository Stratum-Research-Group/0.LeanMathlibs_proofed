import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TranslationAutomorphism
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TransportedTranslationAutomorphism
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ConjugateAction
import Desingularization.LogResolution.ThickLocalUniformization.HenselFactorOfAction
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_isGaussPoint_fin_one {c : Cardinal.{u}} (hBig : IsCardinalSaturated k Ω c) {L : IntermediateField k Ω}
    (hL : max (Cardinal.mk L) Cardinal.aleph0 < c) (r : ℝ≥0) (hr : 0 < r) :
    ∃ b : Fin 1 → Ω, IsGaussPoint (normValuation Ω) L.val b (fun _ => r) :=
  hBig.gaussS L ((le_max_left _ _).trans_lt hL) 1 _ fun _ => hr

open Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.BoundedCoefficients in
theorem radius_spec_of_isLocalRingOfFiniteType [Desingularization.PerfectBaseField k] [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {c : Cardinal.{u}} (hBig : IsCardinalSaturated k Ω c) (L : IntermediateField k Ω)
    (hL : max (Cardinal.mk L) Cardinal.aleph0 < c) (κ : Subfield Ω) (A : PowerSeriesFlow L) (hA : A.IsLocalRingOfFiniteType κ) :
    A.IsNormNonincreasingOnDisc A.radius ∧ (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) L → HasLocalMonomialization κ (normValuation Ω) L → 0 < A.radius) ∧
    (0 < A.radius → ∀ g : ℝ≥0, 1 < g → ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L')
      (A' : PowerSeriesFlow L'), A.IsTransport Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius < A.radius * g) ∧
    (A.IsTightAt A.radius → ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L')
      (A' : PowerSeriesFlow L'), A.IsTransport Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius ≤ A.radius) ∧
    (HasLocalMonomialization κ (normValuation Ω) L → (∀ C : ValuationChart (normValuation Ω) L, C.IsCenterOfFiniteType κ → C.infLogJacobianNorm = 1) → A.IsTightAt A.radius ∨ A.radius = A.cap) ∧
    ∀ (N : ℕ) (a : Fin N → Ω) (z : Ω) (j : Fin N), IsGaussPoint (normValuation Ω) L.val a 1 →
      (∃ f : L, (f : Ω) = z ∧ A.τ f = PowerSeries.C f) → ‖z‖₊ ≤ A.radius →
      ∃ Φ : IsometricAutFixing L a, Φ.PreservesSharpClosure κ ∧ IsTranslationAutomorphism A z j Φ ∧ Φ.RespectsLaw ∧ (¬ A.IsTightAt ‖z‖₊ → Φ.IsTrivialOnGraded) := by
  refine ⟨isNormNonincreasingOnDisc_radius A, fun hF hE => radius_pos p hk A hA (exists_isGaussPoint_fin_one hBig hL) hF hE, fun hth g hg => exists_finset_radius_lt_mul_of_norm_eq A hth g hg, exists_finset_radius_le_self_of_norm_eq A,
    fun hE h1 => isTightAt_radius_or_radius_eq_radiusCap p hk A hA (exists_isGaussPoint_fin_one hBig hL) h1 hE, ?_⟩
  rintro N a _ j hG ⟨z', rfl, hzfix⟩ hz
  exact exists_isometricAutFixing_isTranslationAutomorphism p hk hBig hL A hA hG z' j hz hzfix

theorem exists_isExtension_adjoinFamily [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (L : IntermediateField k Ω) (A : PowerSeriesFlow L)
    (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0) (hr : ∀ i, 0 < r i ∧ r i ≤ 1) (hG : IsGaussPoint (normValuation Ω) L.val b r) :
    ∃ A' : PowerSeriesFlow (adjoinFamily L b), A.IsExtension le_sup_left (Set.range b) A' ∧ A'.radius = A.radius ∧ ((A'.lawc : Ω) = A.lawc) ∧
      (A'.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (Set.range b)) ∧
      (∀ t, A.IsNormNonincreasingOnDisc t → (A'.IsTightAt t ↔ A.IsTightAt t)) ∧
      (∀ (N : ℕ) (a : Fin N → Ω) (z : Ω) (j : Fin N) (Φ : IsometricAutFixing L a) (Φ' : IsometricAutFixing (adjoinFamily L b) a),
        IsGaussPoint (normValuation Ω) (adjoinFamily L b).val a 1 → IsTranslationAutomorphism A z j Φ → (∃ f : L, (f : Ω) = z) → ‖z‖ < 1 →
        (∀ f ∈ L, Φ'.g f = Φ.g f) → (∀ i, Φ'.g (b i) = b i) → IsTranslationAutomorphism A' z j Φ') ∧
      ∀ κ, A.IsLocalRingOfFiniteType κ → A'.IsLocalRingOfFiniteType κ := by
  haveI := ExpansionCoefficients.fact_ringExpChar_prime (Ω := Ω) p
  have hr0 : ∀ i, 0 < r i := fun i => (hr i).1
  have hr1 : ∀ i, r i ≤ 1 := fun i => (hr i).2
  refine ⟨ExpansionCoefficients.extendedTranslation A hr0 hG hr1, ⟨rfl, fun f e => ExpansionCoefficients.expansionCoeff_extendedTaylorAlgHom_inclusion A hr0 hG e f, fun f hf => ?_⟩,
    ExpansionCoefficients.extendedTranslation_radius A hr0 hG hr1, rfl, rfl, fun t ht => ExpansionCoefficients.extendedTranslation_isTightAt_iff A hr0 hG hr1 t ht,
    fun N a z j Φ Φ' ha hΦ hzL hz hΦΦ hb => ExpansionCoefficients.isTranslationAutomorphism_extendedTranslation A hr0 hG hr1 ha hΦ hzL hz hΦΦ hb,
    fun κ h => ExpansionCoefficients.exists_isAffineModel_supAdjoinFamily A hG hr1 h⟩
  obtain ⟨i, hi⟩ := hf
  have : f = ExpansionCoefficients.familyElem b i := Subtype.ext hi.symm
  rw [this]
  exact ExpansionCoefficients.extendedTaylorAlgHom_familyElem A hr0 hG i

theorem exists_isTransport_fieldRange [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (L : IntermediateField k Ω) (A : PowerSeriesFlow L)
    (Q : L →ₐ[k] Ω) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) (hlaw : ‖Q A.lawc‖ ≤ 1) :
    ∃ A' : PowerSeriesFlow Q.fieldRange, A.IsTransport Q rfl A' ∧
      (∀ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ (normValuation Ω) L B → (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
        (A'.Sg : Set Ω) = centerLocalization (normValuation Ω) ((B.comap L.val).map Q) ∧
          IsAffineModel (TransportedTaylorExpansion.mappedGround Q κ) (normValuation Ω) Q.fieldRange ((B.comap L.val).map Q)) ∧
      (∀ (N : ℕ) (a : Fin N → Ω) (z' : L) (j : Fin N) (Φ : IsometricAutFixing L a) (Φ₁ : IsometricAutFixing Q.fieldRange a) (S : Subalgebra k Ω)
        (π : S →ₐ[k] Ω), IsTranslationAutomorphism A z' j Φ → (A.Sg : Set Ω) ⊆ S → (∀ f : L, (f : Ω) ∈ A.Sg → Φ.g f ∈ S) → (z' : Ω) ∈ S →
        ‖(z' : Ω)‖ < 1 → (∀ i, a i ∈ S) → (∀ (f : L) (E : ℕ), (f : Ω) ∈ A.Sg →
          (Φ.g f - ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e) / (z' : Ω) ^ E ∈ S) →
        (∀ s : S, ‖π s‖ ≤ 1) → (∀ s : S, ‖(s : Ω)‖ < 1 → ‖π s‖ < 1) → (∀ i (s : S), (s : Ω) = a i → π s = a i) →
        (∀ (f : L) (s : S), (f : Ω) = s → π s = Q f) →
        (∀ (f : L) (s : S), (f : Ω) ∈ A.Sg → (s : Ω) = Φ.g f → Φ₁.g (Q f) = π s) →
        (∀ f : Q.fieldRange, (f : Ω) = Q z' → Φ₁.g f = f) → IsTranslationAutomorphism A' (Q z') j Φ₁) ∧
      ∀ κ, A.IsLocalRingOfFiniteType κ → A'.IsLocalRingOfFiniteType (TransportedTaylorExpansion.mappedGround Q κ) := by
  haveI := ExpansionCoefficients.fact_ringExpChar_prime (Ω := Ω) p
  refine ⟨TransportedTaylorExpansion.transportedTranslation Q A hQ hlaw, ⟨rfl, fun f f' e hf' => ?_⟩,
    fun κ B hB hS => ⟨TransportedTaylorExpansion.coe_centerSubalgebra_mappedCenter_eq_centerLocalization Q A hQ hB hS, TransportedTaylorExpansion.isAffineModel_map Q A hQ hB hS⟩,
    fun N a z' j Φ Φ₁ S π hΦ hSgS hΦS hz'S hz' haS htail hπ1 hπc hπa hπQ hΦ₁ hfix =>
      TransportedTaylorExpansion.isTranslationAutomorphism_transportedTranslation Q A hQ hlaw hΦ hSgS hΦS hz'S hz' haS htail hπ1 hπc hπa hπQ hΦ₁ hfix,
    fun κ ⟨B, hB, hS⟩ => ⟨_, TransportedTaylorExpansion.isAffineModel_map Q A hQ hB hS, TransportedTaylorExpansion.coe_centerSubalgebra_mappedCenter_eq_centerLocalization Q A hQ hB hS⟩⟩
  have : f' = TransportedTaylorExpansion.equivFieldRange Q f := Subtype.ext hf'
  rw [this]
  exact TransportedTaylorExpansion.expansionCoeff_transportedTaylor Q A.τ e f

def algHomOfRingHom (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {L : IntermediateField k Ω}
    (P : L →+* Ω) : L →ₐ[k] Ω :=
  { P with
    commutes' := fun c => by
      obtain ⟨y, hy, hyc⟩ := (bot_le : (⊥ : Subfield Ω) ≤
        (RingHom.eqLocusField P (L.val : L →+* Ω)).map (L.val : L →+* Ω)) (hk c)
      have : algebraMap k L c = y := Subtype.ext hyc.symm
      show P (algebraMap k L c) = _
      rw [this]; exact (show P y = (L.val : L →+* Ω) y from hy).trans hyc }

noncomputable def finOneFinsuppEquiv : (Fin 1 →₀ ℕ) ≃ ℕ where
  toFun d := d 0
  invFun n := Finsupp.single 0 n
  left_inv d := by ext; simp
  right_inv n := by simp

open Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.SpecializationExtension in
theorem exists_action_hasSum_of_isTranslationAutomorphism [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    {c : Cardinal.{u}} (hBig : IsCardinalSaturated k Ω c) (L : IntermediateField k Ω) (hL : max (Cardinal.mk L) Cardinal.aleph0 < c)
    (hnt0 : ∃ x : L, x ≠ 0 ∧ ‖(x : Ω)‖ < 1) (κ : Subfield Ω) (A : PowerSeriesFlow L) (hA : A.IsLocalRingOfFiniteType κ)
    [Algebra κ (Desingularization.restrict (normValuation Ω) L).integer]
    (hκV : ∀ c : κ, (((algebraMap κ (Desingularization.restrict (normValuation Ω) L).integer c : (Desingularization.restrict (normValuation Ω) L).integer) : L) : Ω) = c)
    (N : ℕ) (a : Fin N → Ω) (z' : L) (j : Fin N) (Φ : IsometricAutFixing L a) (hGa : IsGaussPoint (normValuation Ω) L.val a 1) (hax : IsTranslationAutomorphism A z' j Φ)
    (hfix : A.IsNormNonincreasingOnDisc ‖(z' : Ω)‖₊) (hz : ‖(z' : Ω)‖ < 1) (hnt : ¬ A.IsTightAt ‖(z' : Ω)‖₊) :
    ∃ act : (L →ₐ[k] Ω) → (Fin 1 → Ω) → (L →ₐ[k] Ω),
      (∀ f : L, f ≠ 0 → ∃ c : (Desingularization.restrict (normValuation Ω) L).integer, Desingularization.restrict (normValuation Ω) L (c : L) = 1 ∧
        ∃ g : (MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer →+* Ω) → Ω,
          Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.IsPresentedFunctionWithResidue κ (smallConstantsIdeal (Desingularization.restrict (normValuation Ω) L) 1) g (MvPolynomial.C c) ∧
          ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → act P s f =
            P f * g (MvPolynomial.eval₂Hom ((P : L →+* Ω).comp (Desingularization.restrict (normValuation Ω) L).integer.subtype) s)) ∧
      (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f : L, (f : Ω) ∈ A.Sg → ‖act P s f - P f‖ ≤ ‖(z' : Ω)‖) ∧
      (Φ.IsTrivialOnGraded ∧ (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖act P s f - P f‖ < ‖P f‖) ∧
        ∀ a' Q Q', PreservesValuation (normValuation Ω) Q → Φ.IsConjugateAction true a' Q Q' → Q' = act Q ![a' j]) ∧
      ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f : L, (f : Ω) ∈ A.Sg →
        HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z' * s 0) ^ e) (act P s f) := by
  classical
  have H : RadiusHypotheses A z' := radiusHypotheses_of_isTranslationAutomorphism hGa hax hfix hnt
  have hlink : ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f : L, (f : Ω) ∈ A.Sg → ‖specializeAt H P s f - P f‖ ≤ ‖(z' : Ω)‖ := by
    intro P s hP hs f hf
    have h := (hasSum_nat_add_iff' 1).2 (hasSum_specializeAt H hP hs hf)
    rw [Finset.sum_range_one, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0] at h
    rw [← h.tsum_eq]
    refine norm_tsum_le_of_forall_norm_le (norm_nonneg _) fun e => (norm_seriesTerm_le (A := A) hP (norm_apply_mul_le_norm hP (hs 0)) f (e + 1)).trans ?_
    have h1 : ‖A.coeff (e + 1) f‖ ≤ 1 := ExpansionCoefficients.norm_le_one_of_mem_axisRing A (A.Sg_co f _ hf)
    calc _ ≤ 1 * ‖(z' : Ω)‖ ^ 1 :=
          mul_le_mul h1 (pow_le_pow_of_le_one (norm_nonneg _) hz.le (by omega)) (by positivity) zero_le_one
      _ = _ := by simp
  refine ⟨specializeAt H, ?_, hlink, ⟨isTrivialOnGraded_of_isTranslationAutomorphism H hGa hax, fun P s hP hs f hf => norm_specializeAt_sub_lt H hP hs hf,
    fun a' Q Q' hQ hM => eq_specializeAt_of_isConjugateAction H hGa hax a' Q Q' hQ hM⟩, fun P s hP hs f hf => hasSum_specializeAt H hP hs hf⟩
  obtain ⟨B, hB, hBS⟩ := hA
  have hκS := BoundedCoefficients.mem_axisRing_of_mem_subfield A hB hBS
  have hκL : ∀ c ∈ κ, c ∈ L := fun c hc => hB.le_toSubalgebra (hB.ground_subset c hc)
  letI := BoundedCoefficients.subfieldAlgebra hκL
  haveI := BoundedCoefficients.finiteType_of_isAffineModel hk hB hκL
  have hff : (frobenius κ p).Finite := frobenius_finite_of_isAffineModel hB
  obtain ⟨e', ⟨t₀⟩⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.exists_taylorDatum_of_frobenius_finite p κ hff
  let act' : (L →+* Ω) → (Fin 1 → Ω) → (L →+* Ω) := fun P s => (specializeAt H (algHomOfRingHom hk P) s : L →+* Ω)
  have hov : ∀ P (s : Fin 1 → Ω), IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) P s → PreservesValuation (normValuation Ω) (algHomOfRingHom hk P) := fun P s h f => NNReal.eq (h.1 f)
  choose dg hdg using A.poly
  obtain ⟨sg, hsg⟩ := exists_isGaussPoint_fin_one hBig hL 1 one_pos
  have happ : ∀ f : L, (f : Ω) ∈ A.Sg → IsUniformPolynomialLimit (Desingularization.restrict (normValuation Ω) L) act' f ∧ IsUniformlyGradedTrivial (Desingularization.restrict (normValuation Ω) L) act' f := fun f hf => by
    refine isUniformPolynomialLimit_and_isUniformlyGradedTrivial_of_hasSum (Desingularization.restrict (normValuation Ω) L) act' f (fun d => BoundedCoefficients.coeffElem A (d 0) f * z' ^ d 0) ?_ (fun d hd => ?_) (fun ε hε => ?_)
      fun P s h => ?_
    · apply Subtype.ext; simp [BoundedCoefficients.coe_coeffElem, BoundedCoefficients.coeff_zero_apply]
    · by_cases hf0 : f = 0
      · left; subst hf0; simp [BoundedCoefficients.coeffElem]
      · right
        have hd0 : 0 < d 0 := Nat.pos_of_ne_zero fun h => hd (by ext; simpa using h)
        have := norm_coeff_mul_norm_pow_lt H f (fun h => hf0 (Subtype.ext h)) _ hd0
        rw [← NNReal.coe_lt_coe]
        show ‖((BoundedCoefficients.coeffElem A (d 0) f * z' ^ d 0 : L) : Ω)‖ < ‖(f : Ω)‖
        simpa [BoundedCoefficients.coe_coeffElem] using this
    · have h1 := (H.nul f hf).eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε))
      rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite] at h1
      refine (h1.preimage (f := finOneFinsuppEquiv) finOneFinsuppEquiv.injective.injOn).subset fun d hd => ?_
      have hd' : (ε : ℝ) ≤ ‖((BoundedCoefficients.coeffElem A (d 0) f * z' ^ d 0 : L) : Ω)‖ := hd
      show ¬ _ < _
      rw [not_lt]
      simpa [BoundedCoefficients.coe_coeffElem, finOneFinsuppEquiv] using hd'
    · have := (finOneFinsuppEquiv.hasSum_iff).2 (hasSum_specializeAt H (hov P s h) h.2 hf)
      refine (congrArg (fun u => HasSum u _) (funext fun d => ?_)).mp this
      show P (BoundedCoefficients.coeffElem A (d 0) f) * (P z' * s 0) ^ d 0 = _
      rw [map_mul, map_pow, Fin.prod_univ_one, mul_pow, mul_assoc]
  have key := existsHenselFactorOfAction p e' κ t₀ L (Desingularization.restrict (normValuation Ω) L) (fun c => Subtype.ext (hκV c)) hff
    (by obtain ⟨x, h0, h1⟩ := hnt0; exact ⟨x, h0, by rw [← NNReal.coe_lt_coe]; exact h1⟩) A.D A.tt (BoundedCoefficients.isPBasis_coords A p) Ω 1 act'
    (fun i => ∑ e ∈ Finset.range (dg i + 1), MvPolynomial.C (BoundedCoefficients.coeffElem A e (A.tt i) * z' ^ e) * MvPolynomial.X 0 ^ e)
    (A.Sg.toSubring.comap (L.val : L →+* Ω))
    (fun f => by obtain ⟨x, y, hx, hy, h0, h⟩ := exists_memCenter_eq_div A f; exact ⟨x, hx, y, hy, h0, h⟩)
    ⟨(L.val : L →+* Ω), sg, ⟨fun f => rfl, fun i => by
      have : ‖sg i‖₊ = 1 := hsg.1 i
      exact (congrArg NNReal.toReal this).le⟩, fun q d => by
      have := hsg.2 q d
      simp only [one_pow, Finset.prod_const_one, mul_one] at this
      exact_mod_cast this⟩
    (fun P s h i => by
      have h1 := hasSum_specializeAt H (hov P s h) h.2 (A.tt_mem i)
      refine h1.unique ?_
      refine (congrArg (HasSum _) ?_).mp (hasSum_sum_of_ne_finset_zero (s := Finset.range (dg i + 1)) fun e he => ?_)
      · rw [MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        show P (BoundedCoefficients.coeffElem A e (A.tt i)) * (P z' * s 0) ^ e = _
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, map_mul, map_pow,
          mul_pow, mul_assoc]
      · rw [Finset.mem_range, not_lt] at he
        have : PowerSeries.coeff e (A.τ (A.tt i)) = 0 := Subtype.ext (hdg i e (by omega))
        rw [this, map_zero, zero_mul])
    (fun P s h => ⟨_, hz, fun c => hlink _ s (hov P s h) h.2 _ (hκS c c.2)⟩)
    (fun f hf => (happ f hf).1) (fun f hf => (happ f hf).2)
  intro f hf
  obtain ⟨c, hc, g, hg, hv⟩ := key f hf
  refine ⟨c, hc, g, hg, fun P s hP hs => ?_⟩
  have hP' : algHomOfRingHom hk (P : L →+* Ω) = P := AlgHom.ext fun _ => rfl
  have := hv (P : L →+* Ω) s ⟨fun f => congrArg NNReal.toReal (hP f), hs⟩
  simp only [act', hP'] at this
  exact this

end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
