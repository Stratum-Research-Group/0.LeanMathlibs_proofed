import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.ZariskiLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.UnitAwayRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncRegularMonomial
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}
  {κ k K : Type u} [Field κ] [CommRing k] [Field K] [Algebra k K]

namespace MonomialUniformizer

theorem exists_mem_spec_dominates_of_mem_blowupModel (sd : DoubleChartSide p C κ k K) {R' : Subalgebra k K} (h : R' ∈ sd.blowupModel) : ∃ R0 ∈ spec sd.R, Dominates R' R0 := by
  obtain ⟨R0, h0, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R0, h0, hd⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h; exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt A q

theorem boundaryIdeal_eq_spanIn_uniformizer_of_dominates (sd : DoubleChartSide p C κ k K) {R' R0 : Subalgebra k K} (h0 : R0 ∈ spec sd.R) (hd : Dominates R' R0) :
    sd.boundaryIdeal R' = spanIn R' {(sd.π : K)} := by
  refine congrArg (fun N : Submodule R' K => (N : Set K)) (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_))
  · rintro f ⟨R1, -, h1, hf⟩
    rw [sd.hFπ] at hf
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hf
    exact mem_spanIn_singleton_iff.2 ⟨r, h1.1 hr, e⟩
  · rintro _ rfl
    exact ⟨R0, sd.hFX ▸ h0, hd, by rw [sd.hFπ]; exact Submodule.subset_span rfl⟩

theorem uniformizer_eq_prod_coords_pow_exponent (sd : DoubleChartSide p C κ k K) [IsNoetherianRing sd.R] (hu : ¬ IsUnit sd.π) : sd.π = ∏ i, sd.X i ^ C.α i := by
  have h := Ideal.iInf_pow_eq_bot_of_isDomain (I := Ideal.span {sd.π}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← h, Ideal.mem_iInf]
  intro m
  exact (sd.fch.modπ m).2 _ ⟨0, by rw [map_sub, sd.hπ, toQuotient_prod_pow_exponent_eq_monomial sd.fch sd.X sd.hX, sub_self, mul_zero, map_zero]⟩

theorem exists_eq_prod_pow_mul_unit_of_mul_eq_monomial_pow {R : Subalgebra k K} [IsRegularLocalRing R] {n' : ℕ} (xs : Finset (Fin n')) (y : Fin n' → K) (α : Fin n' → ℕ)
    (hα : ∀ l ∉ xs, α l = 0) (h : ∀ l ∈ xs, y l ∈ R) (hm : ∀ l : xs, (⟨_, h l l.2⟩ : R) ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun l : xs => (maximalIdeal R).toCotangent ⟨_, hm l⟩)) (m : ℕ) {d c : K}
    (hd : d ∈ R) (hc : c ∈ R) (e : (∏ l, y l ^ α l) ^ m = d * c) :
    ∃ (a : Fin n' → ℕ) (w : R), IsUnit w ∧ (∀ l, l ∉ xs → a l = 0) ∧ d = (∏ l, y l ^ a l) * w := by
  classical
  let ε := xs.equivFin.symm
  have key : ∀ b : Fin n' → ℕ, (∀ l ∉ xs, b l = 0) → ∏ l, y l ^ b l = ∏ i, y (ε i) ^ b (ε i) := fun b hb => by
    rw [← Finset.prod_subset (Finset.subset_univ xs) fun l _ hl => by rw [hb l hl, pow_zero], ← Finset.prod_coe_sort,
      ← ε.prod_comp]
  obtain ⟨μ, w, hw, e', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial R xs.card (fun i => ⟨y (ε i), h _ (ε i).2⟩) (fun i => α (ε i) * m) ⟨d, hd⟩
    ⟨fun i => hm (ε i), hli.comp ε ε.injective⟩ ⟨⟨c, hc⟩, Subtype.ext (by
      push_cast
      rw [← e, key α hα, ← Finset.prod_pow]; simp only [pow_mul])⟩
  refine ⟨fun l => if hl : l ∈ xs then μ (ε.symm ⟨l, hl⟩) else 0, w, hw, fun l hl => dif_neg hl, ?_⟩
  rw [key _ fun l hl => dif_neg hl, mul_comm]
  have := congrArg Subtype.val e'
  push_cast at this
  rw [this]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [dif_pos (ε i).2]; simp

theorem exists_zariskiChart_linearIndependent_cotangent_logLift [FaithfulSMul k K] (F : EquivariantBoundaryVariety k K 0) (pe : F.p = p) (hz : ExistsZariskiChartWithRegularLogCoordsOfFaithful k) (hb : IsBaseRingOrFinitePBasisField p k)
    (hne : (p : K) ≠ 0 ∨ (p : k) = 0) (hnn : NonUnitsMemBoundaryIdeal F) {W : PointSpace k K} (hW : F.IsBlowupModel W) (hWo : IsOpenSubspace W W)
    {R' : Subalgebra k K} (hR' : R' ∈ W) (hs : IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R') (h1 : (1 : K) ∉ pullback F.X F.π R') :
    ∃ c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) W, R' ∈ spec c'.A ∧
      (∃ (_ : IsLocalRing R') (h : ∀ l ∈ c'.C.xs, ((c'.xA l : c'.A) : K) ∈ R')
        (hm : ∀ l : c'.C.xs, (⟨_, h l l.2⟩ : R') ∈ maximalIdeal R'),
        LinearIndependent (ResidueField R') (fun l : c'.C.xs => (maximalIdeal R').toCotangent ⟨_, hm l⟩)) ∧
      ∀ (c : ZariskiLogChart p (pullback F.X F.π)) (R : Subalgebra k K) (E : Finset K), R ∈ spec c.A → Dominates R' R → (E : Set K) ⊆ R' →
        (∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
          ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K) ^ a l) * w) →
        ∃ (c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) W) (L : LogLift p c.C c''.C) (hle : c.A ≤ c''.A),
          R' ∈ spec c''.A ∧ (∀ x ∈ E, x ∈ c''.A) ∧ (∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
            Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι (Subalgebra.inclusion hle a)) ∧
          ((p : K) = 0 → c.C.g = 0 → c''.C.g = 0) ∧
          ∃ h : c''.n = c'.n, (∀ i, i ∈ c''.C.xs ↔ finCongr h i ∈ c'.C.xs) ∧
            ∀ i, ((c''.xA i : c''.A) : K) = ((c'.xA (finCongr h i) : c'.A) : K) := by
  subst pe
  obtain ⟨c', hc', -, hg, hrsp⟩ := hz K 0 F W W R' hb hne hnn hW hWo hR' hs h1
  refine ⟨c', hc', hrsp, fun c R E hR hd hE hm => ?_⟩
  obtain ⟨c'', L, hle, a1, a2, a3, a4, h, a5, -, a6⟩ := exists_zariskiChart_logLift_of_adicCompletionNoetherian adicCompletionNoetherian k K 0 F W c c' R R' hR hc' hd.1
    (fun x hx _ hu => by by_contra hn; exact (hd.2 ⟨hx, hn⟩).2 hu) E hE ((le_of_mem_spec hR).trans hd.1) h1 hm
  exact ⟨c'', L, hle, a1, a2, a3, fun h0 h' => a4 h' (hg h0), h, a5, a6⟩

theorem nonempty_logLiftChart_of_zariskiChart (sd : DoubleChartSide p C κ k K) {Rs : Subalgebra k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p sd.boundaryIdeal sd.blowupModel) (hn : c.n = n)
    (L : LogLift p C c.C) (hle : sd.R ≤ c.A) (mem : Rs ∈ spec c.A)
    (pi : Ideal.span {Subalgebra.inclusion hle sd.π} = Ideal.span {∏ i, c.xA i ^ c.C.α i})
    (compat : ∀ (a : sd.R) (s : S), Ideal.Quotient.mk _ s = sd.fch.ι a →
      Ideal.Quotient.mk _ (L.Φ s) = c.fch.ι (Subalgebra.inclusion hle a))
    (g0 : (p : k) = 0 → C.g = 0 → c.C.g = 0) (small : ∀ l ∈ c.C.xs, ¬ IsUnitIn Rs (c.xA l : K)) (f₀ : K) (hf₀ : f₀ ∈ sd.T)
    (gen : ∀ f ∈ sd.T, ∃ x ∈ c.A, f = f₀ * x) (δ : Fin c.n → ℕ) (hδ : ∀ l ∉ c.C.xs, δ l = 0)
    (mono : ∃ w : c.A, IsUnit w ∧ f₀ = ((∏ l, c.xA l ^ δ l) * w : c.A)) (z : Ideal c.S) (hzp : z.IsPrime)
    (ccz : c.C.completionIdeal ≤ z) (hz : ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → (s ∈ z ↔ ¬ IsUnitIn Rs (a : K))) :
    Nonempty (LogLiftChart sd Rs) := by
  obtain ⟨n', S', C', A', chart, sub, xA, fch, hx, hpi⟩ := c
  dsimp only at *
  subst hn
  exact ⟨{ S' := S', C' := C', L := L, A' := A', chart := chart, sub := sub, mem := mem, le := hle, x' := xA, familyProperties := fch
           hx := hx, pi := pi, compat := compat, g0 := g0, small := small, f₀ := f₀, hf₀ := hf₀, gen := gen, δ := δ
           hδ := hδ, mono := mono, z := z, prime := hzp, ccz := ccz, hz := hz }⟩

end MonomialUniformizer

theorem doubleChartSide_hasChartAtSncPoints [FaithfulSMul k K] (sd : DoubleChartSide p C κ k K) : HasChartAtSncPoints sd := by
  classical
  intro Rs hRs h1 hsnc
  have hb := sd.b0.base
  have := sd.b0.noeth
  have := (hb.chart sd.chart).1
  obtain ⟨R0, h0, hd⟩ := MonomialUniformizer.exists_mem_spec_dominates_of_mem_blowupModel sd hRs
  have hle0 : sd.R ≤ Rs := (MonomialUniformizer.le_of_mem_spec h0).trans hd.1
  have hπ := MonomialUniformizer.boundaryIdeal_eq_spanIn_uniformizer_of_dominates sd h0 hd
  have hπu : ¬ IsUnitIn Rs (sd.π : K) := fun hu => h1 (by
    rw [hπ]; exact mem_spanIn_singleton_iff.2 ⟨_, hu.2.2, (inv_mul_cancel₀ hu.2.1).symm⟩)
  have hπ0 : ¬ IsUnitIn R0 (sd.π : K) := fun hu => hπu ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  have hprod := MonomialUniformizer.uniformizer_eq_prod_coords_pow_exponent sd fun hu => by
    have := (hb.isU_iff sd.π).2 hu
    exact hπu ⟨hle0 this.1, this.2.1, hle0 this.2.2⟩
  have hWm := (sd.b0.model.var sd.model)
  have hWv : IsNormalVariety sd.blowupModel := hWm.1
  have hWo : IsOpenSubspace sd.blowupModel sd.blowupModel := ⟨subset_rfl, fun R hR => sd.b0.var.pt hWv hR⟩
  have hsP : IsStrictNormalCrossingsPrincipal sd.boundaryIdeal Rs := ⟨hsnc, _, hπ⟩
  obtain ⟨c', hc', ⟨hloc, hmem, hm, hli⟩, hL⟩ :=
    MonomialUniformizer.exists_zariskiChart_linearIndependent_cotangent_logLift sd.F sd.pe sd.existsStrictChart sd.bor sd.pne sd.nn sd.model hWo hRs hsP h1
  obtain ⟨_, hreg, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.exists_regular_monomial_of_isStrictNormalCrossingsPrincipal sd.b0.sncReg sd.blowupModel sd.boundaryIdeal Rs hWv hRs hWm.2.2.2.1.1 hsP
  obtain ⟨f₀, hf₀, hf0, hblc⟩ := (sd.b0.normalizedBlowupProperties.charts (sd.b0.var.spec_var sd.chart) subset_rfl
    (J := fun R' => spanIn R' (sd.T : Set K)) (S := (sd.T : Set K)) ⟨sd.hT, fun _ _ => rfl⟩).1 ⟨hRs, hle0⟩
  have hdiv : ∀ f ∈ sd.T, f / f₀ ∈ Rs := fun f hf => MonomialUniformizer.le_of_mem_spec hblc (Algebra.subset_adjoin
    (isIntegral_algebraMap (x := (⟨f / f₀, Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)⟩ :
      Algebra.adjoin k ((sd.R : Set K) ∪ (fun f => f / f₀) '' (sd.T : Set K))))))
  obtain ⟨r, hr, er⟩ := mem_spanIn_singleton_iff.1 (show ((∏ i, c'.xA i ^ c'.C.α i : c'.A) : K) ∈ spanIn Rs {(sd.π : K)} by
    rw [← hπ]; show _ ∈ pullback _ _ Rs; rw [c'.pi Rs hc']; exact Submodule.subset_span rfl)
  push_cast at er
  have hM := fun m d c hd hc e => MonomialUniformizer.exists_eq_prod_pow_mul_unit_of_mul_eq_monomial_pow (R := Rs) c'.C.xs (fun l => (c'.xA l : K)) c'.C.α c'.C.α_zero hmem hm hli m
    (d := d) (c := c) hd hc e
  obtain ⟨m, cf, hcf, hcR⟩ := sd.cosupp
  obtain ⟨δ, w, hw, hδ, ew⟩ := hM m f₀ (r ^ m * ∑ f : sd.T, cf f * (f / f₀)) (hle0 (sd.hT _ hf₀))
    (mul_mem (pow_mem hr m) (sum_mem fun f _ => mul_mem (hle0 (hcR f)) (hdiv f f.2))) (by
      rw [er, mul_pow, hcf, mul_left_comm, Finset.mul_sum _ _ f₀]
      congr 1
      exact Finset.sum_congr rfl fun f _ => by field_simp)
  have hwU := (hb.isU_iff w).2 hw
  let c : ZariskiLogChart p (pullback sd.F.X sd.F.π) :=
    { n := n, S := S, C := C, A := sd.R, chart := sd.chart, xA := sd.X
      fch := ChartIdealCongruence.congrIdeal sd.fch (by rw [← hprod])
      hx := sd.hX
      pi := fun R hR => by rw [← hprod]; exact MonomialUniformizer.boundaryIdeal_eq_spanIn_uniformizer_of_dominates sd hR ⟨le_rfl, subset_rfl⟩ }
  obtain ⟨c'', L, hle, hmem'', hE, hcomp, hg, hn, hxs, hxA⟩ := hL c R0 (sd.T.image (· / f₀) ∪ {(w : K), (w : K)⁻¹}) h0 hd
    (fun x hx => by
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton] at hx
      rcases hx with ⟨f, hf, rfl⟩ | rfl | rfl
      exacts [hdiv f hf, w.2, hwU.2.2])
    (fun i hi => by
      obtain ⟨e, he⟩ : sd.X i ∣ sd.π := by
        rw [hprod]
        exact (dvd_pow_self _ (by have := C.α_pos i hi; omega)).trans
          (Finset.dvd_prod_of_mem (fun i => sd.X i ^ C.α i) (Finset.mem_univ i))
      obtain ⟨a, w', hw', ha, e'⟩ := hM 1 (sd.X i) (r * e) (hle0 (sd.X i).2) (mul_mem hr (hle0 e.2)) (by
        rw [pow_one, er, he]; push_cast; ring)
      exact ⟨a, w', w'.2, (hb.isU_iff w').2 hw', ha, e'⟩)
  have hπA : ∀ R' ∈ spec c''.A, spanIn R' {(sd.π : K)} = spanIn R' {((∏ i, c''.xA i ^ c''.C.α i : c''.A) : K)} :=
    fun R' hR' => by
      obtain ⟨R1, g1, g2⟩ := MonomialUniformizer.exists_mem_spec_dominates_of_mem_blowupModel sd (c''.sub hR')
      rw [← MonomialUniformizer.boundaryIdeal_eq_spanIn_uniformizer_of_dominates sd g1 g2]; exact c''.pi R' hR'
  have hxa := MonomialUniformizer.toQuotient_prod_pow_exponent_eq_monomial c''.fch c''.xA fun i _ => c''.hx i
  have hnu : ¬ IsUnitIn Rs ((∏ i, c''.xA i ^ c''.C.α i : c''.A) : K) := fun hu => h1 (by
    rw [hπ, hπA Rs hmem'']; exact mem_spanIn_singleton_iff.2 ⟨_, hu.2.2, (inv_mul_cancel₀ hu.2.1).symm⟩)
  have hnn : c''.n = n := by
    have := (hb.chart c''.chart).1
    obtain ⟨δ₀, hδ₀⟩ := sd.delta
    have hk : ∀ a : k, ¬ IsUnit a → ¬ IsUnitIn Rs (algebraMap k K a) := fun a ha hu => by
      have := sd.nn R0 (sd.hFX ▸ h0) a ha
      rw [sd.hFπ] at this
      obtain ⟨t, ht, e⟩ := mem_spanIn_singleton_iff.1 this
      have h0' : (sd.π : K) ≠ 0 := fun h => hu.2.1 (by rw [e, h, mul_zero])
      have ht0 : t ≠ 0 := fun h => hu.2.1 (by rw [e, h, zero_mul])
      refine hπu ⟨hle0 sd.π.2, h0', ?_⟩
      have : (sd.π : K)⁻¹ = t * (algebraMap k K a)⁻¹ := by rw [e]; field_simp
      rw [this]; exact mul_mem (hd.1 ht) hu.2.2
    exact (LogPrincipalizationOfFrames.DepthDimension.dimAddPDegreeEq_unique (MonomialUniformizer.dimAddPDegreeEq_of_not_isUnitIn c''.fch hxa hmem'' hnu) (hδ₀ Rs ⟨_, c''.chart, hmem''⟩ hk)).trans
      (LogPrincipalizationOfFrames.DepthDimension.dimAddPDegreeEq_unique (hδ₀ R0 ⟨_, sd.chart, h0⟩ fun a ha hu => hk a ha ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩)
        (MonomialUniformizer.dimAddPDegreeEq_of_not_isUnitIn sd.fch sd.hπ h0 hπ0))
  obtain ⟨z, hzp, hcz, hz⟩ := MonomialUniformizer.exists_isPrime_completionIdeal_le_mem_iff_not_isUnitIn c''.fch hxa hmem'' hnu
  have hsmall : ∀ l ∈ c''.C.xs, ¬ IsUnitIn Rs (c''.xA l : K) := fun l hl hu => by
    rw [hxA] at hu
    exact hm ⟨_, (hxs l).1 hl⟩ ((hb.isU_iff ⟨_, hmem _ ((hxs l).1 hl)⟩).1 hu)
  have hwA : (w : K) ∈ c''.A := hE _ (by simp)
  have hwA' : (w : K)⁻¹ ∈ c''.A := hE _ (by simp)
  have hmono : f₀ = ((∏ l, c''.xA l ^ δ (finCongr hn l)) * ⟨w, hwA⟩ : c''.A) := by
    push_cast
    rw [ew, ← (finCongr hn).prod_comp]
    simp only [hxA]
  have hpi : Ideal.span {Subalgebra.inclusion hle sd.π} = Ideal.span {∏ i, c''.xA i ^ c''.C.α i} := by
    have d : ∀ a b : c''.A, (∀ R' ∈ spec c''.A, (a : K) ∈ spanIn R' {(b : K)}) → b ∣ a := fun a b h => by
      obtain ⟨t, ht, e⟩ := mem_spanIn_singleton_iff.1 (hb.span_local.2 h)
      exact ⟨⟨t, ht⟩, Subtype.ext (e.trans (mul_comm _ _))⟩
    refine Ideal.span_singleton_eq_span_singleton.2 (associated_of_dvd_dvd (d _ _ fun R' hR' => ?_) (d _ _ fun R' hR' => ?_))
    · show _ ∈ spanIn R' {(sd.π : K)}
      rw [hπA R' hR']; exact Submodule.subset_span rfl
    · rw [← hπA R' hR']; exact Submodule.subset_span rfl
  exact MonomialUniformizer.nonempty_logLiftChart_of_zariskiChart sd c'' hnn L hle hmem'' hpi hcomp
    (fun h0 => hg (by rw [← map_natCast (algebraMap k K), h0, map_zero])) hsmall f₀ hf₀
    (fun f hf => ⟨f / f₀, hE _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)), by field_simp⟩)
    (fun l => δ (finCongr hn l)) (fun l hl => hδ _ fun h => hl ((hxs l).2 h))
    ⟨⟨w, hwA⟩, IsUnit.of_mul_eq_one ⟨_, hwA'⟩ (Subtype.ext (mul_inv_cancel₀ hwU.2.1)), hmono⟩ z hzp hcz hz

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
