import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ParamIdealAdicCompleteness
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ClosureCompletionNoetherian
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PBasisMaps
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.ThickLocalUniformization.MonomialNormsOnBall
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness IsLocalRing
variable {p : ℕ} [Fact p.Prime] [CharP Ω p] {κ : Subfield Ω} {K : IntermediateField k Ω}

theorem isValuationLocal_centerRing (C : ValuationChart (normValuation Ω) K) : IsValuationLocal C.R.toSubring :=
  ⟨fun _ hf => normValuation_le_one_iff.1 (C.valuation_le_one hf), fun _ hf h => C.inv_mem hf (normValuation_eq_one_iff.2 h)⟩

theorem isNoetherianRing_centerRing_and_small_mem_pow (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (C : ValuationChart (normValuation Ω) K) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) :
    IsNoetherianRing C.R.toSubring ∧ ∀ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ a : C.R.toSubring, ‖(a : Ω)‖ < ε → a ∈ normLtOneIdeal C.R.toSubring ^ N := by
  refine isNoetherianRing_and_chevalley_of_isThickPBasisRing (p := p) K.toSubfield (Desingularization.restrict (normValuation Ω) K) (fun _ => rfl) _ _ (isThickPBasisRing_comap_chartRing p hk C hT) ?_ (isValuationLocal_centerRing C).le
  ext x
  exact ⟨fun hx => ⟨⟨x, C.mem_of_mem_centerRing hx⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ hy⟩

theorem centerRing_over_subfield_of_le (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κ)
    (hκ : κ.toSubring ≤ C.R.toSubring) : letI := algebraOfLE hκ; Algebra.EssFiniteType κ C.R.toSubring := by
  classical
  letI := algebraOfLE hκ
  obtain ⟨A, hA, hR⟩ := hG
  obtain ⟨S, hS⟩ := hA.exists_finset_eq_adjoin_union
  have hAR : ∀ f ∈ A, f ∈ C.R := fun f hf => by
    have : f ∈ (C.R : Set Ω) := by rw [hR]; exact le_centerSubalgebra A hf
    exact this
  have hSA : ∀ f ∈ S, f ∈ A := fun f hf => hS ▸ Algebra.subset_adjoin (Or.inr hf)
  let σ : Finset C.R.toSubring := S.attach.image fun f => ⟨f.1, hAR _ (hSA _ f.2)⟩
  have key : ∀ f (hf : f ∈ A), (⟨f, hAR f hf⟩ : C.R.toSubring) ∈ Algebra.adjoin κ (σ : Set C.R.toSubring) := by
    intro f hf
    have hf' : f ∈ Algebra.adjoin κ (S : Set Ω) := (mem_adjoin_union_iff_mem_adjoin hk κ _).1 (hS ▸ hf)
    have : ∀ (h : f ∈ C.R), (⟨f, h⟩ : C.R.toSubring) ∈ Algebra.adjoin κ (σ : Set C.R.toSubring) := by
      have hA' : ∀ g ∈ Algebra.adjoin κ (S : Set Ω), g ∈ C.R := fun g hg => hAR g (hS ▸ (mem_adjoin_union_iff_mem_adjoin hk κ _).2 hg)
      clear hf
      induction hf' using Algebra.adjoin_induction with
      | mem x hx => exact fun _ => Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
      | algebraMap c => exact fun _ => Subalgebra.algebraMap_mem _ c
      | add x y hx hy ix iy => exact fun _ => add_mem (ix (hA' x hx)) (iy (hA' y hy))
      | mul x y hx hy ix iy => exact fun _ => mul_mem (ix (hA' x hx)) (iy (hA' y hy))
    exact this _
  refine (Algebra.essFiniteType_iff _ _).2 ⟨σ, fun s => ?_⟩
  have hs : (s : Ω) ∈ centerLocalization (normValuation Ω) A := by rw [← hR]; exact s.2
  obtain ⟨g, hg, h, hh, h1, e⟩ := hs
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  refine ⟨⟨h, hAR h hh⟩, key h hh, (isUnit_iff_norm_eq_one (isValuationLocal_centerRing C) _).2 (normValuation_eq_one_iff.1 h1), ?_⟩
  have : s * ⟨h, hAR h hh⟩ = ⟨g, hAR g hg⟩ := Subtype.ext (by change (s : Ω) * h = g; rw [e]; field_simp)
  rw [this]; exact key g hg

theorem isChartRing_centerRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κ) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) : IsChartRing κ C.R.toSubring :=
  have hκ : κ.toSubring ≤ C.R.toSubring := (isBoundedAlgebraOverGround_centerRing (p := p) hG).gr
  isChartRing_of_isNoetherianRing hκ (isValuationLocal_centerRing C) (isNoetherianRing_centerRing_and_small_mem_pow hk p C hT).1 (centerRing_over_subfield_of_le hk hG hκ) (isNoetherianRing_centerRing_and_small_mem_pow hk p C hT).2

abbrev centerRingClosure (C : ValuationChart (normValuation Ω) K) : Subring Ω := C.R.toSubring.topologicalClosure
noncomputable def toCenterRingClosure (C : ValuationChart (normValuation Ω) K) : C.R →+* centerRingClosure C := Subring.inclusion C.R.toSubring.le_topologicalClosure
noncomputable def coordInClosure (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : centerRingClosure C := toCenterRingClosure C (coordInRing C i)

variable [CompleteSpace Ω]

theorem isClosureCompletion_centerRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (C : ValuationChart (normValuation Ω) K) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) : letI := isLocalRing_chartRing C
    ValuationClosure.IsClosureCompletion (normValuation Ω) C.R.val.toRingHom (centerRingClosure C).subtype (toCenterRingClosure C) (paramInRing C) := by
  letI := isLocalRing_chartRing C
  have hm : normLtOneIdeal C.R.toSubring = Ideal.span (Set.range (paramInRing C)) := by
    rw [span_paramInRing C]; ext f
    exact (mem_normLtOneIdeal_iff (isValuationLocal_centerRing C).le f).trans (normValuation_lt_one_iff.symm.trans (mem_maximalIdeal_chartRing_iff C f).symm)
  refine ⟨ValuationTransport.isCompleteValuation_nnnormValuation Ω, Subtype.val_injective, fun _ => rfl, fun x => ?_, fun r => C.valuation_le_one r.2,
    fun r => mem_maximalIdeal_chartRing_iff C r, span_paramInRing C, fun N => ?_⟩
  · have : x ∈ Set.range (centerRingClosure C).subtype ↔ x ∈ closure (C.R : Set Ω) :=
      ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [this, Metric.mem_closure_iff]
    constructor
    · intro h ε hε
      obtain ⟨b, hb, hd⟩ := h ε hε
      exact ⟨b, ⟨⟨b, hb⟩, rfl⟩, by rw [dist_eq_norm] at hd; exact_mod_cast hd⟩
    · intro h ε hε
      obtain ⟨_, ⟨b, rfl⟩, hd⟩ := h ⟨ε, hε.le⟩ hε
      exact ⟨b, b.2, by rw [dist_eq_norm]; exact_mod_cast hd⟩
  · obtain ⟨ε, hε, h⟩ := (isNoetherianRing_centerRing_and_small_mem_pow hk p C hT).2 N
    exact ⟨⟨ε, hε.le⟩, hε, fun r hr => hm ▸ h r (by exact_mod_cast hr)⟩

structure IsNoetherianLocalClosure (p : ℕ) (C : ValuationChart (normValuation Ω) K) : Prop where
  noeth : IsNoetherianRing (centerRingClosure C)
  loc : IsValuationLocal (centerRingClosure C)
  pb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (coordInClosure C)
  max : ∀ s : centerRingClosure C, ‖(s : Ω)‖ < 1 → s ∈ Ideal.span (Set.range (toCenterRingClosure C ∘ paramInRing C))
  dec : ∀ (N : ℕ) (s : centerRingClosure C), ∃ r : C.R, s - toCenterRingClosure C r ∈ Ideal.span (Set.range (toCenterRingClosure C ∘ paramInRing C)) ^ N
  res : ∀ s : centerRingClosure C, ∃ r : C.R, ‖(s : Ω) - r‖ < 1

theorem isNoetherianLocalClosure_centerRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (C : ValuationChart (normValuation Ω) K) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) : IsNoetherianLocalClosure p C := by
  letI := isLocalRing_chartRing C
  have h := isClosureCompletion_centerRing hk p C hT
  haveI := C.isNoetherianRing_centerRing hk
  haveI := h.isLocalRing
  obtain ⟨c, hc, hb⟩ := AdmissibleGaussIdeals.exists_pos_mul_valuation_pow_le_sum_pMonomial (isThickPBasisRing_comap_chartRing p hk C hT)
  have hp := h.isPBasis_comp (p := p) (coordInRing C ∘ finIdxEquiv C) (isPBasis_comp_equiv _ (isPBasis_coordInRing C hk)) c hc (fun a I => by
    have := hb (fun I => ⟨a I, C.mem_of_mem_centerRing (a I).2⟩) I
    refine this.trans (le_of_eq ?_)
    change normValuation Ω _ = normValuation Ω _
    congr 1
    simp [pMonomial, coordInField, coordInRing])
  haveI : CharP (centerRingClosure C) p := RingHom.charP (centerRingClosure C).subtype Subtype.val_injective p
  refine ⟨h.isNoetherianRing h.exists_sub_mem_paramIdeal_pow h.isAdicComplete_paramIdeal, ⟨fun x hx => normValuation_le_one_iff.1 (h.le_one ⟨x, hx⟩), fun x hx h1 => ?_⟩, ?_,
    fun s hs => ?_, h.exists_sub_mem_paramIdeal_pow, fun s => (h.exists_sub_lt_one s).imp fun r hr => normValuation_lt_one_iff.1 hr⟩
  · obtain ⟨u, hu⟩ := ((h.isUnit_iff ⟨x, hx⟩).2 (normValuation_eq_one_iff.2 h1)).exists_right_inv
    have e : x * (u : Ω) = 1 := congrArg Subtype.val hu
    rw [← eq_inv_of_mul_eq_one_right e]; exact u.2
  · have := isPBasis_comp_equiv (finIdxEquiv C).symm hp
    convert this using 1
    funext i; simp [coordInClosure]
  · change s ∈ ValuationClosure.paramIdeal _ _
    rw [h.paramIdeal_eq_maximalIdeal, h.mem_maximalIdeal_iff_lt_one]; exact normValuation_lt_one_iff.2 hs

omit [CompleteSpace Ω] in
theorem norm_monomial_injective (C : ValuationChart (normValuation Ω) K) : Function.Injective fun α : Fin C.r → ℕ => ‖∏ i, C.x i ^ α i‖ := by
  intro α β h
  have h0 : ∀ i, normValuation Ω (C.x i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (C.monomialCoords_ne_zero i)
  have h1 : ∏ i, normValuation Ω (C.x i) ^ α i = ∏ i, normValuation Ω (C.x i) ^ β i := by
    have : normValuation Ω (∏ i, C.x i ^ α i) = normValuation Ω (∏ i, C.x i ^ β i) := NNReal.eq h
    simpa only [map_prod, map_pow] using this
  have := C.valIndep.2 (fun i => (α i : ℤ) - β i) (by
    simp only [zpow_sub₀ (h0 _), zpow_natCast, Finset.prod_div_distrib, h1]
    exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)))
  funext i; have := congrFun this i; simp only [Pi.zero_apply] at this; omega

omit [CompleteSpace Ω] in
theorem adaptedCoordinatePoint_of_isPBasis (ho : IsNormSurjective Ω) (C : ValuationChart (normValuation Ω) K) (T : Subring Ω) (hT : IsValuationLocal T) (ι : C.R →+* T) (hι : ∀ r, (ι r : Ω) = r)
    (hp : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p fun i => ι (coordInRing C i))
    (hm : ∀ s : T, ‖(s : Ω)‖ < 1 → s ∈ Ideal.span (Set.range (ι ∘ paramInRing C))) : MonomialBoundsOnBall.AdaptedCoordinatePoint p (fun i => ι (coordInRing C i)) T.subtype := by
  refine ⟨hp, fun f => hT.le f f.2, fun f hf => ?_, fun i => ?_, fun j => ?_, fun i => ?_, ?_, ho⟩
  · have h1 : ‖(f : Ω)‖ < 1 := lt_of_le_of_ne (hT.le f f.2) fun h => hf ((isUnit_iff_norm_eq_one hT f).2 h)
    refine Ideal.span_mono ?_ (hm f h1)
    rintro _ ⟨j, rfl⟩
    refine ⟨finSumFinEquiv.symm j, congrArg ι (Subtype.ext ?_)⟩
    simp only [paramInRing, coordInRing]
    rcases finSumFinEquiv.symm j with a | a <;> rfl
  · change ‖(ι _ : Ω)‖ < 1; rw [hι]; exact normValuation_lt_one_iff.1 (C.x_mem i).2
  · change ‖(ι _ : Ω)‖ < 1; rw [hι]; exact normValuation_lt_one_iff.1 (C.y_mem j).2
  · change (ι _ : Ω) ≠ 0; rw [hι]; exact C.monomialCoords_ne_zero i
  · convert norm_monomial_injective C using 3 with α
    simp only [MonomialBoundsOnBall.xMonomial, map_prod, map_pow]
    exact Finset.prod_congr rfl fun i _ => congrArg (· ^ α i) (hι _)

omit [CompleteSpace Ω] [IsUltrametricDist Ω] in
theorem ringHom_apply_eq_of_mem_bot (p : ℕ) [Fact p.Prime] [CharP Ω p] {T : Type u} [CommRing T] (j σ : T →+* Ω) (hj : Function.Injective j)
    (x : T) (hx : j x ∈ (⊥ : Subfield Ω)) : σ x = j x := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : Ω) = j x := by
    letI : Algebra (ZMod p) Ω := ZMod.algebra Ω p
    have : (⊥ : Subfield Ω) ≤ (algebraMap (ZMod p) Ω).fieldRange := bot_le
    obtain ⟨c, hc⟩ := this hx
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
    exact ⟨n, by rw [← hc, map_intCast]⟩
  have : x = n := hj (by rw [← hn, map_intCast])
  rw [this, map_intCast, map_intCast]

theorem exists_monomial_hull_of_subring (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (C : ValuationChart (normValuation Ω) K) (T : Subring Ω)
    (hN : IsNoetherianRing T) (hT : IsValuationLocal T) (ι : C.R →+* T) (hι : ∀ r, (ι r : Ω) = r)
    (hd : MonomialBoundsOnBall.AdaptedCoordinatePoint p (fun i => ι (coordInRing C i)) T.subtype) (S : Subalgebra k Ω) (hS : S.toSubring ≤ T) (z : S) :
    ∃ E : Finset (Fin C.r → ℕ), ((z : Ω) ≠ 0 → E.Nonempty) ∧
      (∀ b : ℝ, (∀ π, IsInUnitBall S C.x π → ‖π z‖ ≤ b) → ∀ α ∈ E, ‖∏ i, C.x i ^ α i‖ ≤ b) ∧
      ∀ (μ : Ω) (T' : Subring Ω), T ≤ T' → (∀ α ∈ E, (∏ i, C.x i ^ α i) / μ ∈ T') → (z : Ω) / μ ∈ T' := by
  haveI := isLocalRing_of_isValuationLocal hT
  haveI : CharP T p := RingHom.charP T.subtype Subtype.val_injective p
  have hx : ∀ α, ((MonomialBoundsOnBall.xMonomial (fun i => ι (coordInRing C i)) α : T) : Ω) = ∏ i, C.x i ^ α i := fun α => by
    simp only [MonomialBoundsOnBall.xMonomial]; push_cast
    exact Finset.prod_congr rfl fun i _ => congrArg (· ^ α i) (hι _)
  obtain ⟨E, h1, h2, h3⟩ := MonomialBoundsOnBall.memSpanMonomialsBoundedOnBall p T Ω _ _ hd ⟨z, hS z.2⟩
  refine ⟨E, fun h0 => h1 fun h => h0 (congrArg Subtype.val h), fun b hb α hα => ?_, fun μ T' hle hE => ?_⟩
  · have hb' : ∀ θ : ℝ, θ < 1 → θ * ‖∏ i, C.x i ^ α i‖ ≤ b := fun θ hθ => by
      obtain ⟨σ, ⟨-, ⟨δ, hδ, hc⟩, hfx, -⟩, hσ⟩ := h3 α hα θ hθ
      let π : S →ₐ[k] Ω :=
        { σ.comp (Subring.inclusion hS) with
          commutes' := fun c => ringHom_apply_eq_of_mem_bot p T.subtype σ Subtype.val_injective ⟨_, hS (S.algebraMap_mem c)⟩ (hk c) }
      have := hb π ⟨⟨δ, hδ, fun f => hc ⟨f, hS f.2⟩⟩, fun i f hf => by
        have e : (⟨f, hS f.2⟩ : T) = ι (coordInRing C (Sum.inl i)) := Subtype.ext (hf.trans (hι (coordInRing C (Sum.inl i))).symm)
        have : π f = f := by
          change σ ⟨f, hS f.2⟩ = f
          rw [e, hfx i]; exact (hι _).trans hf.symm
        rw [this, sub_self, norm_zero]; exact norm_pos_iff.2 (C.monomialCoords_ne_zero i)⟩
      rw [← hx]; exact hσ.trans this
    by_contra hlt
    push_neg at hlt
    set m := ‖∏ i, C.x i ^ α i‖
    have hb0 : 0 ≤ b := by simpa using hb' 0 zero_lt_one
    have hm : 0 < m := hb0.trans_lt hlt
    have := hb' ((b / m + 1) / 2) (by have := (div_lt_one hm).2 hlt; linarith)
    have e : (b / m + 1) / 2 * m = (b + m) / 2 := by field_simp
    rw [e] at this; linarith
  · have : ∀ g ∈ Ideal.span (MonomialBoundsOnBall.xMonomial (fun i => ι (coordInRing C i)) '' (E : Set (Fin C.r → ℕ))), (g : Ω) / μ ∈ T' := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx' => obtain ⟨α, hα, rfl⟩ := hx'; rw [hx]; exact hE α hα
      | zero => simpa using T'.zero_mem
      | add x y _ _ ix iy => rw [Subring.coe_add, add_div]; exact add_mem ix iy
      | smul a x _ ix => rw [smul_eq_mul, Subring.coe_mul, mul_div_assoc]; exact mul_mem (hle a.2) ix
    exact this _ h2

variable [IsAlgClosed Ω]

theorem mem_centerRingClosure_of_mem_localHenselization (C : ValuationChart (normValuation Ω) K) (hN : IsNoetherianRing C.R.toSubring) {z : Ω} (hz : z ∈ localHenselization κ C.R) : z ∈ centerRingClosure C := by
  rw [localHenselization_centerRing_eq_henselValues] at hz
  exact completionImage_subset_closure (isValuationLocal_centerRing C).le hN (henselValues_subset_completionImage (isValuationLocal_centerRing C).le hN hz)

theorem div_mem_localHenselization_of_mem_closure (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κ) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) {z b : Ω} (hz : z ∈ localHenselization κ C.R) (hb : b ∈ localHenselization κ C.R)
    (hq : z / b ∈ centerRingClosure C) : z / b ∈ localHenselization κ C.R := by
  rw [localHenselization_centerRing_eq_henselValues] at hz hb ⊢
  exact div_mem_henselValues_of_mem_completionImage (isChartRing_centerRing hk p hG hT) hz hb
    (closure_subset_completionImage (isValuationLocal_centerRing C).le (isNoetherianRing_centerRing_and_small_mem_pow hk p C hT).1 (isNoetherianRing_centerRing_and_small_mem_pow hk p C hT).2 hq)

theorem div_mem_localHenselization_of_denominator_mem (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κ) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) {z μ : Ω} (hz : z ∈ localHenselization κ C.R) (hμ : μ ∈ K)
    (hq : z / μ ∈ centerRingClosure C) : z / μ ∈ localHenselization κ C.R := by
  have H : IsBoundedAlgebraOverGround p κ C.R := isBoundedAlgebraOverGround_centerRing hG
  obtain ⟨g, hg, h, hh, h0, rfl⟩ := C.exists_eq_div hμ
  rw [div_div_eq_mul_div] at hq ⊢
  exact div_mem_localHenselization_of_mem_closure hk p hG hT (H.mem_henselizationSubalgebra_iff.1 (mul_mem (H.mem_henselizationSubalgebra_iff.2 hz) (H.le_henselizationSubalgebra hh))) (H.mem_henselizationSubalgebra_iff.1 (H.le_henselizationSubalgebra hg)) hq

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
