import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.KaehlerRankCount
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.DifferentialBasisModP
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartBoundaryRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatLocalMapToToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatDimensionFormula
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularOfFlatFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LocalFlatnessCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.DifferentialRankCount
open IsLocalRing KaehlerDifferential TensorProduct Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceComplementIdeal Module
universe u

theorem rankAddNumVarsEqDimAddPDegree (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : RecentredToricChart.RankAddNumVarsEqDimAddPDegree Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ A P hP r Q e α T δ _ hα ⟨_, _, d, b, hb, hdim⟩
  obtain ⟨z, _, hz, φ, _, hfl, hφ⟩ := existsFlatLocalMapToToricChart Λ p κ red ee m sb t ph hB K A Q e α T _ ⟨P, hP, rfl⟩ hα
  let _ := algebraMonoidAlgebra T.T.toToricFPair
  have := T.T.noeth
  have := T.noeth
  have hD := toricChartKrullDimEq_of_flat_of_formallyEtale FlatnessAndRegularity.flatOfFlatModRegularElement FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat p Q T.S T.T z hz
  have hreg := MonomialQuotientRegularity.isRegularLocalRing_localizationAt_quotient_monomialIdeal FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular T.T.toToricFPair z hz.pz
  set J := Ideal.span {const ULiftInt Q (LocalizationAt z) (p : ULiftInt)} ⊔ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) (nonUnitExponents ULiftInt Q T.S z) with hJ
  have hχ : ∀ q : Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt Q (LocalizationAt z) q = algebraMap T.S (LocalizationAt z) (T.T.χ (.ofAdd q)) := fun q => by
    rw [← monomial_eq_character T.T.toToricFPair q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial, ← IsScalarTower.algebraMap_apply]
  have hu : ∀ q : Q, (q : Fin r → ℤ) ∈ unitFace ULiftInt Q T.S z ↔ T.T.χ (.ofAdd q) ∉ z := fun q => by
    rw [← monomial_eq_character T.T.toToricFPair q]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨q.2, h⟩⟩
  have hpJ : (p : LocalizationAt z) ∈ J := Ideal.mem_sup_left (by rw [const_natCast]; exact Ideal.mem_span_singleton_self _)
  have hχJ : ∀ q : Q, T.T.χ (.ofAdd q) ∈ z → algebraMap T.S (LocalizationAt z) (T.T.χ (.ofAdd q)) ∈ J := fun q h =>
    Ideal.mem_sup_right (Ideal.subset_span ⟨q, ⟨q.2, fun h' => (hu q).1 h' h⟩, (hχ q).symm⟩)
  let ψ : T.S →+* LocalizationAt z ⧸ J := (Ideal.Quotient.mk J).comp (algebraMap _ _)
  have hmk : IsLocalHom (Ideal.Quotient.mk J) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hψ : ∀ s, IsUnit (ψ s) ↔ s ∉ z := fun s =>
    (isUnit_map_iff (Ideal.Quotient.mk J) _).trans (IsLocalization.AtPrime.isUnit_to_map_iff (LocalizationAt z) z s)
  have hE : CharP (LocalizationAt z ⧸ J) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk J)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hpJ)
  have hk : CharP (ResidueField (LocalizationAt z ⧸ J)) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (residue _), CharP.cast_eq_zero, map_zero])
  obtain ⟨_, hrk⟩ := finrank_residueField_kaehler_eq_rank_add T.T.toToricFPair (LocalizationAt z ⧸ J) ψ (fun y => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj z.primeCompl y
      exact ⟨a, s, (hψ _).2 s.2, (map_mul _ _ _).symm.trans (congrArg _ h)⟩)
    (fun g g0 g1 g2 => by
      let g₁ : LocalizationAt z →+* _ := IsLocalization.lift (M := z.primeCompl) (g := g) fun s => g2 s ((hψ _).2 s.2)
      have hg : ∀ s, g₁ (algebraMap _ _ s) = g s := IsLocalization.lift_eq _
      refine ⟨Ideal.Quotient.lift J g₁ fun a ha => (show J ≤ RingHom.ker g₁ from sup_le ?_ ?_) ha, RingHom.ext hg⟩
      · rw [Ideal.span_singleton_le_iff_mem, const_natCast, RingHom.mem_ker, map_natCast, ← map_natCast g, g0]
      · refine Ideal.span_le.2 ?_
        rintro _ ⟨q, hq, rfl⟩
        exact (congrArg g₁ (hχ q)).trans ((hg _).trans (g1 q fun h => hq.2 ((hu q).2 ((hψ _).1 h)))))
    (fun q h => Ideal.Quotient.eq_zero_iff_mem.2 (hχJ q (not_not.1 (mt (hψ _).2 h)))) (unitFace ULiftInt Q T.S z) (fun _ h => h.1)
    fun q => (hu q).trans (hψ _).symm
  have hFJ : Ideal.span {algebraMap T.S (LocalizationAt z) T.T.definingElement} ≤ J := by
    rw [Ideal.span_singleton_le_iff_mem, ToricChart.definingElement, map_sub, map_mul, map_natCast]
    exact sub_mem hpJ (J.mul_mem_right _ (hχJ _ hz.αz))
  let π : LocalizationQuotient z T.T.definingElement →+* LocalizationAt z ⧸ J := Ideal.Quotient.factor hFJ
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hFJ
  have : Nontrivial (LocalizationQuotient z T.T.definingElement) := π.domain_nontrivial
  have : IsLocalRing (LocalizationQuotient z T.T.definingElement) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom π := .of_surjective _ hπ
  have hle := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P
  have h1 : ∀ s : T.S, ∃ a, Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) s) - φ a ∈ (maximalIdeal (localizationAt A P)).map φ := fun s => by
    obtain ⟨a, y, h⟩ := (T.O.modπ 1).1 s
    obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (T.O.ι a)
    rw [← hs', ← map_sub, Ideal.Quotient.eq, pow_one] at h
    have hx := hφ ⟨unitMonomial e α, T.emem α T.αint.1⟩ (hle (T.emem α T.αint.1)) T.T.interiorCharacter (by
      have := T.echi T.T.α
      simp only [T.hα] at this
      exact this)
    refine ⟨⟨a, hle a.2⟩, ?_⟩
    rw [hφ a _ s' hs'.symm, ← map_sub, ← map_sub, show Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) (s - s')) =
      Ideal.Quotient.mk (Ideal.span {algebraMap T.S (LocalizationAt z) T.T.definingElement}) (algebraMap _ _ (T.T.interiorCharacter * y)) from Ideal.Quotient.eq.2 (by
        rw [← map_sub, ← Set.image_singleton, ← Ideal.map_span]; exact Ideal.mem_map_of_mem _ h), map_mul, map_mul, ← hx]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ fun hu => hα.2 ?_)
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hv' : unitMonomial e α * (v : K) = 1 := congrArg Subtype.val hv
    exact ⟨hα.1, left_ne_zero_of_mul_eq_one hv', by rw [← eq_inv_of_mul_eq_one_right hv']; exact v.2⟩
  have hm : (maximalIdeal (localizationAt A P)).map φ ≤ maximalIdeal _ := Ideal.map_le_iff_le_comap.2 fun c hc => map_nonunit φ c hc
  have h2 : ∀ o, ∃ a, o - φ a ∈ (maximalIdeal (localizationAt A P)).map φ := fun o => by
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective o
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj z.primeCompl o
    obtain ⟨a₁, e₁⟩ := h1 a
    obtain ⟨a₂, e₂⟩ := h1 s
    obtain ⟨v, rfl⟩ : IsUnit a₂ := by_contra fun hn => (by simpa using add_mem (hm e₂) (map_nonunit φ a₂ hn) :
      Ideal.Quotient.mk _ (algebraMap T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) s) ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient z T.T.definingElement)) ((IsLocalization.map_units _ s).map _)
    refine ⟨a₁ * ↑v⁻¹, (Ideal.mul_unit_mem_iff_mem _ (v.isUnit.map φ)).1 ?_⟩
    rw [← h, map_mul] at e₁
    rw [sub_mul, ← map_mul φ, Units.inv_mul_cancel_right]
    convert sub_mem e₁ (Ideal.mul_mem_left _ (Ideal.Quotient.mk _ o) e₂) using 1
    ring
  have h3 : (maximalIdeal (localizationAt A P)).map φ = maximalIdeal _ := hm.antisymm fun o ho => by
    obtain ⟨a, ha⟩ := h2 o
    simpa using add_mem ha (Ideal.mem_map_of_mem φ (show a ∈ maximalIdeal _ from fun hu =>
      (by simpa using sub_mem ho (hm ha) : φ a ∈ maximalIdeal _) (hu.map φ)))
  let _ : Algebra A (localizationAt A P) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (localizationAt A P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP hle
  have : IsNoetherianRing (localizationAt A P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  let _ := φ.toAlgebra
  have : Module.Flat (localizationAt A P) (LocalizationQuotient z T.T.definingElement) := hfl
  have : IsLocalHom (algebraMap (localizationAt A P) (LocalizationQuotient z T.T.definingElement)) := ‹IsLocalHom φ›
  have h4 := FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat (localizationAt A P) (LocalizationQuotient z T.T.definingElement)
  rw [show algebraMap (localizationAt A P) (LocalizationQuotient z T.T.definingElement) = φ from rfl, h3,
    ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient
      (maximalIdeal (LocalizationQuotient z T.T.definingElement))).1 inferInstance), add_zero] at h4
  have h5 : Function.Bijective (ResidueField.map (π.comp φ)) := ⟨RingHom.injective _, fun y => by
    obtain ⟨y, rfl⟩ := residue_surjective y
    obtain ⟨o, rfl⟩ := hπ y
    obtain ⟨a, ha⟩ := h2 o
    refine ⟨residue _ a, ?_⟩
    rw [ResidueField.map_residue, eq_comm, ← sub_eq_zero, ← RingHom.map_sub (residue (LocalizationAt z ⧸ J)), residue_eq_zero_iff, RingHom.comp_apply, ← RingHom.map_sub π]
    exact map_nonunit π _ (hm ha)⟩
  have h6 := ringKrullDim_add_eq_finrank_kaehlerDifferential p (LocalizationAt z ⧸ J) _ ((isPBasis_iff_isPBasisOfRing _).2
    ((isPBasisOfRing_map_ringEquiv_iff (RingEquiv.ofBijective _ h5) b).2 ((isPBasis_iff_isPBasisOfRing b).1 hb)))
  have h7 : finrank ℤ (Submodule.span ℤ (unitFace ULiftInt Q T.S z)) ≤ r := (Submodule.finrank_le _).trans (finrank_fin_fun ℤ).le
  rw [← h4, hD, add_assoc, h6, hrk, rankModSpan] at hdim
  have h8 : r - finrank ℤ (Submodule.span ℤ (unitFace ULiftInt Q T.S z)) + (finrank ℤ (Submodule.span ℤ (unitFace ULiftInt Q T.S z)) + T.c) = δ := by
    exact_mod_cast hdim
  omega

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.DifferentialRankCount
