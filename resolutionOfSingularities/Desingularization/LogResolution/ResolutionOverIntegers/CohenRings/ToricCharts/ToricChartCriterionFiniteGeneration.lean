import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartCriterionOfPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NormalityOfLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartCriterionAway
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartCriterion
universe u

theorem exists_smul_mem_span_D_map {B1 B2 : Type*} [CommRing B1] [CommRing B2] (φ : B1 →+* B2) (W : Submonoid B2)
    (hφ : ∀ z : B2, ∃ a s : B1, IsUnit (φ s) ∧ z * φ s = φ a) (T : Set B1)
    (hT : ∀ ω : Ω[B1⁄ℤ], ∃ s : B1, φ s ∈ W ∧ s • ω ∈ Submodule.span B1 (D ℤ B1 '' T)) (ω : Ω[B2⁄ℤ]) :
    ∃ w ∈ W, w • ω ∈ Submodule.span B2 (D ℤ B2 '' (φ '' T)) := by
  have htop := span_D_map_eq_top_of_span_D_localization φ hφ Set.univ fun ω => ⟨1, by rw [map_one]; exact isUnit_one, by
    rw [one_smul, Set.image_univ, KaehlerDifferential.span_range_derivation]; trivial⟩
  let _ := φ.toAlgebra
  set M := Submodule.span B2 (D ℤ B2 '' (φ '' T)) with hM
  have hmap : ∀ ω ∈ Submodule.span B1 (D ℤ B1 '' T), KaehlerDifferential.map ℤ ℤ B1 B2 ω ∈ M := by
    intro ω hω
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      rw [KaehlerDifferential.map_D]
      exact Submodule.subset_span ⟨φ t, ⟨t, ht, rfl⟩, rfl⟩
    | zero => rw [map_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
    | smul c x _ hx =>
      rw [LinearMap.map_smul, ← algebraMap_smul B2 c]
      exact M.smul_mem _ hx
  have hω := htop.ge (Submodule.mem_top (x := ω))
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨b, -, rfl⟩, rfl⟩ := hx
    obtain ⟨s, hs, hsb⟩ := hT (D ℤ B1 b)
    have h1 := hmap _ hsb
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul B2 s] at h1
    exact ⟨φ s, hs, h1⟩
  | zero => exact ⟨1, W.one_mem, by rw [smul_zero]; exact M.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    refine ⟨a * b, W.mul_mem ha hb, ?_⟩
    rw [smul_add]
    exact M.add_mem (by rw [mul_comm, mul_smul]; exact M.smul_mem _ hx) (by rw [mul_smul]; exact M.smul_mem _ hy)
  | smul c x _ hx =>
    obtain ⟨a, ha, hx⟩ := hx
    exact ⟨a, ha, by rw [smul_comm]; exact M.smul_mem _ hx⟩

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem exists_smul_mem_span_monomialParameterSet_of_le (A B : Subalgebra Λ K) (hAB : A ≤ B) (a : A) {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (y : Fin c → K) (P' : Ideal B) [P'.IsPrime]
    (hloc : ∀ z : B, ∃ x s : A, IsUnit (Subalgebra.inclusion hAB s) ∧ z * Subalgebra.inclusion hAB s = Subalgebra.inclusion hAB x)
    (hU : ∀ ω : Ω[(A ⧸ Ideal.span {a})⁄ℤ], ∃ g : A, Subalgebra.inclusion hAB g ∉ P' ∧
      Ideal.Quotient.mk (Ideal.span {a}) g • ω ∈ Submodule.span (A ⧸ Ideal.span {a})
        (D ℤ (A ⧸ Ideal.span {a}) '' (Ideal.Quotient.mk (Ideal.span {a}) '' monomialParameterSet A Q e y)))
    (ω : Ω[(B ⧸ Ideal.span {Subalgebra.inclusion hAB a})⁄ℤ]) :
    ∃ g : B, g ∉ P' ∧ Ideal.Quotient.mk (Ideal.span {Subalgebra.inclusion hAB a}) g • ω ∈
      Submodule.span (B ⧸ Ideal.span {Subalgebra.inclusion hAB a})
      (D ℤ (B ⧸ Ideal.span {Subalgebra.inclusion hAB a}) ''
        (Ideal.Quotient.mk (Ideal.span {Subalgebra.inclusion hAB a}) '' monomialParameterSet B Q e y)) := by
  let ι : A →+* B := (Subalgebra.inclusion hAB).toRingHom
  have hle : Ideal.span {a} ≤ (Ideal.span {ι a}).comap ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span rfl
  let φ : A ⧸ Ideal.span {a} →+* B ⧸ Ideal.span {ι a} := Ideal.quotientMap _ ι hle
  have hφmk : ∀ x : A, φ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (ι x) := fun x => rfl
  obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := exists_smul_mem_span_D_map φ (P'.primeCompl.map (Ideal.Quotient.mk (Ideal.span {ι a})))
    (fun z => by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨x, s, hs, hws⟩ := hloc w
      refine ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ s, ?_, ?_⟩
      · rw [hφmk]; exact hs.map _
      · rw [hφmk, hφmk, ← map_mul]; exact congrArg _ hws)
    (Ideal.Quotient.mk _ '' monomialParameterSet A Q e y)
    (fun ω => by
      obtain ⟨g, hg, h⟩ := hU ω
      exact ⟨_, ⟨ι g, hg, (hφmk g).symm⟩, h⟩) ω
  refine ⟨g, hg, Submodule.span_mono (Set.image_mono ?_) h⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨ι x, ?_, rfl⟩
  rcases hx with ⟨q, hq, hxq⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨q, hq, hxq⟩
  · exact Or.inr ⟨j, hj⟩

theorem exists_away_isNormalAffineChart [IsNoetherianRing Λ] [FaithfulSMul Λ K] (hBase : ChartAxioms Λ) (hNF : NormalizationFinite Λ) {A R : Subalgebra Λ K} (hA : A.FG) (hF : IsFractionField A)
    (hR : R ∈ spec A) (hn : ∀ x : K, IsIntegral R x → x ∈ R) :
    ∃ s ∈ A, IsUnitIn R s ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away A s) := by
  classical
  obtain ⟨hN, T, hT, hNormEqSpan⟩ := hNF hA hF
  obtain ⟨-, hAR, hloc⟩ := hBase.spec_iff.1 hR
  have hAN : A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := fun x hx => Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))
  have hNR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ≤ R := Algebra.adjoin_le fun x hx => hn x (by
    letI : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
    haveI : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact IsIntegral.tower_top hx)
  have hb : ∀ τ ∈ T, ∃ b ∈ A, IsUnitIn R b ∧ b * τ ∈ A := fun τ hτ => by
    obtain ⟨a, ha, b, hb, hu, h⟩ := hloc τ (hNR (by
      change τ ∈ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A : Set K); rw [hNormEqSpan]; exact Submodule.subset_span hτ))
    exact ⟨b, hb, hu, by rw [h, mul_div_cancel₀ _ hu.2.1]; exact ha⟩
  choose! b hbA hbU hbT using hb
  set s := ∏ τ ∈ hT.toFinset, b τ with hs
  have hsA : s ∈ A := A.prod_mem fun τ h => hbA τ (hT.mem_toFinset.1 h)
  have hsU : IsUnitIn R s := Finset.prod_induction _ (IsUnitIn R) (fun _ _ => isUnitIn_mul R)
    ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩ fun τ h => hbU τ (hT.mem_toFinset.1 h)
  have hNs : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ≤ away A s := fun x hx => by
    refine (hBase.mem_away hsA hsU.2.1).2 ⟨1, ?_⟩
    have hx' : x ∈ spanIn A T := hNormEqSpan ▸ hx
    rw [pow_one]
    clear hx
    induction hx' using Submodule.span_induction with
    | mem τ hτ =>
      rw [hs, ← Finset.prod_erase_mul _ _ (hT.mem_toFinset.2 hτ), mul_assoc]
      exact A.mul_mem (A.prod_mem fun σ h => hbA σ (hT.mem_toFinset.1 (Finset.mem_of_mem_erase h))) (hbT τ hτ)
    | zero => rw [mul_zero]; exact A.zero_mem
    | add x y hx0 hy0 hx hy => rw [mul_add]; exact A.add_mem hx hy
    | smul a x hx0 hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact A.mul_mem a.2 hx
  have heq : away A s = away (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) s := le_antisymm
    (Algebra.adjoin_mono (Set.union_subset_union_left _ hAN))
    (Algebra.adjoin_le (Set.union_subset hNs (Set.singleton_subset_iff.2 (Algebra.subset_adjoin (Or.inr rfl)))))
  exact ⟨s, hsA, hsU, heq ▸ (hBase.away_chart hN (hAN hsA) hsU.2.1).1⟩

theorem mem_spec_of_mem_spec_away [IsNoetherianRing Λ] [FaithfulSMul Λ K] (hBase : ChartAxioms Λ) {A R : Subalgebra Λ K} {s : K} (hs : s ∈ A) (hs0 : s ≠ 0)
    (hR : R ∈ spec (away A s)) : R ∈ spec A := by
  obtain ⟨h1, hle, h2⟩ := hBase.spec_iff.1 hR
  have hsU : IsUnitIn R s := ⟨hle (le_away A s hs), hs0, hle (Algebra.subset_adjoin (Or.inr rfl))⟩
  refine hBase.spec_iff.2 ⟨h1, (le_away A s).trans hle, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := h2 x hx
  obtain ⟨n, hn⟩ := (hBase.mem_away hs hs0).1 ha
  obtain ⟨m, hm⟩ := (hBase.mem_away hs hs0).1 hb
  refine ⟨_, A.mul_mem (A.pow_mem hs m) hn, _, A.mul_mem (A.pow_mem hs n) hm,
    isUnitIn_mul R (isUnitIn_pow R hsU n) (isUnitIn_mul R (isUnitIn_pow R hsU m) hu), ?_⟩
  have := hu.2.1
  field_simp

variable (Λ) [IsLocalRing Λ]

theorem toricChartCriterionOfFG_of_toricChartCriterion (hbb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.KrullDimAssociatedGradedEq.{u}) (hreg : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.IsDomainOfRegularLocal.{u})
    (hC : ToricChartCriterion Λ) : ToricChartCriterionOfFG Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ π A P _ Sg r c Q e α y hpu hA hF hSg hgen hQ hα hQA hyA hπR hαN hpR
    htR hΔ hU
  haveI : IsNoetherianRing Λ := hB.noeth
  have hBase := chartAxioms_of_isNoetherianRing Λ
  have hNF : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red ee m sb t ph hB)
  have hRA : localizationAt A P ∈ spec A := ⟨P, inferInstance, rfl⟩
  obtain ⟨hRl, hAR, hlocOf⟩ := hBase.spec_iff.1 hRA
  obtain ⟨P₁, hP₁, hP₁u, hRP₁, hloc₁⟩ := hBase.atPrime hAR hRA
  have hPu : ∀ g : A, g ∉ P → IsUnitIn (localizationAt A P) g := fun g hg =>
    ⟨hAR g.2, fun h => hg (by rw [show g = 0 from Subtype.ext h]; exact P.zero_mem),
      Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)⟩
  generalize hRdef : localizationAt A P = R at *
  haveI : IsLocalRing R := hBase.loc_iff.1 hRl
  haveI : IsNoetherianRing R := by
    letI : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
    haveI := hloc₁
    haveI : Algebra.FiniteType Λ A := A.fg_iff_finiteType.1 hA
    haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Λ A
    exact IsLocalization.isNoetherianRing P₁.primeCompl R inferInstance
  have hU' := fun ω => (hU ω).imp fun g hg => And.intro hg.1 (kaehlerD_union_range_eq_image_of_monomialParameterSet A Q e y hQA hyA _ ▸ hg.2)
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => hAR (hQA q hq)
  have hyR : ∀ j, y j ∈ R := fun j => hAR (hyA j)
  have hU_R := fun ω => exists_smul_mem_span_monomialParameterSet_of_le A R hAR ⟨unitMonomial e α, hQA α hα.1⟩ Q e y (maximalIdeal R)
    (fun z => by
      obtain ⟨a, ha, b, hb, hu, h⟩ := hlocOf z z.2
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, (hBase.isU_iff _).1 hu, Subtype.ext (by
        change (z : K) * b = a
        rw [h, div_mul_cancel₀ _ hu.2.1])⟩)
    (fun ω => (hU' ω).imp fun g hg => ⟨fun h => h ((hBase.isU_iff _).1 (hPu g hg.1)), hg.2⟩) ω
  have hpR' : ∃ x ∈ R, (p : K) = x * unitMonomial e α := by
    have h := hpR
    rw [hπR] at h
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨x, x.2, by rw [← hx]; rfl⟩
  obtain ⟨rb, f, pb, σ, γ, g, n, y', -, -, -, -, -, -, -, hQbT, -, hαb, hmem, hy'R, hmaxl, hdimq, hdim⟩ :=
    exists_sharp_quotient_and_krullDim_eq p hbb R Q e α y hQ hα hQR hyR hαN hpR' hΔ (fun ω => by
      obtain ⟨g, hg, h⟩ := hU_R ω
      have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {Subalgebra.inclusion hAR ⟨unitMonomial e α, hQA α hα.1⟩}) g) :=
        (notMem_maximalIdeal.1 hg).map _
      exact (Submodule.smul_mem_iff_of_isUnit _ hu).1 h)
  obtain ⟨hmono, hinj⟩ := MonomialIdealWeights.logRegularMonomialUnique_of_krullDimAssociatedGradedEq hbb hreg Λ K R (Q.map pb) (recentredUnits e σ) y' hQbT hmem hy'R hmaxl hdimq hdim
  let C : LogCoordinates R (spanIn R {unitMonomial (recentredUnits e σ) (pb α)}) :=
    { r := rb, c := n, e := recentredUnits e σ, Q := Q.map pb, y := y', fg := hQbT.1, sat := hQbT.2.1, gen := hQbT.2.2,
      mem := hmem, yR := hy'R, maxl := hmaxl, dimq := hdimq, dim := hdim,
      mono := fun mm hmm hmm0 hπm => hmono (pb α) hαb.1 hαb.2 mm hmm hmm0 (hπm (Submodule.subset_span rfl)),
      inj := hinj,
      bdry := ⟨pb α, hαb.1, hαb.2, by rw [radicalIn_spanIn]; rfl⟩ }
  have hn := LogRegularNormality.mem_of_isIntegral_of_logCoordinates hbb C fun x => by
    obtain ⟨a, ha, b, hb, h⟩ := hF x
    exact ⟨a, hAR ha, b, hAR hb, h⟩
  obtain ⟨s, hsA, hsU, hA0⟩ := exists_away_isNormalAffineChart hBase hNF hA hF hRA hn
  have hle := le_away A s
  have hR0 : R ∈ spec (away A s) := hBase.mid hRA hle
    (Algebra.adjoin_le (Set.union_subset hAR (Set.singleton_subset_iff.2 hsU.2.2)))
  obtain ⟨hA0R, P0, hP0, hRP0, -, -, hP0u, -⟩ := exists_prime_eq_localizationAt_of_mem_spec hA0 hR0
  obtain ⟨s1, hs1, hs1U, ⟨T, hT⟩, hπ1⟩ := hC p κ red ee m sb t ph hB K π (away A s) P0 Sg Q e α y hpu hA0 hSg
    ⟨fun x hx => hle (hgen.1 hx), fun R' h => hgen.2 R' (mem_spec_of_mem_spec_away hBase hsA hsU.2.1 h)⟩ hQ hα
    (fun q hq => hle (hQA q hq)) (fun j => hle (hyA j)) (hRP0 ▸ hπR) (hRP0 ▸ hαN) (hRP0 ▸ hpR) (hRP0 ▸ htR) (hRP0 ▸ hΔ)
    (fun ω => by
      rw [kaehlerD_union_range_eq_image_of_monomialParameterSet]
      exact exists_smul_mem_span_monomialParameterSet_of_le A (away A s) hle ⟨unitMonomial e α, hQA α hα.1⟩ Q e y P0 (exists_isUnit_mul_eq_inclusion_away hsA hsU.2.1)
        (fun ω => (hU' ω).imp fun g hg => ⟨fun h => (hP0u _).1 h (hPu g hg.1), hg.2⟩) ω)
  rw [← hRP0] at hs1U
  obtain ⟨m1, hm1, heq1⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_away_away_eq hsA hs1 hsU.2.1 hs1U.2.1
  exact ⟨_, A.mul_mem hsA hm1, isUnitIn_mul R hsU (isUnitIn_mul R (isUnitIn_pow R hsU m1) hs1U),
    exists_subalgebraToricChart_of_eq p heq1 T hT, heq1 ▸ hπ1⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartCriterionAway
