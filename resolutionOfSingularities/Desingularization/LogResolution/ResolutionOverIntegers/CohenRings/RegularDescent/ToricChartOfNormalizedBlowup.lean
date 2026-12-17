import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LaurentMonomialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ZariskiChartAwayExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StructureOfStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictChartFromLocalTilt
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem polynomialChart_away (A : Subalgebra k K) (f : K) {l : ℕ} (v : Fin l → K') :
    polynomialChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A f) v = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (polynomialChart A v) (algebraMap K K' f) := by
  have hup : (mapToExtensionField (K' := K') (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A f) : Set K') ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (polynomialChart A v) (algebraMap K K' f) := by
    rintro _ ⟨x, hx, rfl⟩
    show algebraMap K K' x ∈ _
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact Algebra.subset_adjoin (Or.inl (algebraMap_mem_polynomialChart A v ⟨x, hx⟩))
      · rw [Set.mem_singleton_iff] at hx; subst hx
        rw [map_inv₀]; exact Algebra.subset_adjoin (Or.inr rfl)
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply]; exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨i, rfl⟩)
    · exact hup hx
    · exact Algebra.subset_adjoin (Or.inl (var_mem_polynomialChart A v i))
  · apply Algebra.adjoin_le
    rintro x (hx | hx)
    · revert x
      show polynomialChart A v ≤ polynomialChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A f) v
      apply Algebra.adjoin_le
      rintro x (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨a, Algebra.subset_adjoin (Or.inl ha), rfl⟩)
      · exact var_mem_polynomialChart _ v i
    · rw [Set.mem_singleton_iff] at hx; subst hx
      rw [← map_inv₀]
      exact Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inr rfl), rfl⟩)

theorem isLaurentMonomial_of_coordinate_eq {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (e : Fin c.n ≃ Fin c'.n)
    (hx : ∀ i, ((c'.xA (e i) : c'.A) : K) = ((c.xA i : c.A) : K)) (hxs : ∀ i, e i ∈ c'.C.xs ↔ i ∈ c.C.xs)
    {l : ℕ} (v : Fin l → K') {χ : K'} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c v χ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c' v χ := by
  obtain ⟨a, b, ha, rfl⟩ := h
  refine ⟨fun i' => a (e.symm i'), b, fun i' hi' => ha _ (fun h' => hi' (by
    have := (hxs (e.symm i')).2 h'; rwa [Equiv.apply_symm_apply] at this)), ?_⟩
  congr 1
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  show _ = _ ^ a (e.symm (e i))
  rw [Equiv.symm_apply_apply, hx i]

theorem natCast_ne_zero_of_frobeniusLiftBase {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] [IsLocalRing k] {red : k →+* κ}
    {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ) : (p : K) ≠ 0 := by
  intro h
  apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.p_ne_zero hW
  apply FaithfulSMul.algebraMap_injective k K
  rw [map_natCast, map_zero]; exact h

theorem exists_zariskiChart_mem_spec [IsLocalRing k] (hV : VarietyProperties k) (hM : ModelProperties k) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension k) {p : ℕ} [Fact p.Prime]
    {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}
    (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t)
    (hsnc : ∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ F₀.X) (h1 : (1 : K) ∉ F₀.π R₀) :
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X, R₀ ∈ spec c.A := by
  have hpull := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.pullback_space_eq F₀.toEquivariantBoundaryVariety F₀.idl hR₀
  obtain ⟨c₀, hc₀, -⟩ := hZ p κ red e m s t φ hW K 0 F₀ F₀.X F₀.X R₀ (hM.self F₀.toEquivariantBoundaryVariety).1
    ⟨subset_rfl, fun _ hR => hV.pt F₀.var hR⟩ hR₀ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.isStrictNormalCrossingsPrincipal_congr hpull.symm (hsnc R₀ hR₀))
    (by rw [hpull]; exact h1)
  have hpi : ∀ R ∈ spec c₀.A, F₀.π R = spanIn R {(((∏ i, c₀.xA i ^ c₀.C.α i : c₀.A)) : K)} := fun R hR => by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.pullback_space_eq F₀.toEquivariantBoundaryVariety F₀.idl (c₀.sub hR)]; exact c₀.pi R hR
  let c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X := { c₀ with pi := hpi }
  exact ⟨c, hc₀⟩

end

theorem existsToricChartOfNormalizedBlowup_of_modelProperties (k : Type u) [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k)
    (hN : NormalizedBlowupProperties k) (hM : ModelProperties k) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension k) (hS : ExistsZariskiChartAway k)
    (hP1 : ∀ [IsNoetherianRing k], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.LaurentMonomialUnits.DivisorOfMonomialEqUnitMulMonomial k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k := by
  classical
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red e₁ m₁ s₁ t₁ φ hW F₀ l v G I hsnc hind hgen hK hv hI hIinv hmono
  have := hW.noeth
  have hWv : IsNormalVariety (prodAffineSpace F₀.X v) := isNormalVariety_prodAffineSpace hB hV F₀.var hind hgen
  have hYv : IsNormalVariety (normalizedBlowup (prodAffineSpace F₀.X v) I) := (hN.var hWv hI).1
  refine ⟨hYv, ?_⟩
  intro R' hR'Y h1
  have hR'Y' := hR'Y
  obtain ⟨R₁, hR₁, j, -, -, N₁, -, hR'N₁, hdom₁⟩ := hR'Y'
  obtain ⟨A₁, -, hA₁X, hR₁B⟩ := hR₁
  have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR'N₁).1
  have hR₁R' : R₁ ≤ R' := hdom₁.1
  have hA₁R' : A₁ ≤ comapBase (K := K) R' := fun a ha =>
    hR₁R' (le_of_mem_spec hB hR₁B (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hvR' : ∀ j, v j ∈ R' := fun j =>
    hR₁R' (le_of_mem_spec hB hR₁B (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)))
  obtain ⟨R₀, ⟨hR₀A₁, hdom₀⟩, -⟩ := hB.centre (isLocalSubalgebra_comapBase hR'loc) hA₁R'
  have hR₀X : R₀ ∈ F₀.X := hA₁X hR₀A₁
  have hpullπ : ∀ x ∈ F₀.π R₀, algebraMap K K' x ∈ pullToExtension F₀.X F₀.π R' := fun x hx =>
    subset_spanIn ⟨x, ⟨R₀, hR₀X, hdom₀, hx⟩, rfl⟩
  have h1R₀ : (1 : K) ∉ F₀.π R₀ := fun h => h1 (by rw [← map_one (algebraMap K K')]; exact hpullπ 1 h)
  obtain ⟨c, hc⟩ := exists_zariskiChart_mem_spec hV hM hZ hW F₀ hsnc hR₀X h1R₀
  have hcR₀ : c.A ≤ R₀ := le_of_mem_spec hB hc
  obtain ⟨p₀, hp₀, hp₀U, -, -⟩ := hB.atPrime hcR₀ hc
  set xa : c.A := ∏ i, c.xA i ^ c.C.α i with hxa
  have hπR₀ : F₀.π R₀ = spanIn R₀ {(xa : K)} := c.pi R₀ hc
  have hxp : xa ∈ p₀ := (hp₀U xa).2 (fun hu => h1R₀ (by rw [hπR₀]; exact one_mem_spanIn_of_isUnitIn hu))
  have hxa0 : (xa : K) ≠ 0 := by
    intro h0
    have hpπ := F₀.pπ R₀ hR₀X
    rw [hπR₀, h0] at hpπ
    have : (F₀.p : K) = 0 := by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hpπ
      rw [← hr, smul_zero]
    rw [F₀.pe] at this
    exact natCast_ne_zero_of_frobeniusLiftBase hW this
  have hx0 : algebraMap K K' (xa : K) ≠ 0 := (map_ne_zero _).2 hxa0
  have hBc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (polynomialChart c.A v) := isNormalAffineChart_polynomialChart c.chart hind hgen
  obtain ⟨Γ, f, hfp, hΓ, hIΓ⟩ := exists_laurentMonomials_span_eq_on_away hB hG hP1 F₀.toEquivariantBoundaryVariety c hind hBc G hK hv I hIinv hmono p₀ hx0 hxp
  have hf0 : (f : K) ≠ 0 := fun h => hfp (by rw [show f = 0 from Subtype.ext h]; exact zero_mem _)
  have hfU : IsUnitIn R₀ (f : K) := by
    by_contra h; exact hfp ((hp₀U f).2 h)
  obtain ⟨c', eqv, hc'A, hc'x, hc'xs, -⟩ := hS hB K p F₀.π F₀.X c f hf0
  have hB'eq : polynomialChart c'.A v = away (polynomialChart c.A v) (algebraMap K K' (f : K)) := by
    rw [hc'A]; exact polynomialChart_away c.A (f : K) v
  have hfB : algebraMap K K' (f : K) ∈ polynomialChart c.A v := algebraMap_mem_polynomialChart c.A v f
  have hf0' : algebraMap K K' (f : K) ≠ 0 := (map_ne_zero _).2 hf0
  obtain ⟨hB'c, hB'spec⟩ := hB.away_chart hBc hfB hf0'
  rw [← hB'eq] at hB'c hB'spec
  have hB'W : spec (polynomialChart c'.A v) ⊆ prodAffineSpace F₀.X v := fun R hR => ⟨c'.A, c'.chart, c'.sub, hR⟩
  have hΓB : (Γ : Set K') ⊆ polynomialChart c'.A v := fun γ hγ => by
    rw [hB'eq]; exact Algebra.subset_adjoin (Or.inl (hΓ γ hγ).2.1)
  have hGen : IsGeneratedOn (polynomialChart c'.A v) I (Γ : Set K') := ⟨hΓB, fun R hR => by
    rw [hB'spec] at hR; exact hIΓ R hR.1 hR.2⟩
  have hc'R' : c'.A ≤ comapBase (K := K) R' := by
    rw [hc'A]
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact hdom₀.1 (hcR₀ hx)
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hdom₀.1 hfU.2.2
  have hB'R' : polynomialChart c'.A v ≤ R' := by
    apply Algebra.adjoin_le
    rintro x (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · exact hc'R' ha
    · exact hvR' j
  obtain ⟨s, hs, hs0, hR'C⟩ := (hN.charts hWv hB'W hGen).1 ⟨hR'Y, hB'R'⟩
  rw [normalizedBlowupChart_polynomialChart_eq_toricChart] at hR'C
  set E₀ := blowupChartMonomials v Γ s with hE₀def
  have hΓ' : ∀ γ ∈ Γ, γ ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c' v γ := fun γ hγ => by
    obtain ⟨h0, -, z, hz, hze⟩ := hΓ γ hγ
    exact ⟨h0, isLaurentMonomial_of_coordinate_eq c c' eqv hc'x hc'xs v ((isLaurentMonomial_iff c v _).2 ⟨z, hz, hze⟩)⟩
  have hE₀ : ∀ χ ∈ E₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsLaurentMonomial c' v χ := isLaurentMonomial_of_mem_blowupChartMonomials c' v Γ hΓ' hs
  have hCb := hN.blc_chart (S := (Γ : Set K')) (s := s) hB'c Γ.finite_toSet
  rw [normalizedBlowupChart_polynomialChart_eq_toricChart] at hCb
  obtain ⟨hCc, hCinv⟩ := hCb
  have hCG : G.IsHomogeneous (toricChart c'.A (E₀ : Set K')) := hCinv G (polynomialChart_isHomogeneous hG c'.A v G hK hv)
    (fun γ hγ => isHomogeneous_of_isLaurentMonomial c' v G hK hv (hΓ' γ hγ).2) (isHomogeneous_of_isLaurentMonomial c' v G hK hv (hΓ' s hs).2)
  have hTR : ∀ R'' ∈ spec (toricChart c'.A (E₀ : Set K')), toricChart c'.A (E₀ : Set K') ≤ R'' :=
    fun R'' h => le_of_mem_spec hB h
  have hsubY : spec (toricChart c'.A (E₀ : Set K')) ⊆ normalizedBlowup (prodAffineSpace F₀.X v) I := by
    intro R hRC
    rw [← normalizedBlowupChart_polynomialChart_eq_toricChart] at hRC
    exact ((hN.charts hWv hB'W hGen).2 ⟨s, hs, hs0, hRC⟩).1
  refine ⟨c', E₀, hE₀, hCc, hCG, hR'C, hsubY, ?_, trivial⟩
  intro R'' hR''
  constructor
  · intro h
    have hle := hTR R'' h
    exact ⟨fun x hx => hle (le_normalization hB _ (Algebra.subset_adjoin (Or.inl hx))),
      fun χ hχ => hle (le_normalization hB _ (Algebra.subset_adjoin (Or.inr hχ)))⟩
  · rintro ⟨hup, hE⟩
    have hPt : IsChartPoint R'' := by obtain ⟨A, hA, hRA, -⟩ := hV.pt hYv hR''; exact ⟨A, hA, hRA⟩
    have hnorm : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormal R'' := (hB.pt hPt).2.1
    have hle : toricChart c'.A (E₀ : Set K') ≤ R'' := by
      apply normalization_le_of_isNormal hB _ hnorm
      apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact hup hx
      · exact hE x hx
    exact hV.chart_mem hYv hsubY hR'' hle

theorem existsToricChartOfNormalizedBlowup_of_finiteNormalization (k : Type u) [CommRing k] [IsLocalRing k] (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension k) (hS : ExistsZariskiChartAway k)
    (hP1 : ∀ [IsNoetherianRing k], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.LaurentMonomialUnits.DivisorOfMonomialEqUnitMulMonomial k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red e m s t φ hW
  exact existsToricChartOfNormalizedBlowup_of_modelProperties k (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hW) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.gradingProperties k hW)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hW hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hW hFN) hZ hS hP1 K K' p κ red e m s t φ hW

theorem existsToricChartOfNormalizedBlowup_of_localTilt_of_zariskiChartAway (k : Type u) [CommRing k] [IsLocalRing k] (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatPAdicLiftExists.{u} p) (hLocalTilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.LocalTiltExists k)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisOfRegularLocalRing.{u} p) (hPBasisOfNormalizedRegular : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisSpreadsOut.{u} p)
    (hReg : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) (hS : ExistsZariskiChartAway k)
    (hP1 : ∀ [IsNoetherianRing k], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.LaurentMonomialUnits.DivisorOfMonomialEqUnitMulMonomial k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k :=
  existsToricChartOfNormalizedBlowup_of_finiteNormalization k hFN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.existsStrictChartWithDimension_of_localTiltExists hFL hLocalTilt hK2 hPBasisOfNormalizedRegular hReg) hS hP1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
