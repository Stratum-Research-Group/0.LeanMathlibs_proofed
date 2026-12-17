import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousUnitsAway
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart

structure OrbitChart {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {n : ℕ} (F : EquivariantBoundaryVariety Λ K n) (p : ℕ)
    (V : PointSpace Λ K) (R x y : Subalgebra Λ K) : Type u where
  A : Subalgebra Λ K
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A
  inv : F.G.IsHomogeneous A
  sub : spec A ⊆ V
  xA : x ∈ spec A
  yA : y ∈ spec A
  iso : ∀ (l : Fin n → ℤ) (a : K), a ∈ A → a ∈ F.G.pc l → (IsUnitIn y a ↔ IsUnitIn x a)
  nr : ℕ
  xp : Fin nr → K
  dx : Fin nr → Fin n → ℤ
  xpA : ∀ i, xp i ∈ A
  xpd : ∀ i, xp i ∈ F.G.pc (dx i)
  xpy : ∀ i, ¬ IsUnitIn y (xp i)
  α : Fin nr → ℕ
  hα : ∃ i, α i ≠ 0
  g1 : K
  g1A : g1 ∈ A
  hpg : (p : K) = (∏ i, xp i ^ α i) * g1
  hpi : ∀ R' ∈ spec A, pullback F.X F.π R' = spanIn R' {∏ i, xp i ^ α i}
  hmax : ∀ a ∈ y, ¬ IsUnitIn y a → a ∈ spanIn y (Set.range xp)
  hdim : ringKrullDim y = nr
  xsR : ∀ i, α i ≠ 0 → xp i ∈ nonUnitsIn R

theorem exists_isClosedBoundaryPoint_orbitChart {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SncLocusOpen Λ t) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {j : ℕ} (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) {W V : PointSpace Λ K} {R : Subalgebra Λ K}
    (hW : F.IsBlowupModel W) (hV : IsOpenSubspace V W) (hInv : F.G.IsCoveredByHomogeneousCharts V) (hR : R ∈ V) (hsnc : IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R)
    (h1 : (1 : K) ∉ pullback F.X F.π R) (T : Finset K) (hT : ∀ f ∈ T, f ∈ R) :
    ∃ (x y : Subalgebra Λ K), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.IsClosedBoundaryPoint F.toEquivariantBoundaryVariety V x ∧ x ≤ R ∧ R ∈ spec x ∧ (∀ f ∈ T, f ∈ x) ∧
      IsIntegralResidueField x ∧ (∀ c ∈ maximalIdeal Λ, algebraMap Λ K c ∈ nonUnitsIn x) ∧ y ∈ spec x ∧ IsChartPoint y ∧
      Nonempty (OrbitChart F.toEquivariantBoundaryVariety p V R x y) := by
  classical
  haveI : IsNoetherianRing Λ := FrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase hB
  have hFp : F.p = p := F.pe
  have hb : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  have hg : GradingProperties Λ := gradingProperties_of_chartAxioms (k := Λ) hb
  have hv : VarietyProperties Λ := varietyProperties_of_gradingProperties (k := Λ) hb hg
  have hid : IdealSheafProperties Λ := idealSheafProperties_of_varietyProperties (k := Λ) hb hg hv
  obtain ⟨A1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.QuotRelations, mx, hA1c, hA1i, hRA1, hA1V, hS0A1, hS0deg, hS0gen, hmx, hxR, hRx, hsncx, hTx, hIntx, hmΛx,
    h1x, hcomp⟩ := exists_chart_localization_at_isMaximal_le hb hg hid hO hB.maxl F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal hFp hW hV hInv hR hsnc h1 (T : Set K)
      T.finite_toSet (fun f hf => hT f hf)
  have hxA1 : localizationAt A1 mx ∈ spec A1 := ⟨mx, hmx.isPrime, rfl⟩
  have hZx := isClosedBoundaryPoint_of_isIntegralResidueField hb hv hid F.toEquivariantBoundaryVariety hW hV (hA1V hxA1) h1x hmΛx hIntx
  have hA1N : IsNoetherianRing A1 := (hb.chart hA1c).1
  let _ : GradedAlgebra (subalgebraPiece F.G A1) := subalgebraGradedAlgebra F.G A1 hA1i
  obtain ⟨hqsP, hRsA1, hRsR, hRRs, hiso⟩ := isPrime_largestHomogeneousSubideal_and_isUnitIn_iff hb F.G mx hmx.isPrime
  set qs := (mx.homogeneousCore (subalgebraPiece F.G A1)).toIdeal with hqsdef
  set Rs := localizationAt A1 qs with hRsdef
  have hRsU : Rs ∈ V := hA1V hRsA1
  have hRsW : Rs ∈ W := hV.1 hRsU
  have hsRs : IsStrictNormalCrossingsPrincipal (pullback F.X F.π) Rs := hsncx Rs hRsR
  have hRspt : IsChartPoint Rs := ⟨A1, hA1c, hRsA1⟩
  have hRsloc : IsLocalSubalgebra Rs := (hb.pt hRspt).1
  have : IsLocalRing Rs := hb.loc_iff.1 hRsloc
  have hπRs : pullback F.X F.π Rs = spanIn Rs _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.QuotRelations := hS0gen Rs hRsA1
  have hπR : pullback F.X F.π (localizationAt A1 mx) = spanIn (localizationAt A1 mx) _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.QuotRelations := hS0gen _ ⟨mx, hmx.isPrime, rfl⟩
  have hA1Rs : A1 ≤ Rs := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRsA1
  have h1s : (1 : K) ∉ pullback F.X F.π Rs := by
    rw [hπRs]
    refine one_not_mem_spanIn_of_isLocalSubalgebra hb hRsloc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.QuotRelations
      (fun s hs => ⟨hA1Rs (hS0A1 hs), (hiso 0 s (hS0A1 hs) (hS0deg s hs)).1⟩) ?_
    rw [← hπR]; exact h1x
  have hpRs : (p : K) ∈ pullback F.X F.π Rs := by
    have := residueChar_mem_pullback_of_isBlowupModel F.toEquivariantBoundaryVariety hW hRsW; rwa [hFp] at this
  obtain ⟨r, x, α, g1, hα, hnon, hdim, hpi, hpg⟩ := exists_monomial_generator_of_isStrictNormalCrossingsPrincipal hRspt hsRs h1s
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.pullback_apply_subset F.var F.idl Rs) p hpRs
  have hmaxR : maximalIdeal Rs = Ideal.span (Set.range x) := by
    ext a; rw [IsLocalRing.mem_maximalIdeal, ← SetLike.mem_coe (x := a) (p := Ideal.span _), hnon]
  let _ : Algebra A1 Rs := (Subalgebra.inclusion hA1Rs).toRingHom.toAlgebra
  have : IsLocalization.AtPrime Rs qs := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hqsP hA1Rs
  set S0' : Set A1 := {a | (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.QuotRelations}
  have hIh : (Ideal.span S0').IsHomogeneous (subalgebraPiece F.G A1) :=
    Ideal.homogeneous_span _ _ (fun a ha => ⟨0, hS0deg _ ha⟩)
  have hIx : (Ideal.span S0').map (algebraMap A1 Rs) = Ideal.span {∏ i, x i ^ α i} := by
    ext y
    rw [Ideal.map_span, mem_ideal_span_iff_mem_spanIn, mem_ideal_span_iff_mem_spanIn]
    have e1 : Subtype.val '' (algebraMap A1 Rs '' S0') = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.QuotRelations := by
      ext z; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha
      · intro hz; exact ⟨_, ⟨⟨z, hS0A1 hz⟩, hz, rfl⟩, rfl⟩
    rw [e1, Set.image_singleton, ← hπRs, hpi]
  obtain ⟨x', dx, u, hu, hx'd, hx'q, hx'max, hx'u⟩ := exists_homogeneous_params (A := A1) (Rl := Rs) (subalgebraPiece F.G A1) qs
    (mx.homogeneousCore (subalgebraPiece F.G A1)).isHomogeneous x α hmaxR.symm hdim (Ideal.span S0') hIh hIx
  obtain ⟨uu, rfl⟩ := hu
  set g1' : Rs := ↑uu⁻¹ * g1 with hg1'def
  have hpg' : (p : Rs) = algebraMap A1 Rs (∏ i, x' i ^ α i) * g1' := by
    rw [hx'u, hpg, hg1'def, mul_mul_mul_comm, Units.mul_inv, one_mul]
  have hpK : (p : K) = ((∏ i, x' i ^ α i : A1) : K) * (g1' : K) := by
    have := congrArg (fun z : Rs => (z : K)) hpg'
    exact this
  have hp0 : (p : K) ≠ 0 := fun h =>
    hB.p_ne_zero (FaithfulSMul.algebraMap_injective Λ K (by rw [map_natCast, map_zero]; exact h))
  set m0K : K := ((∏ i, x' i ^ α i : A1) : K) with hm0K
  have hm0pc : m0K ∈ F.G.pc (∑ i, α i • dx i) := by
    rw [hm0K]; push_cast
    exact prod_mem_piece F.G _ _ _ (fun i _ => pow_mem_piece F.G (hx'd i) (α i))
  have hm0ne : m0K ≠ 0 := fun h0 => hp0 (by rw [hpK, h0, zero_mul])
  have hg1pc : (g1' : K) ∈ F.G.pc (-∑ i, α i • dx i) := by
    have e : (g1' : K) = (p : K) * m0K⁻¹ := by
      rw [hpK, mul_comm m0K, mul_assoc, mul_inv_cancel₀ hm0ne, mul_one]
    rw [e]
    have := F.G.mul _ _ _ _ (natCast_mem_piece_zero F.G p) (F.G.inv _ _ hm0pc)
    rwa [zero_add] at this
  obtain ⟨hgA, hgA1, hgh, hgU, hgm⟩ := exists_homogeneous_denominator hg hA1i hRsA1 g1'.2 ⟨_, hg1pc⟩
  have huK : IsUnitIn Rs (uu : K) := (hb.isU_iff (uu : Rs)).2 uu.isUnit
  have hm0eq : m0K = (uu : K) * ((∏ i, x i ^ α i : Rs) : K) := by
    have := congrArg (fun z : Rs => (z : K)) hx'u; exact this
  have hm : spanIn Rs _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.QuotRelations = spanIn Rs {m0K} := by
    rw [← hπRs, hpi, hm0eq, spanIn_singleton_mul_of_isUnitIn huK]
  obtain ⟨Hπ, HπA1, Hπh, HπU, HπR⟩ := exists_isHomogeneous_isUnitIn_spanIn_eq_singleton hb hg hA1c hA1i hRsA1 _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.QuotRelations hS0A1
    (fun s hs => ⟨0, hS0deg s hs⟩) ⟨_, hm0pc⟩ hm
  set H : K := Hπ * hgA with hHdef
  have hHA1 : H ∈ A1 := A1.mul_mem HπA1 hgA1
  have hHU : IsUnitIn Rs H := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul HπU hgU
  have hH0 : H ≠ 0 := hHU.2.1
  obtain ⟨dH, hdH⟩ := isHomogeneous_mul Hπh hgh
  have hHUR : IsUnitIn (localizationAt A1 mx) H := (hiso dH H hHA1 hdH).1 hHU
  set A := away A1 H with hAdef
  have hle : A1 ≤ A := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A1 H
  obtain ⟨hAc, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA1c hHA1 hH0
  have hAi : F.G.IsHomogeneous A := by
    have hHi : IsHomogeneous F.G H⁻¹ := ⟨-dH, F.G.inv _ _ hdH⟩
    have := hg.adjoin (G := F.G) (S := {H⁻¹}) hA1i
      (by intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact hHi)
    have h' : F.G.IsHomogeneous (away A1 H) := by simpa [away] using this
    exact h'
  have hAU : spec A ⊆ V := fun R' hR' => hA1V (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hHA1 hH0 hR').1
  have hRsA : Rs ∈ spec A := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hHA1 hH0 hRsA1 hHU
  have hxA : localizationAt A1 mx ∈ spec A := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hHA1 hH0 ⟨mx, hmx.isPrime, rfl⟩ hHUR
  have hg1A : (g1' : K) ∈ A := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hHA1 hH0]
    refine ⟨1, ?_⟩
    rw [pow_one, hHdef, mul_assoc]
    exact A1.mul_mem HπA1 hgm
  haveI : IsNoetherianRing Rs := (hb.pt hRspt).2.2.2.1
  have hI0 : (Ideal.span S0').map (algebraMap A1 Rs) = Ideal.span {algebraMap A1 Rs (∏ i, x' i ^ α i)} := by
    rw [hIx, hx'u, Ideal.span_singleton_mul_left_unit uu.isUnit]
  have hxsR : ∀ i, α i ≠ 0 → ((x' i : A1) : K) ∈ nonUnitsIn R := by
    intro i hi
    obtain ⟨P, hP, hPq, hxP⟩ := exists_mem_minimalPrimes_of_map_eq_monomial qs (fun i => x' i) α hx'max hdim (Ideal.span S0') hI0 i hi
    exact hcomp P hP (hPq.trans (Ideal.homogeneousCore'_le _ mx)) _ hxP
  have hxAx : A ≤ localizationAt A1 mx := (hb.spec_iff.1 hxA).2.1
  have hARs : A ≤ Rs := (hb.spec_iff.1 hRsA).2.1
  have hisoA := isUnitIn_iff_of_away hiso hHA1 ⟨dH, hdH⟩ hHUR hHU hxAx hARs
  refine ⟨localizationAt A1 mx, Rs, hZx, hxR, hRx, hTx, hIntx, hmΛx, hRsR, hRspt, ⟨{
    A := A
    chart := hAc
    inv := hAi
    sub := hAU
    xA := hxA
    yA := hRsA
    iso := hisoA
    nr := r
    xp := fun i => ((x' i : A1) : K)
    dx := dx
    xpA := fun i => hle (x' i).2
    xpd := fun i => mem_subalgebraPiece_iff.1 (hx'd i)
    xpy := fun i hu => (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hqsP (x' i)).1 hu (hx'q i)
    α := α
    hα := hα
    g1 := (g1' : K)
    g1A := hg1A
    hpg := by rw [hpK, hm0K]; push_cast; try rfl
    hpi := ?_
    hmax := ?_
    hdim := hdim
    xsR := hxsR }⟩⟩
  · intro R' hR'
    obtain ⟨hR'1, hHR'⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hHA1 hH0 hR'
    have hA1R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR'1
    have hπU : IsUnitIn R' Hπ := isUnitIn_left_of_mul hHR' (hA1R' HπA1) (hA1R' hgA1)
    rw [hS0gen R' hR'1, HπR R' hR'1 hπU, hm0K]
    push_cast; rfl
  · intro a ha hna
    have hmem : (⟨a, ha⟩ : Rs) ∈ Ideal.span (Set.range fun i => algebraMap A1 Rs (x' i)) := by
      rw [hx'max, IsLocalRing.mem_maximalIdeal]
      exact fun hu => hna ((hb.isU_iff (⟨a, ha⟩ : Rs)).2 hu)
    rw [mem_ideal_span_iff_mem_spanIn] at hmem
    have e : Subtype.val '' (Set.range fun i => algebraMap A1 Rs (x' i)) = Set.range fun i => ((x' i : A1) : K) := by
      rw [← Set.range_comp]; rfl
    rw [e] at hmem
    exact hmem

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
