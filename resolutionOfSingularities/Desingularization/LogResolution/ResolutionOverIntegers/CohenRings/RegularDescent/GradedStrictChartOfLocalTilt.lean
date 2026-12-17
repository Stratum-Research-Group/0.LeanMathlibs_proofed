import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousLogChartOfLocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GradedStrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisOfRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousChartData

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousChartData.HomogeneousPBasis

theorem existsHomogeneousChartData_of_homogeneousLogChartExistsAtPrime {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hO : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
      (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SncLocusOpen Λ t)
    (hRing : HomogeneousLogChartExistsAtPrime Λ) : ExistsHomogeneousChartData Λ := by
  intro p _ κ _ _ red e m s t φ hB K _ _ _ j F W U R hW hU hInv hRU hs h1
  classical
  haveI : IsNoetherianRing Λ := FrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase hB
  have hFp : F.p = p := F.pe
  have hb : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  have hg : GradingProperties Λ := gradingProperties_of_chartAxioms (k := Λ) hb
  have hv : VarietyProperties Λ := varietyProperties_of_gradingProperties (k := Λ) hb hg
  have hid : IdealSheafProperties Λ := idealSheafProperties_of_varietyProperties (k := Λ) hb hg hv
  obtain ⟨A1, hA1c, hA1i, hRA1, hA1U, S0, hS0A1, hS0deg, hS0gen⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame.exists_chart_pullback_eq_spanIn_piece_zero F.toEquivariantBoundaryVariety hb hg hid (liesOver_space_of_isBlowupModel F.toEquivariantBoundaryVariety hW) hU.1 hInv hRU
  obtain ⟨hA1N, -, -, hA1ft⟩ := hb.chart hA1c
  let _ : GradedAlgebra (subalgebraPiece F.G A1) := subalgebraGradedAlgebra F.G A1 hA1i
  obtain ⟨q, hq, rfl⟩ := hRA1
  obtain ⟨hqsP, hRsA1, hRsR, hRRs, hiso⟩ := isPrime_largestHomogeneousSubideal_and_isUnitIn_iff hb F.G q hq
  set qs := (q.homogeneousCore (subalgebraPiece F.G A1)).toIdeal with hqsdef
  set Rs := localizationAt A1 qs with hRsdef
  have hRsU : Rs ∈ U := hA1U hRsA1
  have hRsW : Rs ∈ W := hU.1 hRsU
  have hsRs : IsStrictNormalCrossingsPrincipal (pullback F.X F.π) Rs := by
    obtain ⟨A', -, hRA', hA'sub⟩ := (hO p κ red e m s t φ hB K j F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal W hW).2.2 (localizationAt A1 q) ⟨hU.1 hRU, hs⟩
    exact (hA'sub (hb.trans hRA' hRsR)).2
  have hRspt : IsChartPoint Rs := ⟨A1, hA1c, hRsA1⟩
  have hRsloc : IsLocalSubalgebra Rs := (hb.pt hRspt).1
  have : IsLocalRing Rs := hb.loc_iff.1 hRsloc
  have hπRs : pullback F.X F.π Rs = spanIn Rs S0 := hS0gen Rs hRsA1
  have hπR : pullback F.X F.π (localizationAt A1 q) = spanIn (localizationAt A1 q) S0 := hS0gen _ ⟨q, hq, rfl⟩
  have hA1Rs : A1 ≤ Rs := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRsA1
  have h1s : (1 : K) ∉ pullback F.X F.π Rs := by
    rw [hπRs]
    refine one_not_mem_spanIn_of_isLocalSubalgebra hb hRsloc S0
      (fun s hs => ⟨hA1Rs (hS0A1 hs), (hiso 0 s (hS0A1 hs) (hS0deg s hs)).1⟩) ?_
    rw [← hπR]; exact h1
  have hpRs : (p : K) ∈ pullback F.X F.π Rs := by
    have := residueChar_mem_pullback_of_isBlowupModel F.toEquivariantBoundaryVariety hW hRsW; rwa [hFp] at this
  obtain ⟨r, x, α, g1, hα, hnon, hdim, hpi, hpg⟩ := exists_monomial_generator_of_isStrictNormalCrossingsPrincipal hRspt hsRs h1s
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.pullback_apply_subset F.var F.idl Rs) p hpRs
  have hmaxR : maximalIdeal Rs = Ideal.span (Set.range x) := by
    ext a; rw [IsLocalRing.mem_maximalIdeal, ← SetLike.mem_coe (x := a) (p := Ideal.span _), hnon]
  let _ : Algebra A1 Rs := (Subalgebra.inclusion hA1Rs).toRingHom.toAlgebra
  have : IsLocalization.AtPrime Rs qs := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hqsP hA1Rs
  set S0' : Set A1 := {a | (a : K) ∈ S0}
  have hIh : (Ideal.span S0').IsHomogeneous (subalgebraPiece F.G A1) :=
    Ideal.homogeneous_span _ _ (fun a ha => ⟨0, hS0deg _ ha⟩)
  have hIx : (Ideal.span S0').map (algebraMap A1 Rs) = Ideal.span {∏ i, x i ^ α i} := by
    ext y
    rw [Ideal.map_span, mem_ideal_span_iff_mem_spanIn, mem_ideal_span_iff_mem_spanIn]
    have e1 : Subtype.val '' (algebraMap A1 Rs '' S0') = S0 := by
      ext z; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha
      · intro hz; exact ⟨_, ⟨⟨z, hS0A1 hz⟩, hz, rfl⟩, rfl⟩
    rw [e1, Set.image_singleton, ← hπRs, hpi]
  obtain ⟨x', dx, u, hu, hx'd, hx'q, hx'max, hx'u⟩ := exists_homogeneous_params (A := A1) (Rl := Rs) (subalgebraPiece F.G A1) qs
    (q.homogeneousCore (subalgebraPiece F.G A1)).isHomogeneous x α hmaxR.symm hdim (Ideal.span S0') hIh hIx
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
  have hm : spanIn Rs S0 = spanIn Rs {m0K} := by
    rw [← hπRs, hpi, hm0eq, spanIn_singleton_mul_of_isUnitIn huK]
  obtain ⟨Hπ, HπA1, Hπh, HπU, HπR⟩ := exists_isHomogeneous_isUnitIn_spanIn_eq_singleton hb hg hA1c hA1i hRsA1 S0 hS0A1
    (fun s hs => ⟨0, hS0deg s hs⟩) ⟨_, hm0pc⟩ hm
  set H : K := Hπ * hgA with hHdef
  have hHA1 : H ∈ A1 := A1.mul_mem HπA1 hgA1
  have hHU : IsUnitIn Rs H := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul HπU hgU
  have hH0 : H ≠ 0 := hHU.2.1
  obtain ⟨dH, hdH⟩ := isHomogeneous_mul Hπh hgh
  have hHUR : IsUnitIn (localizationAt A1 q) H := (hiso dH H hHA1 hdH).1 hHU
  set A := away A1 H with hAdef
  have hle : A1 ≤ A := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A1 H
  obtain ⟨hAc, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA1c hHA1 hH0
  have hAi : F.G.IsHomogeneous A := by
    have hHi : IsHomogeneous F.G H⁻¹ := ⟨-dH, F.G.inv _ _ hdH⟩
    have := hg.adjoin (G := F.G) (S := {H⁻¹}) hA1i
      (by intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact hHi)
    have h' : F.G.IsHomogeneous (away A1 H) := by simpa [away] using this
    exact h'
  have hAU : spec A ⊆ U := fun R' hR' => hA1U (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hHA1 hH0 hR').1
  have hRsA : Rs ∈ spec A := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hHA1 hH0 hRsA1 hHU
  have hRA : localizationAt A1 q ∈ spec A := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hHA1 hH0 ⟨q, hq, rfl⟩ hHUR
  have hg1A : (g1' : K) ∈ A := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hHA1 hH0]
    refine ⟨1, ?_⟩
    rw [pow_one, hHdef, mul_assoc]
    exact A1.mul_mem HπA1 hgm
  let xA : Fin r → A := fun i => ⟨x' i, hle (x' i).2⟩
  let g1A : A := ⟨g1', hg1A⟩
  have : Algebra.FiniteType Λ A := (hb.chart hAc).2.2.2
  let _ : GradedAlgebra (subalgebraPiece F.G A) := subalgebraGradedAlgebra F.G A hAi
  have hARs : A ≤ Rs := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRsA
  obtain ⟨qA, hqA, hqAU, -, hqAloc⟩ := hb.atPrime hARs hRsA
  let _ : Algebra A Rs := (Subalgebra.inclusion hARs).toRingHom.toAlgebra
  have : IsLocalization.AtPrime Rs qA := hqAloc
  have hpA : (p : A) = (∏ i, xA i ^ α i) * g1A := by
    apply Subtype.ext
    have e := hpK
    rw [hm0K] at e
    push_cast at e ⊢
    exact e
  have hxqA : ∀ i, xA i ∈ qA := fun i =>
    (hqAU _).2 (fun hu => (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hqsP (x' i)).1 hu (hx'q i))
  have hmaxA : qA.map (algebraMap A Rs) = Ideal.span (Set.range fun i => algebraMap A Rs (xA i)) := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal, ← hx'max]; rfl
  have hpiA : ∀ R' ∈ spec A, pullback F.X F.π R' = spanIn R' {((∏ i, xA i ^ α i : A) : K)} := by
    intro R' hR'
    obtain ⟨hR'1, hHR'⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hHA1 hH0 hR'
    have hA1R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR'1
    have hπU : IsUnitIn R' Hπ := isUnitIn_left_of_mul hHR' (hA1R' HπA1) (hA1R' hgA1)
    rw [hS0gen R' hR'1, HπR R' hR'1 hπU, hm0K]
    push_cast; rfl
  haveI := hqA
  have hxAd : ∀ i, xA i ∈ subalgebraPiece F.G A (dx i) := fun i => mem_subalgebraPiece_iff.2 (mem_subalgebraPiece_iff.1 (hx'd i))
  have hqAh : qA.IsHomogeneous (subalgebraPiece F.G A) := isHomogeneous_of_map_eq_span_homogeneous (subalgebraPiece F.G A) qA xA dx hxAd hxqA hmaxA
  have hpA' : (p : A) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xA α * g1A := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial; exact hpA
  have hxK : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xA α : A) : K) = m0K := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial; rw [hm0K]; push_cast; rfl
  obtain ⟨R0, hR0, hdom⟩ : ∃ R0 ∈ F.X, Dominates Rs R0 := by
    obtain ⟨J, -, hWe⟩ := hW
    have h' := hRsW
    rw [hWe] at h'
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h'
    exact ⟨R0, hR0, hdom⟩
  have htq : ∀ i, algebraMap A Rs (algebraMap Λ A (t i)) ∈ Ideal.span {algebraMap A Rs (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xA α)} := by
    intro i
    have h2 : algebraMap Λ K (t i) ∈ pullback F.X F.π Rs := Submodule.subset_span ⟨R0, hR0, hdom, F.algebraMap_mem_boundaryIdeal R0 hR0 i⟩
    rw [hπRs, hm] at h2
    obtain ⟨c, hc', hce⟩ := mem_spanIn_singleton.1 h2
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨c, hc'⟩, Subtype.ext ?_⟩
    show c * ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xA α : A) : K) = algebraMap Λ K (t i)
    rw [hxK]; exact hce.symm
  have hnonA : (Ideal.span (Set.range fun i => algebraMap A Rs (xA i)) : Set Rs) = nonunits Rs := by
    have e : Ideal.span (Set.range fun i => algebraMap A Rs (xA i)) = maximalIdeal Rs := by
      rw [← hx'max]; rfl
    rw [e]; ext z; exact IsLocalRing.mem_maximalIdeal z
  obtain ⟨h, dh, hh𝒜, hhq, n, α', tA, wt, htwt, hxm, hBall⟩ :=
    hRing p κ red e m s t φ hB A j (subalgebraPiece F.G A) qA hqAh Rs r xA α g1A dx hxAd hα hpA' htq hnonA hdim
  have hhd : (h : K) ∈ F.G.pc dh := mem_subalgebraPiece_iff.1 hh𝒜
  have hhRs : IsUnitIn Rs (h : K) := by
    by_contra hn; exact hhq ((hqAU h).2 hn)
  have hhR : IsUnitIn (localizationAt A1 q) (h : K) := by
    obtain ⟨k0, hn⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hHA1 hH0).1 h.2
    have hapc : H ^ k0 * (h : K) ∈ F.G.pc (k0 • dH + dh) := F.G.mul _ _ _ _ (pow_mem_piece F.G hdH k0) hhd
    have haRs : IsUnitIn Rs (H ^ k0 * (h : K)) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_pow hHU k0) hhRs
    have haR := (hiso _ _ hn hapc).1 haRs
    have hHnR : IsUnitIn (localizationAt A1 q) (H ^ k0) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_pow hHUR k0
    have e : (h : K) = (H ^ k0)⁻¹ * (H ^ k0 * (h : K)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hHnR.2.1, one_mul]
    rw [e]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul (isUnitIn_inv hHnR) haR
  have h0 : (h : K) ≠ 0 := hhRs.2.1
  have hleA : A ≤ away A (h : K) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A (h : K)
  obtain ⟨hA'c, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hAc h.2 h0
  have hA'i : F.G.IsHomogeneous (away A (h : K)) := by
    have hhi : IsHomogeneous F.G (h : K)⁻¹ := ⟨-dh, F.G.inv _ _ hhd⟩
    have := hg.adjoin (G := F.G) (S := {(h : K)⁻¹}) hAi
      (by intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact hhi)
    have h' : F.G.IsHomogeneous (away A (h : K)) := by simpa [away] using this
    exact h'
  have hspA' : ∀ R' ∈ spec (away A (h : K)), R' ∈ spec A := fun R' hR' => (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away h.2 h0 hR').1
  have hA'U : spec (away A (h : K)) ⊆ U := fun R' hR' => hAU (hspA' R' hR')
  have hRA' : localizationAt A1 q ∈ spec (away A (h : K)) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn h.2 h0 hRA hhR
  letI : Algebra A (away A (h : K)) := (Subalgebra.inclusion hleA).toRingHom.toAlgebra
  haveI : IsLocalization.Away h (away A (h : K)) := isLocalization_away h.2 h0
  obtain ⟨Rb, i1, i2, i3, tb, eb, hreg, htb, heb, hδ⟩ := hBall (away A (h : K))
  have e1 : ∀ a : A, ((algebraMap A (away A (h : K)) a : away A (h : K)) : K) = (a : K) := fun a =>
    coe_algebraMap_inclusion hleA a
  let tA' : Fin n → away A (h : K) := fun i => algebraMap A _ (tA i)
  have hxm' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' = algebraMap A (away A (h : K)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial xA α) := by
    rw [← hxm, map_monomial]
  have hcoe : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away A (h : K)) : K) = m0K := by rw [hxm', e1, hxK]
  have hpi' : ∀ R' ∈ spec (away A (h : K)),
      pullback F.X F.π R' = spanIn R' {((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away A (h : K)) : K)} := by
    intro R' hR'
    rw [hcoe, hpiA R' (hspA' R' hR'), show ((∏ i, xA i ^ α i : A) : K) = m0K from hxK]
  have hne : (Finset.univ.filter (fun i => α' i ≠ 0)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have h1' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' = 1 := by
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial]
      exact Finset.prod_eq_one fun i _ => by rw [not_not.1 (hne (Finset.mem_univ i)), pow_zero]
    apply h1
    rw [hpi' _ hRA', h1']
    exact mem_spanIn_singleton.2 ⟨1, one_mem _, by simp⟩
  have hpA'' : (p : away A (h : K)) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' * algebraMap A _ g1A := by
    rw [hxm', ← map_mul, ← hpA', map_natCast]
  have htA'K : ∀ i, ((tA' i : away A (h : K)) : K) ∈ F.G.pc (wt i) := fun i => by
    show ((algebraMap A (away A (h : K)) (tA i) : away A (h : K)) : K) ∈ _
    rw [e1]; exact mem_subalgebraPiece_iff.1 (htwt i)
  have hm1 : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away A (h : K)) : K) ∈ F.G.pc (∑ i, α' i • wt i) := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial; push_cast
    exact prod_mem_piece F.G _ _ _ (fun i _ => pow_mem_piece F.G (htA'K i) (α' i))
  have hgK : ((algebraMap A (away A (h : K)) g1A : away A (h : K)) : K) ∈ F.G.pc (-∑ i, α' i • wt i) := by
    have hne0 : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away A (h : K)) : K) ≠ 0 := by rw [hcoe]; exact hm0ne
    have hcast : (p : K) = ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away A (h : K)) : K) *
        ((algebraMap A (away A (h : K)) g1A : away A (h : K)) : K) := by
      have := congrArg (fun z : away A (h : K) => (z : K)) hpA''
      exact this
    have e : ((algebraMap A (away A (h : K)) g1A : away A (h : K)) : K) =
        (p : K) * ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' : away A (h : K)) : K)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hne0, hcast, mul_comm]
    rw [e]
    have := F.G.mul _ _ _ _ (natCast_mem_piece_zero F.G p) (F.G.inv _ _ hm1)
    rwa [zero_add] at this
  refine ⟨away A (h : K), n, Finset.univ.filter (fun i => α' i ≠ 0), α', tA', algebraMap A _ g1A, Rb, i1, i2, i3,
    tb, eb.trans (Ideal.quotEquivOfEq (by rw [map_monomial])), wt, -∑ i, α' i • wt i, hA'c, hA'U, hRA', hne,
    fun i hi => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2, fun i hi => by simpa using hi, hpA'', ?_,
    hpi', ?_, htb, ?_, hA'i, htA'K, hgK, neg_add_cancel _⟩
  · show IsSMulRegular _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial (fun i => algebraMap A (away A (h : K)) (tA i)) α')
    rw [← map_monomial]; exact hreg
  · intro R' hR' h1'
    have hA'R' : (away A (h : K)) ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR'
    obtain ⟨Q, hQ, hQU, -, hQloc⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.exists_isPrime_eq_localizationAt_of_mem_spec hA'R' hR'
    letI : Algebra (away A (h : K)) R' := (Subalgebra.inclusion hA'R').toRingHom.toAlgebra
    haveI := hQ
    haveI := hQloc
    have hmem : algebraMap A (away A (h : K)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α') ∈ Q := by
      rw [map_monomial]
      show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA' α' ∈ Q
      rw [hQU]
      intro hu
      apply h1'
      rw [hpi' R' hR']
      exact mem_spanIn_singleton.2 ⟨_, hu.2.2, (inv_mul_cancel₀ hu.2.1).symm⟩
    exact hδ Q hmem R'
  · intro i
    rw [RingEquiv.trans_apply, heb i, Ideal.quotEquivOfEq_mk]

theorem existsHomogeneousChartData_of_homogeneousLocalTiltExists {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (hO : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
      (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SncLocusOpen Λ t)
    (hHomLocalTilt : HomogeneousLocalTiltExists Λ) : ExistsHomogeneousChartData Λ :=
  existsHomogeneousChartData_of_homogeneousLogChartExistsAtPrime hO (homogeneousLogChartExistsAtPrime_of_localTiltExists hHomLocalTilt (fun p _ => pBasisOfRegularLocalRing p) (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.kunzRegularity p))

end HomogeneousChartData
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
