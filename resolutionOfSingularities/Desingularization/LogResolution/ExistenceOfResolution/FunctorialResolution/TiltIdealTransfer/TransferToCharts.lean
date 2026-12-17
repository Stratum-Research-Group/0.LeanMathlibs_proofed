import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.IdealNormGluing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.IntegralClosurePowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.UniformNormExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.ValuationBounds
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.TransferToCharts
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP {S : Type u} [CommRing S] {O : Type u} [CommRing O] [CharP O p] (τ : S →+* O) :
    (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O :=
  Ideal.Quotient.lift _ τ fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP_mk {S : Type u} [CommRing S] {O : Type u} [CommRing O] [CharP O p] (τ : S →+* O) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP τ (Ideal.Quotient.mk _ s) = τ s := Ideal.Quotient.lift_mk _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.tiltPointChartHom_liftModP {S : Type u} [CommRing S] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (τ : S →+* O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP τ) = τ := by
  ext s; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP_mk τ s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.valuation_tiltUniformizer_le {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {O : Type u} [CommRing O] [CharP O p]
    [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ : S →+* O) (l : Fin n) (hl : 1 ≤ C.α l) :
    V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ≤ V.v (τ (C.coord l)) := by
  classical
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  calc V.v (τ (C.coord l) ^ C.α l) * ∏ x ∈ Finset.univ.erase l, V.v (τ (C.coord x) ^ C.α x)
      ≤ V.v (τ (C.coord l) ^ C.α l) * 1 :=
        mul_le_mul' le_rfl (Finset.prod_le_one₀ (fun _ _ => zero_le) fun _ _ => V.le_one _)
    _ = V.v (τ (C.coord l)) ^ C.α l := by rw [mul_one, map_pow]
    _ ≤ V.v (τ (C.coord l)) ^ 1 := pow_le_pow_of_le_one zero_le (V.le_one _) hl
    _ = _ := pow_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.exists_pow_prod_coords_mem {n s : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (L : Fin s → Finset (Fin n))
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (Kb : tb.Vb.X.IdealSheafData) (hsupp : (Kb.support : Set tb.Vb.X) ⊆ ⋃ m, tb.colour C L m)
    (Ib : Ideal (S ⧸ Ideal.span {((p : ℕ) : S)})) (hIb : Kb.comap tb.e.inv = _root_.Desingularization.Blowup.specIdealSheaf Ib) :
    ∃ N : ℕ, (∏ l ∈ Finset.univ.biUnion L, Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord l)) ^ N ∈ Ib := by
  classical
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_radical_of_support_subset
  intro x hx
  have hx' : x ∈ (Kb.comap tb.e.inv).support := by rw [hIb]; exact hx
  rw [Scheme.IdealSheafData.support_comap] at hx'
  have h1 : tb.e.inv.base x ∈ (Kb.support : Set tb.Vb.X) := hx'
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hsupp h1)
  have hxx : tb.e.hom.base (tb.e.inv.base x) = x := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.colour, Set.mem_preimage, hxx, Set.mem_iUnion] at hm
  obtain ⟨l, hl, hxl⟩ := hm
  rw [map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.zeroLocus_prod]
  exact Set.mem_biUnion (Finset.mem_biUnion.2 ⟨m, Finset.mem_univ _, hl⟩) hxl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP_tiltPointChartHom {S : Type u} [CommRing S] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (τb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) = τb := by
  ext y
  simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP_mk]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.transfer_tilt_ideal_to_chart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TransferTiltIdealToChart.{u} p := by
  classical
  intro s X χ L γ hstr tb Kb hicl hsupp hball
  obtain ⟨_hdp, _hdE, ⟨f, hft⟩, hα, hπ, _hT, hγ, hLm⟩ := hstr
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime p
  let _ := f.toAlgebra
  have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) χ.S := hft
  have : IsNoetherianRing χ.S := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) χ.S
  obtain ⟨Ib, hIb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (Kb.comap tb.e.inv)
  obtain ⟨Gb, hGb⟩ := (IsNoetherian.noetherian Ib : Ib.FG)
  have hGb' : Ideal.span (Gb : Set (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)})) = Ib := hGb
  let lf : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) → χ.S := Function.surjInv Ideal.Quotient.mk_surjective
  have hlf : ∀ x, Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) (lf x) = x :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective
  let Tb := Gb.image lf
  have hsupT : ∀ {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ : χ.S →+* O),
      (Tb.sup fun x => V.v (τ x)) = Gb.sup fun x => V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP τ x) := by
    intro O _ _ _ V τ
    rw [Finset.sup_image]
    refine Finset.sup_congr rfl fun x _ => ?_
    simp only [Function.comp_apply]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP_mk (p := p) τ (lf x), hlf]
  obtain ⟨N, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.exists_pow_prod_coords_mem χ.C L tb Kb hsupp Ib hIb
  have hαL : ∀ l ∈ Finset.univ.biUnion L, 1 ≤ χ.C.α l := by
    intro l hl
    obtain ⟨m, -, hlm⟩ := Finset.mem_biUnion.1 hl
    rw [hα l]
    have h1 : 1 ≤ X.r0 := le_trans (by omega) X.r0_ge
    have h2 : 1 ≤ γ l := hγ l ((hLm m).1 hlm)
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hMb : ∀ {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ : χ.S →+* O),
      V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) ^ (N * (Finset.univ.biUnion L).card + 1) ≤ Tb.sup fun x => V.v (τ x) := by
    intro O _ _ _ V τ
    rw [hsupT V τ]
    have hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP τ ((∏ l ∈ Finset.univ.biUnion L,
        Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) (χ.C.coord l)) ^ N) ∈
        Ideal.span ((Gb.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP τ) : Finset O) : Set O) := by
      rw [Finset.coe_image, ← Ideal.map_span, hGb']
      exact Ideal.mem_map_of_mem _ hN
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.valuation_le_sup_of_mem_span V _ _ hmem
    rw [Finset.sup_image] at h1
    refine le_trans ?_ h1
    rw [map_pow, map_prod, map_pow, map_prod]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP_mk]
    calc V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) ^ (N * (Finset.univ.biUnion L).card + 1)
        ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) ^ (N * (Finset.univ.biUnion L).card) :=
          pow_le_pow_of_le_one zero_le (V.le_one _) (by omega)
      _ = (∏ _l ∈ Finset.univ.biUnion L, V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ)) ^ N := by
          rw [Finset.prod_const, ← pow_mul, mul_comm]
      _ ≤ (∏ l ∈ Finset.univ.biUnion L, V.v (τ (χ.C.coord l))) ^ N :=
          pow_le_pow_left₀ zero_le (Finset.prod_le_prod₀ (fun _ _ => zero_le)
            fun l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.valuation_tiltUniformizer_le χ.C V τ l (hαL l hl)) N
  obtain ⟨E, T, hE, hTmem, hcore⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.exists_uniform_norm_exponent (p := p) χ.C Tb (N * (Finset.univ.biUnion L).card + 1)
  refine ⟨E, hE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow (_root_.Desingularization.Blowup.specIdealSheaf
    (Ideal.span ((Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) '' (T : Set χ.S)))) 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.isIntegrallyClosedIdealSheaf_integralClosurePow _, ?_, ?_⟩
  · intro x hx
    rw [SetLike.mem_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.integralClosurePow_specIdealSheaf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff] at hx
    obtain ⟨Iπ, hIπ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (X.π.comap χ.c)
    have hIπ' : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} = Iπ := by
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf Iπ
      rw [← hIπ, hπ] at h
      exact SetLike.coe_injective h
    show x ∈ (X.π.comap χ.c).support
    rw [hIπ, ← hIπ', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff, Ideal.map_span, Set.image_singleton, Scheme.zeroLocus_span]
    rw [Scheme.mem_zeroLocus_iff] at hx ⊢
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    have hmem := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal (Ideal.span ((Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) '' (T : Set χ.S))) (Ideal.subset_span ⟨_, hTmem, rfl⟩))
    have hpos : 0 < (N * (Finset.univ.biUnion L).card + 1) * E := Nat.mul_pos (Nat.succ_pos _) hE
    have := hx _ hmem
    rwa [map_pow, map_pow, Scheme.basicOpen_pow _ _ hpos] at this
  · intro O _ _ _ V hAC hF1 j τb hch hcorr
    obtain ⟨⟨τ₀, hL⟩, hD⟩ := hch
    have hN' := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
    have hconst : ∀ τ' : χ.S →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V χ.C j τ' →
        (Tb.sup fun x => V.v (τ' x)) = Tb.sup fun x => V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb x) := by
      intro τ' hc'
      have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePreservesDist V χ.n χ.S hAC χ.C j j τ₀ τ₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) τ' hL hL hD hD hcorr hc'
      have hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j := fun s => by simp
      have hdV : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V χ.C j j = 0 := by
        unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
        apply le_antisymm _ zero_le
        refine Finset.sup_le fun i _ => ?_
        rw [sub_self, ((hN' _ hD).2.2.2.2.1 0).2 (Submodule.zero_mem _), zero_div]
      have h01 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V χ.C j j < 1 := by rw [hdV]; exact zero_lt_one
      obtain ⟨hsb, -⟩ := hd.1.1 ⟨hsc, h01⟩
      have hmax := hd.2 hsc h01
      rw [hdV, max_eq_right zero_le] at hmax
      have hdB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) τ' ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) := by
        rw [hmax]; exact le_max_left _ _
      have hb := hball O V hAC hF1 τb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP τ') hcorr.1 (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.tiltPointChartHom_liftModP]; exact hc'.1)
        (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.tiltPointChartHom_liftModP]; exact hsb) (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.tiltPointChartHom_liftModP]; exact_mod_cast hdB)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.idealNormAt_tilt_eq_sup tb Kb Ib hIb Gb hGb' V, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.idealNormAt_tilt_eq_sup tb Kb Ib hIb Gb hGb' V] at hb
      rw [hsupT V τ', hsupT V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP_tiltPointChartHom]
      exact (NNReal.coe_injective hb).symm
    have hc := hcore O V hAC j τ₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) hL hD hconst (fun τ' _ => hMb V τ')
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.untiltIdealNorm_self_eq_sup V χ T j hD, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.idealNormAt_tilt_eq_sup tb Kb Ib hIb Gb hGb' V, ← hc, hsupT V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.liftModP_tiltPointChartHom,
      NNReal.coe_pow]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.transfer_tilt_ideal_to_chart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TransferTiltIdealToChart.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.transfer_tilt_ideal_to_chart

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.TransferToCharts
