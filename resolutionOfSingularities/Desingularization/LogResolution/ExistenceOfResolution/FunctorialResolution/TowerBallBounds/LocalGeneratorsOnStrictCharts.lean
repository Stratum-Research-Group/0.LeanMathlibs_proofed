import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.EventualFiniteness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.GeneratorsAwayFromElement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.LocalGeneratorsOnStrictCharts
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.valuationMaximalIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Ideal O where
  carrier := {a | Vp.v a < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (Vp.v.map_add a b) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c a ha => by
    simp only [smul_eq_mul, Set.mem_ofPred_eq, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left bot_le (Vp.le_one c)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.mem_valuationMaximalIdeal_iff (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (a : O) : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.valuationMaximalIdeal Vp ↔ Vp.v a < 1 := Iff.rfl

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.instIsPrimeValuationMaximalIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.valuationMaximalIdeal Vp).IsPrime where
  ne_top' := by
    intro h
    have : (1 : O) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.valuationMaximalIdeal Vp := h ▸ Submodule.mem_top
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.mem_valuationMaximalIdeal_iff, map_one] at this
    exact lt_irrefl _ this
  mem_or_mem' := by
    intro a b hab
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.mem_valuationMaximalIdeal_iff, map_mul] at hab
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.mem_valuationMaximalIdeal_iff, not_lt] at ha hb
    have ha1 : Vp.v a = 1 := le_antisymm (Vp.le_one a) ha
    have hb1 : Vp.v b = 1 := le_antisymm (Vp.le_one b) hb
    rw [ha1, hb1, mul_one] at hab
    exact lt_irrefl _ hab

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.isUnit_of_coeff_zero_notMem (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {x : WittVector p O} (h : x.coeff 0 ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.valuationMaximalIdeal Vp) : IsUnit x := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm.isUnit_iff_isUnit_coeff_zero]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.mem_valuationMaximalIdeal_iff, not_lt] at h
  obtain ⟨d, hd⟩ := Vp.dvd_of_le 1 (x.coeff 0) (by rw [map_one]; exact h)
  exact ⟨⟨_, d, hd.symm, by rw [mul_comm]; exact hd.symm⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.coeff_zero_mem_valuationMaximalIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) : ξ.coeff 0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.valuationMaximalIdeal Vp := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.mem_valuationMaximalIdeal_iff]
  have e : (WittVector.teichmuller p a + (p : WittVector p O) * w).coeff 0 = a := by
    have h1 := map_add (WittVector.constantCoeff (p := p) (R := O)) (WittVector.teichmuller p a) ((p : WittVector p O) * w)
    have hp0 : WittVector.constantCoeff (p := p) (R := O) (p : WittVector p O) = 0 := by
      rw [map_natCast]; exact CharP.cast_eq_zero O p
    rw [map_mul, hp0, zero_mul, add_zero] at h1
    exact h1.trans (WittVector.teichmuller_coeff_zero p a)
  rw [e]; exact ha

end

end

section

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.local_generator_on_strict_charts (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.HasLocalGeneratorOnStrictCharts.{u} p := by
  intro s X J hJ hsupp O _ _ _ Vp hAC hF χ L γ hχ j hj
  have hJt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap χ.c) := by
    haveI : Etale χ.c := χ.et
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isLocallyPrincipalNonZeroDivisor_comap χ.c hJ
  let κ : χ.S →+* O := (WittVector.constantCoeff (p := p) (R := O)).comp j
  let 𝔭S : Ideal χ.S := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.valuationMaximalIdeal Vp).comap κ
  have hFF : χ.C.equation p ∈ 𝔭S := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.coeff_zero_mem_valuationMaximalIdeal Vp hj.2
  have hle : Ideal.span {χ.C.equation p} ≤ 𝔭S := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hFF
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) ≤ 𝔭S := by
    rw [Ideal.mk_ker]; exact hle
  haveI h𝔭R : (𝔭S.map (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hmemR : ∀ c : χ.S, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) c ∈
      𝔭S.map (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) ↔ c ∈ 𝔭S :=
    fun c => Ideal.mem_quotient_iff_mem hle
  have hunit : ∀ c : χ.S, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) c ∉
      𝔭S.map (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) → IsUnit (j c) :=
    fun c hc => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.isUnit_of_coeff_zero_notMem Vp (by rw [hmemR] at hc; exact hc)
  let z : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) :=
    ⟨𝔭S.map (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})), h𝔭R⟩
  obtain ⟨U, f, hzU, -, hJU⟩ := hJt z
  obtain ⟨_, ⟨a, rfl⟩, hza, haU⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens) hzU
  let Y := Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))
  let e := Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))
  let r : Γ(Y, ⊤) := e.inv a
  have hWeq : Y.basicOpen r = PrimeSpectrum.basicOpen a := basicOpen_eq_of_affine a
  have hW : IsAffineOpen (Y.basicOpen r) := (isAffineOpen_top Y).basicOpen r
  let Wa : Y.affineOpens := ⟨Y.basicOpen r, hW⟩
  have hWU : Wa.1 ≤ U.1 := by show Y.basicOpen r ≤ U.1; rw [hWeq]; exact haU
  have hJW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.ideal_eq_span_restrict (L := J.comap χ.c) hWU hJU
  have hf' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.generator_mem_nonZeroDivisors hJt Wa _ hJW
  let I : Ideal Γ(Y, ⊤) := (J.comap χ.c).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _)
  have hIW : I.map (algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r)) = Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hWU f} := by
    rw [← hJW, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.map_restrict_ideal (L := J.comap χ.c) (V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) (V' := Wa) le_top]
    rfl
  let 𝔮 : Ideal Γ(Y, ⊤) := (𝔭S.map (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}))).comap e.hom.hom
  haveI : 𝔮.IsPrime := Ideal.comap_isPrime _ _
  have heh : ∀ y, e.hom.hom (e.inv.hom y) = y := fun y => by simp
  have hr : r ∉ 𝔮 := by
    intro h
    have h2 : e.hom.hom (e.inv.hom a) ∈ 𝔭S.map (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) := h
    rw [heh] at h2
    exact ((PrimeSpectrum.mem_basicOpen _ _).mp hza) h2
  haveI : IsLocalization.Away r Γ(Y, Y.basicOpen r) := (isAffineOpen_top Y).isLocalization_basicOpen r
  obtain ⟨g₀, hg₀I, hg₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.exists_mem_generator_of_localization_away r I _ hf' hIW 𝔮 hr
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (e.hom.hom g₀)
  have hunit' : ∀ (c₀ : Γ(Y, ⊤)) (c : χ.S), c₀ ∉ 𝔮 → Ideal.Quotient.mk _ c = e.hom.hom c₀ → IsUnit (j c) :=
    fun c₀ c hc₀ hc => hunit c (by rw [hc]; exact hc₀)
  have lift : ∀ (c₀ y₀ a₀ : Γ(Y, ⊤)) (y : χ.S), c₀ ∉ 𝔮 → e.hom.hom y₀ = Ideal.Quotient.mk _ y →
      c₀ * y₀ = g₀ * a₀ → ∃ c a' b : χ.S, IsUnit (j c) ∧ c * y - g * a' = χ.C.equation p * b := by
    intro c₀ y₀ a₀ y hc₀ hy heq
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (e.hom.hom c₀)
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (e.hom.hom a₀)
    have h1 := congrArg e.hom.hom heq
    rw [map_mul, map_mul, hy, ← hc, ← ha', ← hg, ← map_mul, ← map_mul] at h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h1)
    exact ⟨c, a', b, hunit' c₀ c hc₀ hc, by rw [← hb, mul_comm]⟩
  refine ⟨g, by rw [hg]; exact ⟨g₀, hg₀I, rfl⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, hte⟩ := hx
    have hmap : algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) t ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hWU f} :=
      hIW ▸ Ideal.mem_map_of_mem _ ht
    obtain ⟨c₀, hc₀, a₀, hca⟩ := hg₀ t hmap
    exact lift c₀ t a₀ x hc₀ hte hca
  · have hxa : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∈
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap χ.c) := by
      rw [hχ.2.2.2.2.1]; exact Ideal.subset_span rfl
    obtain ⟨tπ, htπ, htπe⟩ := hxa
    beta_reduce at htπe
    have hy'π : algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) tπ ∈ (X.π.comap χ.c).ideal Wa := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.map_restrict_ideal (L := X.π.comap χ.c) (V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) (V' := Wa) le_top]
      exact Ideal.mem_map_of_mem _ htπ
    have hrad : algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) tπ ∈ (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hWU f}).radical := by
      rw [← PrimeSpectrum.zeroLocus_subset_zeroLocus_singleton_iff]
      intro Q hQ
      have hw : hW.fromSpec Q ∈ Y.zeroLocus {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hWU f} :=
        (Set.ext_iff.mp (hW.fromSpec_preimage_zeroLocus {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hWU f}) Q).mpr hQ
      have hwW : hW.fromSpec Q ∈ Wa.1 := by
        show hW.fromSpec Q ∈ (Y.basicOpen r : Set Y)
        rw [← hW.range_fromSpec]; exact ⟨Q, rfl⟩
      have hwJ : hW.fromSpec Q ∈ (J.comap χ.c).support :=
        (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := Wa) hwW).mpr
          (by rw [hJW, Scheme.zeroLocus_span]; exact hw)
      have hwπ : hW.fromSpec Q ∈ (X.π.comap χ.c).support := by
        rw [Scheme.IdealSheafData.support_comap] at hwJ ⊢; exact hsupp hwJ
      have h2 := (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := Wa) hwW).mp hwπ
      have h3 : hW.fromSpec Q ∈ Y.zeroLocus {algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) tπ} :=
        Y.zeroLocus_mono (Set.singleton_subset_iff.mpr hy'π) h2
      exact (Set.ext_iff.mp (hW.fromSpec_preimage_zeroLocus _) Q).mp h3
    obtain ⟨N, hN⟩ := hrad
    let tπ' : Γ(Y, ⊤) := tπ
    have htπe' : e.hom.hom tπ' = Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) := htπe
    have hN' : (algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) tπ') ^ N ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hWU f} := hN
    have hmap : algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) (tπ' ^ N) ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hWU f} := by
      rw [map_pow]; exact hN'
    obtain ⟨c₀, hc₀, h₀, hch⟩ := hg₀ _ hmap
    obtain ⟨c, h, b, hcu, hcb⟩ := lift c₀ (tπ' ^ N) h₀ ((∏ i, χ.C.coord i ^ χ.C.α i) ^ N) hc₀
      (by rw [map_pow, htπe', map_pow]) hch
    exact ⟨N, c, h, b, hcu, hcb⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.LocalGeneratorsOnStrictCharts
