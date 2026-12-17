import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImages
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingImageCompatibility
import Desingularization.FunctorialResolution.ArtinianChainConstruction.GeneratorConditions
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ReesDegrees
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.KaehlerRank.ChartsInReesCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealGluing.UnitChartCentre.NormalizedIdealGluing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

structure _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealGluing.UnitChartCentre {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K)
    (IS : Ideal A) : Type u where
  first : K
  second : K
  first_mem_piece : first ∈ Q.piece (0 + 1, 0)
  second_mem_piece : second ∈ Q.piece (0, 0 + 1)
  first_mem : first ∈ 𝔈
  second_mem : second ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS
  isUnit_mul : IsUnit (first * second)
  chartMap : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (first * second) →+* Q.Chart first_mem_piece second_mem_piece
  isChartEmbedding : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS first second first_mem_piece second_mem_piece chartMap

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private abbrev centreAlgebra {mc : ℕ} (cc : Fin mc → K) (b : K) : Subalgebra A K :=
  Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse b) '' Set.range cc)

private lemma centreAlgebra_fg {mc : ℕ} (cc : Fin mc → K) (b : K) : (centreAlgebra (A := A) cc b).FG := by
  classical
  have hS : ((fun n => n * Ring.inverse b) '' Set.range cc).Finite := (Set.finite_range _).image _
  refine ⟨hS.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  apply le_antisymm (Algebra.adjoin_mono Set.subset_union_right)
  rw [Algebra.adjoin_le_iff]
  refine Set.union_subset ?_ Algebra.subset_adjoin
  rintro _ ⟨a, rfl⟩
  exact Subalgebra.algebraMap_mem _ a

private lemma mul_inverse_mem_centreAlgebra {mc : ℕ} (cc : Fin mc → K) (b : K) {x : K} (hx : x ∈ Submodule.span A (Set.range cc)) :
    x * Ring.inverse b ∈ centreAlgebra (A := A) cc b := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [Algebra.smul_def, mul_assoc]; exact mul_mem (Subalgebra.algebraMap_mem _ a) hx

private lemma pow_mul_inverse_mem_centreAlgebra {mc : ℕ} (cc : Fin mc → K) (b : K) : ∀ (n : ℕ) {x : K},
    x ∈ Submodule.span A (Set.range cc) ^ n → x * Ring.inverse b ^ n ∈ centreAlgebra (A := A) cc b
  | 0, x, hx => by
    rw [pow_zero, mul_one]
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨a, rfl⟩ := hx
    exact Subalgebra.algebraMap_mem _ a
  | n + 1, x, hx => by
    rw [pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem y hy z hz =>
      have h := mul_mem (pow_mul_inverse_mem_centreAlgebra cc b n hy) (mul_inverse_mem_centreAlgebra cc b hz)
      convert h using 1
      ring
    | add y _ z _ hy hz => rw [add_mul]; exact add_mem hy hz

private lemma isLocalization_of_fractions [IsArtinianRing K] (R : Subalgebra A K)
    (hfr : ∀ y : K, ∃ r₁ r₂ : K, r₁ ∈ R ∧ r₂ ∈ R ∧ IsUnit r₂ ∧ y * r₂ = r₁) :
    IsLocalization (nonZeroDivisors R) K := by
  have hnz2 : ∀ (r : K) (hr : r ∈ R), IsUnit r → (⟨r, hr⟩ : R) ∈ nonZeroDivisors R := by
    intro r hr hu
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    have h1 : (x : K) * r = 0 := congrArg Subtype.val hx
    refine Subtype.ext ?_
    have h2 : (x : K) = (x : K) * r * hu.unit⁻¹ := by
      rw [mul_assoc, show r * (hu.unit⁻¹ : Kˣ) = 1 from hu.mul_val_inv, mul_one]
    rw [h2, h1, zero_mul]; rfl
  have hunit : ∀ r : R, r ∈ nonZeroDivisors R → IsUnit (r : K) := by
    intro r hr
    refine IsArtinianRing.isUnit_of_mem_nonZeroDivisors ?_
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    have ⟨r₁, r₂, h1, h2, hu2, hy⟩ := hfr z
    have h3 : (⟨r₁, h1⟩ : R) * r = 0 := Subtype.ext (by
      show r₁ * (r : K) = 0
      rw [← hy, mul_right_comm, hz, zero_mul])
    have h4 : r₁ = 0 := congrArg Subtype.val ((mem_nonZeroDivisors_iff_right.1 hr) _ h3)
    have h5 : z = z * r₂ * hu2.unit⁻¹ := by
      rw [mul_assoc, show r₂ * (hu2.unit⁻¹ : Kˣ) = 1 from hu2.mul_val_inv, mul_one]
    rw [h5, hy, h4, zero_mul]
  refine (isLocalization_iff _ _).2 ⟨fun y => hunit y y.2, fun z => ?_, fun {x y} h => ⟨1, by rw [Subtype.ext h]⟩⟩
  have ⟨r₁, r₂, h1, h2, hu2, hy⟩ := hfr z
  exact ⟨(⟨r₁, h1⟩, ⟨⟨r₂, h2⟩, hnz2 r₂ h2 hu2⟩), hy⟩

private lemma fractions_centreAlgebra {𝔈 : Submodule A K} {IS : Ideal A} {mc : ℕ} {cc : Fin mc → K}
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (b : K) (hb : IsUnit b)
    {u : K} (hu𝔈 : u ∈ 𝔈) (hu : IsUnit u) {g : A} (hg : g ∈ IS) (hgu : IsUnit (algebraMap A K g))
    (hfr : ∀ y : K, ∃ (n : ℕ) (x₁ x₂ : K), x₁ ∈ 𝔈 ^ n ∧ x₂ ∈ 𝔈 ^ n ∧ IsUnit x₂ ∧ y * x₂ = x₁) (y : K) :
    ∃ r₁ r₂ : K, r₁ ∈ centreAlgebra (A := A) cc b ∧ r₂ ∈ centreAlgebra (A := A) cc b ∧ IsUnit r₂ ∧ y * r₂ = r₁ := by
  have ⟨n, x₁, x₂, h1, h2, hu2, hy⟩ := hfr y
  have hgm : algebraMap A K g ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) IS := Submodule.mem_map_of_mem hg
  have hw : (u * algebraMap A K g) ^ n ∈ (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ^ n :=
    Submodule.pow_mem_pow _ (Submodule.mul_mem_mul hu𝔈 hgm) n
  have hm : ∀ x ∈ 𝔈 ^ n, x * (u * algebraMap A K g) ^ n ∈ Submodule.span A (Set.range cc) ^ n := fun x hx => by
    rw [hspan, mul_pow]; exact Submodule.mul_mem_mul hx hw
  have hinv : IsUnit (Ring.inverse b) := by
    obtain ⟨v, rfl⟩ := hb; rw [Ring.inverse_unit]; exact v⁻¹.isUnit
  refine ⟨x₁ * (u * algebraMap A K g) ^ n * Ring.inverse b ^ n, x₂ * (u * algebraMap A K g) ^ n * Ring.inverse b ^ n,
    pow_mul_inverse_mem_centreAlgebra cc b n (hm _ h1), pow_mul_inverse_mem_centreAlgebra cc b n (hm _ h2), (hu2.mul ((hu.mul hgu).pow n)).mul (hinv.pow n), ?_⟩
  rw [← hy]; ring

private lemma isNoetherianRing_generatedAlgebra (k : Type u) [Field k] [PerfectField k] [Algebra k A] (hI : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureFiniteOverIntermediate.{u})
    (hft : Algebra.FiniteType k A) (hred : IsReduced A) [IsNoetherianRing A] [IsArtinianRing K] (hRK : IsReduced K)
    {mc : ℕ} (cc : Fin mc → K) (b : K)
    (hfr : ∀ y : K, ∃ r₁ r₂ : K, r₁ ∈ centreAlgebra (A := A) cc b ∧ r₂ ∈ centreAlgebra (A := A) cc b ∧ IsUnit r₂ ∧ y * r₂ = r₁) :
    IsNoetherianRing (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b) :=
  isNoetherianRing_of_fg (hI k A K hft hred hRK (centreAlgebra (A := A) cc b) (centreAlgebra_fg cc b) (isLocalization_of_fractions _ hfr)
    (centreAlgebra (A := A) cc b) (centreAlgebra_fg cc b) le_rfl)

private lemma exists_unit_generators (N : Submodule A K) (hN : N.FG) (hU : Submodule.span A {x | x ∈ N ∧ IsUnit x} = N) :
    ∃ (n : ℕ) (g : Fin n → K), Submodule.span A (Set.range g) = N ∧ ∀ j, g j ∈ N ∧ IsUnit (g j) := by
  classical
  obtain ⟨t, ht⟩ := hN
  have hx : ∀ x ∈ t, ∃ T : Finset K, (T : Set K) ⊆ {x | x ∈ N ∧ IsUnit x} ∧ x ∈ Submodule.span A (T : Set K) := by
    intro x hxt
    have h : x ∈ Submodule.span A {x | x ∈ N ∧ IsUnit x} := by rw [hU, ← ht]; exact Submodule.subset_span hxt
    exact Submodule.mem_span_finite_of_mem_span h
  choose T hT1 hT2 using hx
  let U : Finset K := t.attach.biUnion (fun x => T x.1 x.2)
  have hUsub : (U : Set K) ⊆ {x | x ∈ N ∧ IsUnit x} := by
    intro y hy
    have ⟨x, _, hy'⟩ := Finset.mem_biUnion.1 hy
    exact hT1 x.1 x.2 hy'
  let e := U.equivFin
  refine ⟨U.card, fun j => (e.symm j : K), ?_, fun j => hUsub (e.symm j).2⟩
  have hr : Set.range (fun j => (e.symm j : K)) = (U : Set K) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact (e.symm j).2
    · intro hy; exact ⟨e ⟨y, hy⟩, by simp⟩
  rw [hr]
  apply le_antisymm
  · rw [Submodule.span_le]; exact fun y hy => (hUsub hy).1
  · rw [← ht, Submodule.span_le]
    intro x hxt
    exact Submodule.span_mono (fun y hy => Finset.mem_biUnion.2 ⟨⟨x, hxt⟩, Finset.mem_attach _ _, hy⟩) (hT2 x hxt)

end

end

end

section

noncomputable section

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalized_ideal_generators_of_steps (hC : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImagesCompatible.{u}) (hP : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterPowerInFittingIdealImage.{u}) (hS : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImageSubsetCenterSpan.{u}) (hE : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImageEqCenterSet.{u})
    (hG : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsGlue.{u}) (hI : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureFiniteOverIntermediate.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsExist.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU hU' hD hFF hP'
    mc cc hspan hunit
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hAr : IsArtinianRing K := hR.1
  have hRK : IsReduced K := hR.2.1
  have hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS := hR.2.2.1
  let bC : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealGluing.UnitChartCentre Q 𝔈 IS → K := fun α => α.first * α.second
  let N : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealGluing.UnitChartCentre Q 𝔈 IS → Set K := fun α => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e α.first α.second α.first_mem_piece α.second_mem_piece α.isUnit_mul α.chartMap
  have hbs : ∀ α, bC α ∈ Submodule.span A (Set.range cc) := fun α => by
    rw [hspan]; exact Submodule.mul_mem_mul α.first_mem α.second_mem
  have hcompat : ∀ α β, Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K) ∪
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC β) : Set K))) (N α) = Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K) ∪
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC β) : Set K))) (N β) := fun α β =>
    hC k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP' mc cc hspan hunit α.first α.second α.first_mem_piece
      α.second_mem_piece α.first_mem α.second_mem α.isUnit_mul α.chartMap α.isChartEmbedding β.first β.second β.first_mem_piece β.second_mem_piece β.first_mem β.second_mem β.isUnit_mul β.chartMap β.isChartEmbedding
  have hsub : ∀ α, N α ⊆ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α)) (algebraMap A K '' (IS : Set A)) := fun α =>
    hS k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP' mc cc hspan hunit α.first α.second α.first_mem_piece
      α.second_mem_piece α.first_mem α.second_mem α.isUnit_mul α.chartMap α.isChartEmbedding
  have hpow : ∀ α, ∃ h : ℕ, ∀ x ∈ IS ^ h, algebraMap A K x ∈ N α := fun α =>
    hP k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP' mc cc hspan hunit α.first α.second α.first_mem_piece
      α.second_mem_piece α.first_mem α.second_mem α.isUnit_mul α.chartMap α.isChartEmbedding
  have ⟨u, hu𝔈, huu⟩ := hR.2.2.2.2.1
  have ⟨g, hg, hgu⟩ := hR.2.2.2.2.2.1
  have hnoeth : ∀ i, IsNoetherianRing (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) := fun i =>
    isNoetherianRing_generatedAlgebra k hI hft hred hRK cc (cc i) (fractions_centreAlgebra hspan (cc i) (hunit i) hu𝔈 huu hg hgu hR.2.2.2.2.2.2.2.2)
  have hfgIS : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) IS).FG := (IsNoetherian.noetherian IS).map _
  have hcov : ∃ (r : ℕ) (Fc : Fin r → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealGluing.UnitChartCentre Q 𝔈 IS), ∀ i, cc i ∈ Submodule.span A (Set.range (bC ∘ Fc)) := by
    have ⟨n1, g1, hg1, hg1u⟩ := exists_unit_generators 𝔈 hR.2.2.2.1 hU
    have ⟨n2, g2, hg2, hg2u⟩ := exists_unit_generators (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hR.2.2.2.1.mul hfgIS) hU'
    have hρex : ∀ j j', ∃ ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (g1 j * g2 j') →+*
        Q.Chart (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_one_zero hQ (hg1u j).1) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_zero_one hQ (hg2u j').1),
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS (g1 j) (g2 j') (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_one_zero hQ (hg1u j).1) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_zero_one hQ (hg2u j').1) ρ := fun j j' =>
      _root_.Desingularization.FunctorialResolution.GoodSetups.normalized_blowup_chart_embeds_in_rees_chart A K 𝔈 IS Q hQ (g1 j) (g2 j') _ _ (hg1u j).1 (hg2u j').1
    choose ρs hρs using hρex
    let Fc : Fin (n1 * n2) → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealGluing.UnitChartCentre Q 𝔈 IS := fun β =>
      ⟨g1 (finProdFinEquiv.symm β).1, g2 (finProdFinEquiv.symm β).2, _, _, (hg1u _).1, (hg2u _).1,
        (hg1u _).2.mul (hg2u _).2, ρs _ _, hρs _ _⟩
    refine ⟨n1 * n2, Fc, fun i => ?_⟩
    have h1 : cc i ∈ Submodule.span A (Set.range g1) * Submodule.span A (Set.range g2) := by
      rw [hg1, hg2, ← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, rfl⟩
    refine ⟨finProdFinEquiv (j, j'), ?_⟩
    simp [Fc, bC]
  have ⟨r, Fc, hF⟩ := hcov
  have ⟨mn, hmn⟩ := hG A K IS mc cc (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealGluing.UnitChartCentre Q 𝔈 IS) bC N hbs (fun α => α.isUnit_mul) hcompat hsub hpow hunit r Fc hF hnoeth
    ⟨g, hg, hgu⟩
  have ⟨nnG, hcl, htie0⟩ := hmn
  have htie : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsAgreeWithFitting k Q 𝔈 IS s e cc nnG := fun i c c' hc hc' hcm hc'm hu ρ hX =>
    htie0 i ⟨c, c', hc, hc', hcm, hc'm, hu, ρ, hX⟩
  refine ⟨mn, nnG, hcl, htie, ?_⟩
  intro i c c' hc hc' hcm hc'm hu
  have ⟨ρ, hρX⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.normalized_blowup_chart_embeds_in_rees_chart A K 𝔈 IS Q hQ c c' hc hc' hcm hc'm
  have h2 := hE k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP' mc cc hspan hunit c c'
    hc hc' hcm hc'm hu ρ hρX
  show Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c')) (Set.range (nnG i)) =
    Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c')) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc')
  rw [h2.1, h2.2]
  exact htie i c c' hc hc' hcm hc'm hu ρ hρX

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealGluing.UnitChartCentre.NormalizedIdealGluing
