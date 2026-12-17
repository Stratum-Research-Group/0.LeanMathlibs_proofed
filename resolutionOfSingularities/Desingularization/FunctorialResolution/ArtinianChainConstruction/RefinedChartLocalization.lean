import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.GeneratorConditions
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.KaehlerRank.ChartsInReesCharts
import Desingularization.FunctorialResolution.LocalizedCharts.AdjoinRatios
import Desingularization.FunctorialResolution.LocalizedCharts.RatioPrimeIdeal
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.RefinedChartLocalization
set_option maxHeartbeats 800000

universe u

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private theorem refinedChart_localization_step [IsArtinianRing K] [IsReduced K] {C : Type u} [CommRing C]
    (φ : C →+* K) (I₀ : Ideal C) (R₁ R₂ : Subalgebra A K) {m : ℕ} (nG : Fin m → K) (l : Fin m)
    (hφR : ∀ a, φ a ∈ R₂) (hg₁n : nG l ∈ nonZeroDivisors K) (t₁ t₂ : K) (ht₁ : t₁ ∈ R₁) (ht₂ : t₂ ∈ R₂)
    (hu₁ : IsUnit t₁) (hu₂ : IsUnit t₂) (hB : _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₁ t₁ = _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₂ t₂)
    (h12 : ∀ n ∈ Set.range nG, n ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₂ t₂) (φ '' (I₀ : Set C)))
    (h21 : ∀ n ∈ φ '' (I₀ : Set C), n ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₂ t₂) (Set.range nG))
    (P : Ideal (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l)))) (hPp : P.IsPrime)
    (ht₁P : ∀ h, (⟨t₁, h⟩ : _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) ∉ P) :
    ∃ g ∈ I₀, φ g ∈ nonZeroDivisors K ∧ ∃ (t : K) (ht : t ∈ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) (t' : K),
      (⟨t, ht⟩ : _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) ∉ P ∧ t ∈ nonZeroDivisors K ∧
      t' ∈ nonZeroDivisors K ∧ t' ∈ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g)) ∧
      _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t = _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t' := by
  have := hPp
  have hR₁X' : R₁ ≤ (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) := fun x hx => _root_.Desingularization.FunctorialResolution.LocalizedCharts.subset_integralClosure_adjoinRatios hx
  have ht₁X' : t₁ ∈ (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) := hR₁X' ht₁
  have hug₁ : IsUnit (nG l) := IsArtinianRing.isUnit_of_mem_nonZeroDivisors hg₁n
  have h21' : ∀ n ∈ φ '' (I₀ : Set C), n ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₁ t₁) (Set.range nG) := fun n hn => by
    rw [hB]; exact h21 n hn
  have h12' : ∀ n ∈ Set.range nG, n ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₁ t₁) (φ '' (I₀ : Set C)) := fun n hn => by
    rw [hB]; exact h12 n hn
  have hpowB : ∀ b ∈ _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₁ t₁, ∃ n : ℕ, t₁ ^ n * b ∈ (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) := fun b hb => by
    obtain ⟨n, hn⟩ := (_root_.Desingularization.FunctorialResolution.LocalizedCharts.mem_adjoinInverse_iff ht₁ hu₁).1 hb
    exact ⟨n, hR₁X' hn⟩
  have hφpow : ∀ a : C, ∃ n : ℕ, t₁ ^ n * φ a ∈ (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) := fun a => hpowB _ (by rw [hB]; exact _root_.Desingularization.FunctorialResolution.LocalizedCharts.le_adjoinInverse R₂ t₂ (hφR a))
  have hg₁S : nG l ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₁ t₁) (φ '' (I₀ : Set C)) := h12' _ ⟨l, rfl⟩
  obtain ⟨g, hgI, hgBad, hg₂n⟩ := _root_.Desingularization.FunctorialResolution.LocalizedCharts.exists_mem_avoiding_nonZeroDivisor φ I₀ (_root_.Desingularization.FunctorialResolution.LocalizedCharts.ratioPrimeIdeal P φ I₀ ht₁X' (nG l) hφpow)
    (_root_.Desingularization.FunctorialResolution.LocalizedCharts.not_le_ratioPrimeIdeal P φ I₀ ht₁X' (ht₁P ht₁X') hug₁ hφpow hpowB hg₁S) (_root_.Desingularization.FunctorialResolution.LocalizedCharts.not_le_comap_minimalPrimes φ I₀ hg₁n hg₁S)
  have hug₂ : IsUnit (φ g) := IsArtinianRing.isUnit_of_mem_nonZeroDivisors hg₂n
  have hgN : φ g ∈ φ '' (I₀ : Set C) := ⟨g, hgI, rfl⟩
  have hlkX : _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₁ t₁ ≤ _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁ := _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse_le (fun x hx => _root_.Desingularization.FunctorialResolution.LocalizedCharts.le_adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁ (hR₁X' hx)) (_root_.Desingularization.FunctorialResolution.LocalizedCharts.inverse_mem_adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁)
  have hq₁ : φ g * Ring.inverse (nG l) ∈ _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁ :=
    _root_.Desingularization.FunctorialResolution.LocalizedCharts.mul_inverse_mem_of_mem_span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₁ t₁) (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁) hlkX (Set.range nG) (fun n hn => _root_.Desingularization.FunctorialResolution.LocalizedCharts.le_adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l))) t₁ (_root_.Desingularization.FunctorialResolution.LocalizedCharts.ratio_mem_integralClosure_adjoinRatios hn)) (h21' _ hgN)
  obtain ⟨a, ha⟩ := (_root_.Desingularization.FunctorialResolution.LocalizedCharts.mem_adjoinInverse_iff ht₁X' hu₁).1 hq₁
  have haP : (⟨_, ha⟩ : (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l)))) ∉ P := fun h => hgBad ((_root_.Desingularization.FunctorialResolution.LocalizedCharts.mem_ratioPrimeIdeal_iff P φ I₀ ht₁X' (nG l) hφpow g).2 ⟨hgI, a, ha, h⟩)
  have ht₂g : t₂ ∈ (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) := _root_.Desingularization.FunctorialResolution.LocalizedCharts.subset_integralClosure_adjoinRatios ht₂
  have hlkXg : _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₂ t₂ ≤ _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂ := _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse_le (fun x hx => _root_.Desingularization.FunctorialResolution.LocalizedCharts.le_adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂ (_root_.Desingularization.FunctorialResolution.LocalizedCharts.subset_integralClosure_adjoinRatios hx)) (_root_.Desingularization.FunctorialResolution.LocalizedCharts.inverse_mem_adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂)
  have hq₂ : nG l * Ring.inverse (φ g) ∈ _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂ :=
    _root_.Desingularization.FunctorialResolution.LocalizedCharts.mul_inverse_mem_of_mem_span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse R₂ t₂) (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂) hlkXg _ (fun n hn => _root_.Desingularization.FunctorialResolution.LocalizedCharts.le_adjoinInverse (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₂ : Set K) (φ '' (I₀ : Set C)) (φ g))) t₂ (_root_.Desingularization.FunctorialResolution.LocalizedCharts.ratio_mem_integralClosure_adjoinRatios hn)) (h12 _ ⟨l, rfl⟩)
  obtain ⟨b, hb⟩ := (_root_.Desingularization.FunctorialResolution.LocalizedCharts.mem_adjoinInverse_iff ht₂g hu₂).1 hq₂
  have hmain := _root_.Desingularization.FunctorialResolution.LocalizedCharts.exists_chart_localization_mem ht₁ ht₂ hu₁ hu₂ hug₁ hug₂ hB h12 h21' a b ha hb
  have hiu₁ : IsUnit (Ring.inverse (nG l)) := IsUnit.of_mul_eq_one (nG l) (Ring.inverse_mul_cancel _ hug₁)
  have hiu₂ : IsUnit (Ring.inverse (φ g)) := IsUnit.of_mul_eq_one (φ g) (Ring.inverse_mul_cancel _ hug₂)
  refine ⟨g, hgI, hg₂n, t₁ * (t₁ ^ a * (φ g * Ring.inverse (nG l))), Subalgebra.mul_mem _ ht₁X' ha,
    t₂ * (t₂ ^ b * (nG l * Ring.inverse (φ g))), ?_, ?_, ?_, Subalgebra.mul_mem _ ht₂g hb, hmain⟩
  · have e : (⟨_, Subalgebra.mul_mem _ ht₁X' ha⟩ : (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l)))) = (⟨t₁, ht₁X'⟩ : (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (A := A) (R₁ : Set K) (Set.range nG) (nG l)))) * ⟨_, ha⟩ :=
      Subtype.ext (by simp only [Subalgebra.coe_mul])
    rw [e]; intro h
    rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
    · exact ht₁P ht₁X' h
    · exact haP h
  · exact (hu₁.mul ((hu₁.pow a).mul (hug₂.mul hiu₁))).mem_nonZeroDivisors
  · exact (hu₂.mul ((hu₂.pow b).mul (hug₁.mul hiu₂))).mem_nonZeroDivisors

private lemma awayLift_algebraMap (x : K) (hx : IsUnit x) (z : K) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (algebraMap K (Localization.Away x) z) = z := by
  unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions IsLocalization.Away.lift
  rw [IsLocalization.lift_eq]; rfl

private lemma awayLift_invSelf (x : K) (hx : IsUnit x) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (IsLocalization.Away.invSelf x) = Ring.inverse x := by
  symm; apply _root_.Desingularization.FunctorialResolution.LocalizedCharts.ring_inverse_eq_of_mul_eq_one
  have h := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx) (IsLocalization.Away.mul_invSelf x :
    algebraMap K (Localization.Away x) x * IsLocalization.Away.invSelf x = 1)
  rw [map_mul, map_one, awayLift_algebraMap] at h
  rw [mul_comm]; exact h

private lemma awayLift_mem_chart {mc : ℕ} (cc : Fin mc → K) {𝔟 : Submodule A K} (h𝔟 : Submodule.span A (Set.range cc) = 𝔟)
    (x : K) (hx : IsUnit x) (y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 x) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (y : Localization.Away x) ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc x := by
  let D₂ : Subalgebra A K := _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (Set.range (algebraMap A K)) (Set.range cc) x
  let G₁ : Set (Localization.Away x) :=
    {z | ∃ g ∈ 𝔟, z = algebraMap K (Localization.Away x) g * IsLocalization.Away.invSelf x}
  let φA : Localization.Away x →ₐ[A] K := AlgHom.mk (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx) (fun a => by
    rw [IsScalarTower.algebraMap_apply A K (Localization.Away x)]; exact awayLift_algebraMap x hx _)
  have hG : ∀ g ∈ 𝔟, g * Ring.inverse x ∈ D₂ := by
    intro g hg
    rw [← h𝔟] at hg
    induction hg using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
    | zero => rw [zero_mul]; exact D₂.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact D₂.add_mem ha hb
    | smul a b _ hb =>
      rw [Algebra.smul_def, mul_assoc]
      exact D₂.mul_mem (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)) hb
  have hmap : (Algebra.adjoin A G₁).map φA ≤ D₂ := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨z, ⟨g, hg, rfl⟩, rfl⟩
    have e : φA (algebraMap K (Localization.Away x) g * IsLocalization.Away.invSelf x) = g * Ring.inverse x := by
      rw [map_mul]
      exact congrArg₂ (· * ·) (awayLift_algebraMap x hx g) (awayLift_invSelf x hx)
    rw [e]; exact hG g hg
  have hy : IsIntegral (Algebra.adjoin A G₁) (y : Localization.Away x) := by
    have h : (y : Localization.Away x) ∈
        (integralClosure (Algebra.adjoin A G₁) (Localization.Away x)).restrictScalars A := y.2
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at h
    exact h
  let ψ : Algebra.adjoin A G₁ →+* D₂ :=
    (φA.toRingHom.comp (Algebra.adjoin A G₁).val.toRingHom).codRestrict D₂
      (fun z => hmap (Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩))
  have h2 : IsIntegral D₂ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (y : Localization.Away x)) :=
    hy.map_of_comp_eq ψ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx) (RingHom.ext fun _ => rfl)
  exact (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.mem_relIntegralClosure (D := D₂)).2 h2

private lemma exists_unit_generators {M : Submodule A K} (hM : M.FG) (hU : Submodule.span A {x | x ∈ M ∧ IsUnit x} = M) :
    ∃ (n : ℕ) (cg : Fin n → K), Submodule.span A (Set.range cg) = M ∧ ∀ j, IsUnit (cg j) := by
  classical
  obtain ⟨G, hG⟩ := hM
  have hsel : ∀ g ∈ G, ∃ T : Finset K, (T : Set K) ⊆ {x | x ∈ M ∧ IsUnit x} ∧ g ∈ Submodule.span A (T : Set K) := by
    intro g hg
    have h : g ∈ Submodule.span A {x | x ∈ M ∧ IsUnit x} := by rw [hU, ← hG]; exact Submodule.subset_span hg
    exact Submodule.mem_span_finite_of_mem_span h
  choose T hT1 hT2 using hsel
  let U : Finset K := G.attach.biUnion (fun g => T g.1 g.2)
  have hUsub : (U : Set K) ⊆ {x | x ∈ M ∧ IsUnit x} := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_biUnion] at hz
    obtain ⟨g, _, hg⟩ := hz
    exact hT1 g.1 g.2 hg
  have hspan : Submodule.span A (U : Set K) = M := by
    refine le_antisymm (Submodule.span_le.2 fun z hz => (hUsub hz).1) ?_
    rw [← hG]
    refine Submodule.span_le.2 fun g hg => Submodule.span_mono ?_ (hT2 g hg)
    intro z hz
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨⟨g, hg⟩, Finset.mem_attach _ _, hz⟩
  have hrange : Set.range (fun j : Fin U.card => (U.equivFin.symm j : K)) = (U : Set K) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩; exact (U.equivFin.symm j).2
    · intro hz; exact ⟨U.equivFin ⟨z, hz⟩, by simp⟩
  exact ⟨U.card, fun j => (U.equivFin.symm j : K), by rw [hrange]; exact hspan,
    fun j => (hUsub (U.equivFin.symm j).2).2⟩

end

private theorem refinedChartLocalization_of_setup (hXX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BlowupChartsLocallyCoveredByProductCharts.{u}) (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A]
    [CommRing K] [Algebra A K] (hft : Algebra.FiniteType k A) {𝔈 : Submodule A K} {IS : Ideal A} {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K}
    (s : Finset ℕ) (e : ℕ → K) (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) (hU1 : Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈)
    (hU2 : Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (mc : ℕ) (cc : Fin mc → K)
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (hunit : ∀ i, IsUnit (cc i)) (mn : Fin mc → ℕ)
    (nnG : ∀ i, Fin (mn i) → K) (hN : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG) (hT : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsAgreeWithFitting k Q 𝔈 IS s e cc nnG) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG := by
  classical
  intro i l 𝔓 h𝔓 _
  have := h𝔓
  have : IsArtinianRing K := hR.1
  have : IsReduced K := hR.2.1
  have := hft
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hXX' : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) ≤ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l := fun x hx =>
    _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_relIntegralClosure _ (Algebra.subset_adjoin (Or.inl hx))
  have : (𝔓.comap (Subalgebra.inclusion hXX')).IsPrime := Ideal.comap_isPrime (Subalgebra.inclusion hXX') 𝔓
  have hFG1 : 𝔈.FG := hR.2.2.2.1
  have hFG2 : (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS).FG := hFG1.mul ((IsNoetherian.noetherian IS).map _)
  obtain ⟨na, cg, hcg, hcgu⟩ := exists_unit_generators hFG1 hU1
  obtain ⟨nb, cg', hcg', hcgu'⟩ := exists_unit_generators hFG2 hU2
  have hprod : ∀ j j', IsUnit (cg j * cg' j') := fun j j' => (hcgu j).mul (hcgu' j')
  obtain ⟨j, j', t₁, ht₁, t₂, ht₁q, ht₁n, ht₂n, ht₂X, hB⟩ :=
    (hXX A K 𝔈 IS mc cc hspan hunit).1 na nb cg cg' hcg hcg' hprod i (𝔓.comap (Subalgebra.inclusion hXX')) inferInstance
  have hc𝔈 : cg j ∈ 𝔈 := by rw [← hcg]; exact Submodule.subset_span ⟨j, rfl⟩
  have hc'm : cg' j' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS := by rw [← hcg']; exact Submodule.subset_span ⟨j', rfl⟩
  have hc : cg j ∈ Q.piece (0 + 1, 0) := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hR.2.2.1 _ _).2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.integralOverSubmodule_of_mem (by
    show cg j ∈ 𝔈 ^ (0 + 1 + 0) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ 0
    rw [pow_zero, mul_one, add_zero, zero_add, pow_one]; exact hc𝔈))
  have hc' : cg' j' ∈ Q.piece (0, 0 + 1) := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hR.2.2.1 _ _).2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.integralOverSubmodule_of_mem (by
    show cg' j' ∈ 𝔈 ^ (0 + (0 + 1)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (0 + 1)
    rw [zero_add, zero_add, pow_one, pow_one]; exact hc'm))
  have hu : IsUnit (cg j * cg' j') := hprod j j'
  obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.normalized_blowup_chart_embeds_in_rees_chart A K 𝔈 IS Q hR.2.2.1 (cg j) (cg' j') hc hc' hc𝔈 hc'm
  have hρ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS (cg j) (cg' j') hc hc' ρ := ⟨hρ1, hρ2, hρ3⟩
  have hTie := hT i (cg j) (cg' j') hc hc' hc𝔈 hc'm hu ρ hρ
  let φr : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (cg j * cg' j') →+* K :=
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (cg j * cg' j') hu).comp (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (cg j * cg' j')).val.toRingHom
  have hφ : ∀ y, φr y = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (cg j * cg' j') hu (y : Localization.Away (cg j * cg' j')) := fun _ => rfl
  have hNe : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e (cg j) (cg' j') hc hc' hu ρ =
      φr '' (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) : Set (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (cg j * cg' j'))) := by
    ext z; simp only [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage, Set.mem_image, hφ]
  rw [hNe] at hTie
  have hB' : _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) t₁ = _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j')) t₂ := hB
  have hYB : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j')) ≤
      _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j')) t₂ := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · rw [← hB']; exact _root_.Desingularization.FunctorialResolution.LocalizedCharts.le_adjoinInverse _ t₁ hx
    · exact _root_.Desingularization.FunctorialResolution.LocalizedCharts.le_adjoinInverse _ t₂ hx
  have h12 : ∀ n ∈ Set.range (nnG i), n ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j')) t₂)
      (φr '' (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) : Set (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (cg j * cg' j')))) := by
    intro n hn
    have h := Submodule.subset_span
      (R := Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j'))) hn
    rw [hTie] at h
    exact _root_.Desingularization.FunctorialResolution.LocalizedCharts.mem_span_of_le hYB h
  have h21 : ∀ n ∈ φr '' (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) : Set (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (cg j * cg' j'))),
      n ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j')) t₂) (Set.range (nnG i)) := by
    intro n hn
    have h : n ∈ Submodule.span
        (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j'))) (Set.range (nnG i)) := by
      rw [hTie]; exact Submodule.subset_span hn
    exact _root_.Desingularization.FunctorialResolution.LocalizedCharts.mem_span_of_le hYB h
  have hφR : ∀ a, φr a ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j') := fun a => by
    rw [hφ]; exact awayLift_mem_chart cc hspan (cg j * cg' j') hu a
  have ht₁P : ∀ h, (⟨t₁, h⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) ∉ 𝔓 := fun h hP =>
    ht₁q (Ideal.mem_comap.2 (by rw [Subalgebra.inclusion_mk]; exact hP))
  obtain ⟨g, hgI, hgn, t, ht, t', h1, h2, h3, h4, h5⟩ := refinedChart_localization_step (A := A) φr (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e))
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j')) (nnG i) l hφR (hN.1 i l).2 t₁ t₂ ht₁ ht₂X
    (IsArtinianRing.isUnit_of_mem_nonZeroDivisors ht₁n) (IsArtinianRing.isUnit_of_mem_nonZeroDivisors ht₂n) hB' h12 h21
    𝔓 h𝔓 ht₁P
  rw [hφ] at hgn
  rw [← hNe, hφ] at h4 h5
  exact ⟨cg j, cg' j', hc, hc', hc𝔈, hc'm, hu, ρ, hρ, g, hgI, hgn, t, ht, t', h1, h2, h3, h4, h5⟩

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.refinedChartLocalization_of_chartLocalization (hXX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BlowupChartsLocallyCoveredByProductCharts.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsAreLocallyCovered.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft _ 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc
    hspan hunit mn nnG hN hT
  exact refinedChartLocalization_of_setup hXX k A K hft s e hR hU1 hU2 mc cc hspan hunit mn nnG hN hT

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.RefinedChartLocalization
