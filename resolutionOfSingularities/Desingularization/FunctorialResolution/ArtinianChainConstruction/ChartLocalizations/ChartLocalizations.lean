import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartsToFractions
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.FittingDimension
import Desingularization.FunctorialResolution.ChainConstruction.AdjoiningInverses
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.ChartLocalizations
universe u

section

open Polynomial

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.exists_pow_mul_mem_of_isIntegral [Nontrivial K] (X S : Subalgebra A K) (hX : ∀ x : K, IsIntegral X x → x ∈ X) (G : K) (hGX : G ∈ X)
    (hS : ∀ s ∈ S, ∃ m : ℕ, G ^ m * s ∈ X) {x : K} (hx : IsIntegral S x) : ∃ M : ℕ, G ^ M * x ∈ X := by
  classical
  obtain ⟨p, hpm, hp⟩ := hx
  choose m hm using fun i => hS _ (p.coeff i).2
  set n := p.natDegree
  set M := ∑ i ∈ Finset.range (n + 1), m i
  have hmM : ∀ i ≤ n, G ^ M * ((p.coeff i : S) : K) ∈ X := by
    intro i hi
    have : m i ≤ M := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    rw [← Nat.sub_add_cancel this, pow_add, mul_assoc]
    exact mul_mem (pow_mem hGX _) (hm i)
  set pK : K[X] := p.map (algebraMap S K)
  have hnK : pK.natDegree = n := hpm.natDegree_map _
  set q := scaleRoots pK (G ^ M)
  have hqm : q.Monic := by
    rw [Monic, leadingCoeff, natDegree_scaleRoots, coeff_scaleRoots_natDegree]; exact hpm.map _
  have hql : q ∈ lifts (X.val : X →+* K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, hnK, coeff_map]
    by_cases hi : i < n
    · have : n - i = (n - i - 1) + 1 := by omega
      rw [this, pow_succ, ← mul_assoc, mul_comm (algebraMap S K (p.coeff i)), mul_assoc]
      exact ⟨⟨_, mul_mem (pow_mem (pow_mem hGX _) _) (by rw [mul_comm]; exact hmM i hi.le)⟩, rfl⟩
    · rw [show n - i = 0 by omega, pow_zero, mul_one]
      rcases eq_or_lt_of_le (not_lt.1 hi) with h | h
      · rw [← h, ← leadingCoeff, hpm.leadingCoeff, map_one]; exact ⟨1, rfl⟩
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]; exact ⟨0, rfl⟩
  obtain ⟨q', hq', -, hq'm⟩ := lifts_and_natDegree_eq_and_monic hql hqm
  refine ⟨M, hX _ ⟨q', hq'm, ?_⟩⟩
  have e1 : eval₂ (algebraMap X K) (G ^ M * x) q' = eval (G ^ M * x) q := by
    rw [← hq', eval_map]; rfl
  rw [e1]
  have e2 := scaleRoots_eval₂_mul (p := pK) (RingHom.id K) x (G ^ M)
  simp only [RingHom.id_apply] at e2
  rw [← eval₂_id, e2, eval₂_id, eval_map, hp, mul_zero]

section

variable (𝔟 : Submodule A K) (b : K) (hb : IsUnit b)

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_apply (r : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb r = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (r : Localization.Away b) := rfl

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb) := by
  intro r s h
  apply Subtype.val_injective
  have := congrArg (algebraMap K (Localization.Away b)) h
  rwa [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_apply, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_apply, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.algebraMap_awayLift, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.algebraMap_awayLift] at this

variable {mc : ℕ} (cc : Fin mc → K) (hspan : Submodule.span A (Set.range cc) = 𝔟)

include hspan in
theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_mem (r : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb r ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b :=
  (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.mem_chart_iff cc 𝔟 hspan b hb _).2 (by rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_apply, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.algebraMap_awayLift]; exact r.2)

include hspan in
theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.mem_range_chartEmbedding_of_mem {z : K} (hz : z ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b) : ∃ r, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb r = z :=
  ⟨⟨_, (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.mem_chart_iff cc 𝔟 hspan b hb z).1 hz⟩, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap b hb z⟩

variable (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b) (hg : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb g))

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_algebraMap (r : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg (algebraMap _ (Localization.Away g) r) = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb r :=
  IsLocalization.Away.lift_eq g hg r

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_invSelf : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg (IsLocalization.Away.invSelf g) = Ring.inverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb g) := by
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg) (IsLocalization.Away.mul_invSelf (S := Localization.Away g) g)
  rw [map_mul, map_one, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_algebraMap] at h1
  have h2 := Ring.mul_inverse_cancel _ hg
  set x := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg (IsLocalization.Away.invSelf g)
  set y := Ring.inverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb g)
  linear_combination y * h1 - x * h2

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) z
  have e := IsLocalization.mk'_spec (Localization.Away g) r s
  have e' := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg) e
  rw [map_mul, hz, zero_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_algebraMap] at e'
  have hr : r = 0 := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_injective 𝔟 b hb (by rw [← e', map_zero])
  subst hr
  show IsLocalization.mk' (Localization.Away g) 0 s = 0
  exact IsLocalization.mk'_zero s

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.adjoinedChartAlgebra (nn : Ideal (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b)) : Subalgebra A K :=
  Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b : Set K) ∪ (fun n => n * Ring.inverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (g : Localization.Away b))) ''
    ((fun y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (y : Localization.Away b)) '' (nn : Set _)))

include hspan in
theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_mem_adjoin (nn : Ideal (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b)) (c : Localization.Away g) (hc : c ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.blowupChartSubalgebra nn g) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg c ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.adjoinedChartAlgebra 𝔟 b hb cc g nn := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [map_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_invSelf]
    exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
  | algebraMap r => rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_algebraMap]; exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_mem 𝔟 b hb cc hspan r))
  | add x y _ _ hx hy => rw [RingHom.map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

include hspan in
theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.exists_preimage_of_mem_adjoinedChartAlgebra (nn : Ideal (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b)) (z : K) (hz : z ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.adjoinedChartAlgebra 𝔟 b hb cc g nn) :
    ∃ c ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.blowupChartSubalgebra nn g, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg c = z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    · obtain ⟨r, rfl⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.mem_range_chartEmbedding_of_mem 𝔟 b hb cc hspan hx
      exact ⟨_, Subalgebra.algebraMap_mem _ r, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_algebraMap 𝔟 b hb g hg r⟩
    · refine ⟨_, Algebra.subset_adjoin ⟨a, ha, rfl⟩, ?_⟩
      rw [map_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_invSelf]; rfl
  | algebraMap a =>
    refine ⟨_, Subalgebra.algebraMap_mem _ (algebraMap A (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b) a), ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_apply]
    show _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (algebraMap A _ a) = _
    rw [IsScalarTower.algebraMap_apply A K (Localization.Away b), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap]
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, rfl⟩ := hx; obtain ⟨d, hd, rfl⟩ := hy
    exact ⟨c + d, add_mem hc hd, RingHom.map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, rfl⟩ := hx; obtain ⟨d, hd, rfl⟩ := hy
    exact ⟨c * d, mul_mem hc hd, map_mul _ _ _⟩

include hspan in
theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_mem (nn : Ideal (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b)) (y : Localization.Away g) (hy : y ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupChart nn g) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg y ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedBlowupChartAlgebra 𝔟 b hb cc g nn := by
  let φ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.blowupChartSubalgebra nn g →+* _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.adjoinedChartAlgebra 𝔟 b hb cc g nn :=
    ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg).comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.blowupChartSubalgebra nn g).val.toRingHom).codRestrict (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.adjoinedChartAlgebra 𝔟 b hb cc g nn)
      (fun x => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_mem_adjoin 𝔟 b hb cc hspan g hg nn x.1 x.2)
  have := IsIntegral.map_of_comp_eq φ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg) (by ext; rfl) (hy : IsIntegral (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.blowupChartSubalgebra nn g) y)
  rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedBlowupChartAlgebra, _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact this

set_option synthInstance.maxHeartbeats 400000 in
include hspan in
theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_surjOn (nn : Ideal (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b)) (x : K) (hx : x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedBlowupChartAlgebra 𝔟 b hb cc g nn) :
    ∃ y ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupChart nn g, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg y = x := by
  classical
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩
  have hx' : IsIntegral (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.adjoinedChartAlgebra 𝔟 b hb cc g nn) x := by
    rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedBlowupChartAlgebra, _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hx; exact hx
  clear hx
  set G := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb g
  have hGX : G ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_mem 𝔟 b hb cc hspan g
  have hS : ∀ s ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.adjoinedChartAlgebra 𝔟 b hb cc g nn, ∃ m : ℕ, G ^ m * s ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
      · refine ⟨1, ?_⟩
        rw [pow_one, mul_comm, mul_assoc, show Ring.inverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (g : Localization.Away b)) * G = 1
          from Ring.inverse_mul_cancel _ hg, mul_one]
        exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_mem 𝔟 b hb cc hspan a
    | algebraMap a => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ a⟩
    | add x y _ _ hx hy =>
      obtain ⟨m₁, h₁⟩ := hx; obtain ⟨m₂, h₂⟩ := hy
      refine ⟨m₁ + m₂, ?_⟩
      have : G ^ (m₁ + m₂) * (x + y) = G ^ m₂ * (G ^ m₁ * x) + G ^ m₁ * (G ^ m₂ * y) := by ring
      rw [this]; exact add_mem (mul_mem (pow_mem hGX _) h₁) (mul_mem (pow_mem hGX _) h₂)
    | mul x y _ _ hx hy =>
      obtain ⟨m₁, h₁⟩ := hx; obtain ⟨m₂, h₂⟩ := hy
      refine ⟨m₁ + m₂, ?_⟩
      have : G ^ (m₁ + m₂) * (x * y) = (G ^ m₁ * x) * (G ^ m₂ * y) := by ring
      rw [this]; exact mul_mem h₁ h₂
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.exists_pow_mul_mem_of_isIntegral (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.adjoinedChartAlgebra 𝔟 b hb cc g nn) (_root_.Desingularization.FunctorialResolution.ChainConstruction.isIntegrallyClosedSubalgebra_integralClosure _) G hGX hS hx'
  obtain ⟨r, hr⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.mem_range_chartEmbedding_of_mem 𝔟 b hb cc hspan hM
  set y := IsLocalization.mk' (Localization.Away g) r (⟨g ^ M, Submonoid.pow_mem _ (Submonoid.mem_powers g) M⟩ : Submonoid.powers g)
  have hy : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg y = x := by
    have e := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg) (IsLocalization.mk'_spec (Localization.Away g) r ⟨g ^ M, Submonoid.pow_mem _ (Submonoid.mem_powers g) M⟩)
    rw [map_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_algebraMap, hr, map_pow, mul_comm] at e
    exact (hg.pow M).mul_left_cancel e
  refine ⟨y, ?_, hy⟩
  obtain ⟨p, hpm, hp⟩ := hx'
  set f : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.blowupChartSubalgebra nn g →+* K := (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg).comp (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.blowupChartSubalgebra nn g) (Localization.Away g))
  have hl : p.map (algebraMap (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.adjoinedChartAlgebra 𝔟 b hb cc g nn) K) ∈ lifts f := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    obtain ⟨c, hc, e⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.exists_preimage_of_mem_adjoinedChartAlgebra 𝔟 b hb cc hspan g hg nn _ (p.coeff i).2
    exact ⟨⟨c, hc⟩, e⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl (hpm.map _)
  have hint : IsIntegral (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.blowupChartSubalgebra nn g) y := by
    refine ⟨q, hqm, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_injective 𝔟 b hb g hg ?_⟩
    rw [map_zero, hom_eval₂, hy]
    have : eval₂ f x q = eval x (q.map f) := (eval_map f x).symm
    rw [show (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions 𝔟 b hb g hg).comp (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.blowupChartSubalgebra nn g) (Localization.Away g)) = f from rfl, this, hq, eval_map]
    exact hp
  exact (Subalgebra.mem_restrictScalars _).2 ((mem_integralClosure_iff _ _).2 hint)

end

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.ChartLocalizations
