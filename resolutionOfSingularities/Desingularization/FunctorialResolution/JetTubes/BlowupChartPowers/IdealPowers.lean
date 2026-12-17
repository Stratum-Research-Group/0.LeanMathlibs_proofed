import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.FormalTubes

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}

def blowupChartSubalgebra (A : Subalgebra k K) (I : Ideal A) (j : A) : Subalgebra k K :=
  Algebra.adjoin k ((A : Set K) ∪ {x | ∃ a ∈ I, x = (a : K) / (j : K)})

noncomputable def awayLift {j : A} (hj : (j : K) ≠ 0) : Localization.Away j →+* K :=
  IsLocalization.Away.lift j (g := algebraMap A K) (isUnit_iff_ne_zero.2 hj)

theorem awayLift_algebraMap {j : A} (hj : (j : K) ≠ 0) (a : A) : awayLift hj (algebraMap A _ a) = (a : K) := by
  exact IsLocalization.Away.lift_eq j _ a

theorem awayLift_invSelf {j : A} (hj : (j : K) ≠ 0) :
    awayLift hj (IsLocalization.Away.invSelf (S := Localization.Away j) j) = (j : K)⁻¹ := by
  have h := congrArg (awayLift hj) (IsLocalization.Away.mul_invSelf (S := Localization.Away j) j)
  rw [map_mul, map_one, awayLift_algebraMap] at h
  exact eq_inv_of_mul_eq_one_right h

theorem awayLift_injective {j : A} (hj : (j : K) ≠ 0) : Function.Injective (awayLift hj) := by
  refine (IsLocalization.lift_injective_iff _).2 fun x y => ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (awayLift hj) h
    rw [awayLift_algebraMap, awayLift_algebraMap] at h'
    exact h'
  · exact congrArg _ (Subtype.val_injective h)

theorem awayLift_mem_blowupChartSubalgebra (I : Ideal A) {j : A} (hj : (j : K) ≠ 0) {z : Localization.Away j} (hz : z ∈ blowupChart I j) :
    awayLift hj z ∈ blowupChartSubalgebra A I j := by
  unfold blowupChart at hz
  unfold blowupChartSubalgebra
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [map_mul, awayLift_algebraMap, awayLift_invSelf, ← div_eq_mul_inv]
    exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨a, ha, rfl⟩)
  | algebraMap r =>
    rw [awayLift_algebraMap]
    exact Algebra.subset_adjoin (Set.mem_union_left _ r.2)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hx hy

theorem exists_awayLift_eq_of_mem (I : Ideal A) {j : A} (hj : (j : K) ≠ 0) {x : K} (hx : x ∈ blowupChartSubalgebra A I j) :
    ∃ z ∈ blowupChart I j, awayLift hj z = x := by
  unfold blowupChartSubalgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact ⟨algebraMap A _ ⟨x, hx⟩, Subalgebra.algebraMap_mem _ _, awayLift_algebraMap hj _⟩
    · refine ⟨algebraMap A _ a * IsLocalization.Away.invSelf (S := Localization.Away j) j, ?_, ?_⟩
      · unfold blowupChart
        exact Algebra.subset_adjoin ⟨a, ha, rfl⟩
      · rw [map_mul, awayLift_algebraMap, awayLift_invSelf, div_eq_mul_inv]
  | algebraMap r =>
    exact ⟨algebraMap A _ (algebraMap k A r), Subalgebra.algebraMap_mem _ _, awayLift_algebraMap hj _⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨z + w, Subalgebra.add_mem _ hz hw, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨z * w, Subalgebra.mul_mem _ hz hw, map_mul _ _ _⟩

noncomputable def blowupChartMap (I : Ideal A) {j : A} (hj : (j : K) ≠ 0) : blowupChart I j →+* blowupChartSubalgebra A I j :=
  ((awayLift hj).comp (blowupChart I j).val.toRingHom).codRestrict (blowupChartSubalgebra A I j) (fun z => awayLift_mem_blowupChartSubalgebra I hj z.2)

theorem blowupChartMap_bijective (I : Ideal A) {j : A} (hj : (j : K) ≠ 0) : Function.Bijective (blowupChartMap I hj) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply awayLift_injective hj
    exact congrArg Subtype.val h
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz, rfl⟩ := exists_awayLift_eq_of_mem I hj hx
    exact ⟨⟨z, hz⟩, rfl⟩

noncomputable def blowupChartEquiv (I : Ideal A) {j : A} (hj : (j : K) ≠ 0) : blowupChart I j ≃+* blowupChartSubalgebra A I j :=
  RingEquiv.ofBijective (blowupChartMap I hj) (blowupChartMap_bijective I hj)

end

theorem isRegularLocalRing_of_ringEquiv {R B : Type u} [CommRing R] [CommRing B] (e : R ≃+* B) (Q : Ideal R) [Q.IsPrime]
    (T : Type u) [CommRing T] [Algebra B T] [IsLocalization.AtPrime T (Q.comap (e.symm : B →+* R))]
    [IsRegularLocalRing T] : IsRegularLocalRing (Localization.AtPrime Q) := by
  have hM : Submonoid.map e.symm.toMonoidHom (Q.comap (e.symm : B →+* R)).primeCompl = Q.primeCompl := by
    ext x
    rw [Submonoid.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨e x, ?_, ?_⟩
      · show e x ∉ Q.comap (e.symm : B →+* R)
        rw [Ideal.mem_comap]
        simpa using hx
      · simp
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv T (Localization.AtPrime Q) e.symm hM)

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}

def idealOfSet (A : Subalgebra k K) (G : Set K) : Ideal A := Ideal.span {a : A | (a : K) ∈ G}

theorem map_idealOfSet {G : Set K} (hG : G ⊆ A) :
    Submodule.map (Algebra.ofId A K).toLinearMap (idealOfSet A G : Submodule A A) = Submodule.span A G := by
  unfold idealOfSet
  show Submodule.map _ (Submodule.span A _) = _
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    exact ⟨⟨x, hG hx⟩, hx, rfl⟩

theorem mem_span_pow_iff {G : Set K} (hG : G ⊆ A) (n : ℕ) (z : K) :
    z ∈ Submodule.span A G ^ n ↔ ∃ y ∈ idealOfSet A G ^ n, (y : K) = z := by
  rw [← map_idealOfSet hG, ← Submodule.map_pow, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, h⟩

theorem span_pow_subset {G : Set K} (hG : G ⊆ A) (n : ℕ) : ((Submodule.span A G ^ n : Submodule A K) : Set K) ⊆ A := by
  intro z hz
  obtain ⟨y, -, rfl⟩ := (mem_span_pow_iff hG n z).1 hz
  exact y.2

theorem mem_integralClosure_idealOfSet_pow_iff {G : Set K} (hG : G ⊆ A) (d : ℕ) (x : A) :
    x ∈ Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (idealOfSet A G ^ d) ↔
      (x : K) ∈ _root_.Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A G ^ d : Submodule A K) : Set K) := by
  rw [Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureIdeal_iff]
  unfold Desingularization.FunctorialResolution.IntegralClosurePowers.IsIntegralOverIdeal
  unfold Desingularization.LogRegularModels.integralClosureIdeal
  rw [Set.mem_ofPred_eq, Submodule.span_eq]
  have hpow : ∀ i, (Submodule.span A G ^ d) ^ i = Submodule.span A G ^ (d * i) :=
    fun i => (pow_mul _ _ _).symm
  constructor
  · rintro ⟨n, c, hc, h⟩
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h
      · exact hn
    refine ⟨n, fun i => (c i : K), hn, fun i => ?_, ?_⟩
    · rw [hpow, mem_span_pow_iff hG]
      exact ⟨c i, by rw [pow_mul]; exact hc i, rfl⟩
    · have h' := congrArg (Subtype.val : A → K) h
      push_cast at h'
      exact h'
  · rintro ⟨n, c, -, hc, h⟩
    have hc' : ∀ i, ∃ y ∈ idealOfSet A G ^ (d * i), (y : K) = c i :=
      fun i => (mem_span_pow_iff hG _ _).1 (by rw [← hpow]; exact hc i)
    choose y hy hyc using hc'
    refine ⟨n, y, fun i => by rw [← pow_mul]; exact hy i, ?_⟩
    apply Subtype.val_injective
    push_cast
    simp only [hyc]
    exact h

end

end Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers
