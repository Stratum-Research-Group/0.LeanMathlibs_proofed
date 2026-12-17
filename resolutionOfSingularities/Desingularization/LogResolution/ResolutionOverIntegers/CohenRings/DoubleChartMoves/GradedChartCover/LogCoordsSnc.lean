import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.PrimeElementIn
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity   Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart 

universe u

section
variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (X : Fin n → R) (xs : Finset (Fin n))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.le_of_pow_dvd_prod_pow_mul_unit (hp : ∀ i ∈ xs, Prime (X i)) (hnd : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ¬ X i ∣ X j)
    (b : Fin n → ℕ) (hb : ∀ i ∉ xs, b i = 0) (w' : R) (hw' : IsUnit w') {i : Fin n} (hi : i ∈ xs) {k : ℕ}
    (h : X i ^ k ∣ (∏ j, X j ^ b j) * w') : k ≤ b i := by
  classical
  have hP := hp i hi
  rw [← Finset.mul_prod_erase Finset.univ (fun j => X j ^ b j) (Finset.mem_univ i), mul_assoc] at h
  have hM : ¬ X i ∣ (∏ j ∈ Finset.univ.erase i, X j ^ b j) * w' := by
    intro hd
    rcases hP.dvd_or_dvd hd with hd | hd
    · obtain ⟨j, hj, hdj⟩ := (hP.dvd_finsetProd_iff _).1 hd
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      by_cases hjx : j ∈ xs
      · exact hnd i hi j hjx hji.symm (hP.dvd_of_dvd_pow hdj)
      · rw [hb j hjx, pow_zero] at hdj
        exact hP.not_isUnit (isUnit_of_dvd_one hdj)
    · exact hP.not_isUnit (isUnit_of_dvd_unit hd hw')
  have h2 := hP.pow_dvd_of_dvd_mul_right _ hM h
  exact (pow_dvd_pow_iff hP.ne_zero hP.not_isUnit).1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.eq_of_prod_pow_mul_unit_eq (hp : ∀ i ∈ xs, Prime (X i)) (hnd : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ¬ X i ∣ X j)
    (a b : Fin n → ℕ) (ha : ∀ i ∉ xs, a i = 0) (hb : ∀ i ∉ xs, b i = 0) (w w' : R) (hw : IsUnit w)
    (hw' : IsUnit w') (h : (∏ j, X j ^ a j) * w = (∏ j, X j ^ b j) * w') : a = b := by
  funext i
  by_cases hi : i ∈ xs
  · apply le_antisymm
    · apply le_of_pow_dvd_prod_pow_mul_unit X xs hp hnd b hb w' hw' hi
      rw [← h]
      exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun j => X j ^ a j) (Finset.mem_univ i)) w
    · apply le_of_pow_dvd_prod_pow_mul_unit X xs hp hnd a ha w hw hi
      rw [h]
      exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun j => X j ^ b j) (Finset.mem_univ i)) w'
  · rw [ha i hi, hb i hi]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.prime_of_isPrimeElementIn {R : Subalgebra k K} {y : K} (hP : IsPrimeElementIn R y) (hU : ¬ IsUnitIn R y) :
    Prime (⟨y, hP.1⟩ : R) := by
  refine ⟨fun h => hP.2.1 (congrArg Subtype.val h), fun h => hU ?_, ?_⟩
  · obtain ⟨b, hb⟩ := h.exists_right_inv
    have hb' : y * (b : K) = 1 := congrArg Subtype.val hb
    exact ⟨hP.1, hP.2.1, by rw [inv_eq_of_mul_eq_one_right hb']; exact b.2⟩
  · rintro a b ⟨c, hc⟩
    have hc' : (a : K) * b = c * y := by
      have := congrArg Subtype.val hc
      simp only [Subalgebra.coe_mul] at this
      rw [this, mul_comm]
    rcases hP.2.2 a a.2 b b.2 ⟨c, c.2, hc'⟩ with ⟨d, hd, e⟩ | ⟨d, hd, e⟩
    · exact Or.inl ⟨⟨d, hd⟩, Subtype.ext (by simp only [Subalgebra.coe_mul]; rw [e, mul_comm])⟩
    · exact Or.inr ⟨⟨d, hd⟩, Subtype.ext (by simp only [Subalgebra.coe_mul]; rw [e, mul_comm])⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.isUnit_of_isUnitIn {R : Subalgebra k K} {w : K} (hw : IsUnitIn R w) : IsUnit (⟨w, hw.1⟩ : R) :=
  ⟨⟨⟨w, hw.1⟩, ⟨w⁻¹, hw.2.2⟩, Subtype.ext (mul_inv_cancel₀ hw.2.1), Subtype.ext (inv_mul_cancel₀ hw.2.1)⟩, rfl⟩

variable {p : ℕ} [Fact p.Prime] {π : IdealSheaf k K} {U : PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.boundaryMonoid_eq_prod_pow_unique (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {q : Ideal c.A} (hq : q.IsPrime)
    (hxq : ∀ i ∈ c.C.xs, c.xA i ∈ q) :
    (∀ m ∈ boundaryMonoid π (localizationAt c.A q), ∃ (a : Fin c.n → ℕ) (w : K), (∀ i ∉ c.C.xs, a i = 0) ∧ IsUnitIn (localizationAt c.A q) w ∧
      m = (∏ i, ((c.xA i : c.A) : K) ^ a i) * w) ∧
    (∀ (a b : Fin c.n → ℕ) (w w' : K), (∀ i ∉ c.C.xs, a i = 0) → (∀ i ∉ c.C.xs, b i = 0) →
      IsUnitIn (localizationAt c.A q) w → IsUnitIn (localizationAt c.A q) w' → (∏ i, ((c.xA i : c.A) : K) ^ a i) * w =
        (∏ i, ((c.xA i : c.A) : K) ^ b i) * w' → a = b) := by
  classical
  set R := localizationAt c.A q with hRdef
  set x : Fin c.n → K := fun i => ((c.xA i : c.A) : K) with hx
  have hR : R ∈ spec c.A := ⟨q, hq, rfl⟩
  have hxA : ∀ i, x i ∈ R := fun i => le_localizationAt c.A q (c.xA i).2
  have hαxs : ∀ i, c.C.α i ≠ 0 → i ∈ c.C.xs := fun i h => by
    by_contra h'; exact h (c.C.α_zero i h')
  have hnU : ∀ i ∈ c.C.xs, ¬ IsUnitIn R (x i) := fun i hi h => ((isUnitIn_localizationAt_iff hq _).1 h) (hxq i hi)
  have hpr : ∀ i ∈ c.C.xs, IsPrimeElementIn R (x i) := by
    intro i hi
    exact isPrimeElementIn_coordinate hK c hq hi (hxq i hi)
  refine ⟨?_, ?_⟩
  · intro m hm
    obtain ⟨hmR, hm0, hmπ⟩ := hm
    have hg : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) = ∏ i, x i ^ c.C.α i := by
      simp [hx]
    have hgπ : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈ π R := by
      rw [c.pi R hR]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨-, N, hN⟩ := hmπ hgπ
    have hN' : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ^ N ∈ Submodule.span R ({m} : Set K) := hN
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hN'
    let L₀ : List (Fin c.n) := (List.finRange c.n).flatMap (fun i => List.replicate (c.C.α i * N) i)
    have hL₀ : (L₀.map x).prod = (∏ i, x i ^ c.C.α i) ^ N := by
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      rw [Fin.prod_univ_def]
      simp only [L₀, List.map_flatMap, List.map_replicate]
      have key : ∀ l : List (Fin c.n), (l.flatMap fun a => List.replicate (c.C.α a * N) (x a)).prod =
          (l.map fun a => x a ^ (c.C.α a * N)).prod := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih, List.prod_replicate]
      exact key _
    have hαL₀ : ∀ i ∈ L₀, c.C.α i ≠ 0 := by
      intro i hi
      obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hi
      obtain ⟨hn, rfl⟩ := List.mem_replicate.1 ha
      exact left_ne_zero_of_mul hn
    have e : (r : K) * m = (L₀.map x).prod := by
      rw [hL₀, ← hg, ← hr]; rfl
    obtain ⟨u, hu, L', hL', hmu⟩ := exists_eq_unit_mul_sublist_prod_of_dvd x hxA L₀
      (fun i hi => Or.inr (hpr i (hαxs i (hαL₀ i hi)))) m hmR hm0 r r.2 e
    refine ⟨fun i => L'.count i, u, fun i hi => List.count_eq_zero.2 (fun h => hi (hαxs i (hαL₀ i (hL' i h)))),
      hu, ?_⟩
    rw [hmu, Finset.prod_list_map_count, mul_comm]
    congr 1
    refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    rw [List.count_eq_zero.2 (fun h => hi (List.mem_toFinset.2 h)), pow_zero]
  · intro a b w w' ha hb hw hw' h
    let X : Fin c.n → R := fun i => ⟨x i, hxA i⟩
    have hXp : ∀ i ∈ c.C.xs, Prime (X i) := fun i hi => prime_of_isPrimeElementIn (hpr i hi) (hnU i hi)
    have hnd : ∀ i ∈ c.C.xs, ∀ j ∈ c.C.xs, i ≠ j → ¬ X i ∣ X j := by
      rintro i hi j hj hij ⟨d, hd⟩
      refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.not_exists_coordinate_eq_mul_coordinate_of_ne hK c hq hxq hij hi hj ⟨d, d.2, ?_⟩
      have := congrArg Subtype.val hd
      simp only [Subalgebra.coe_mul, X] at this
      exact this.trans (mul_comm _ _)
    refine eq_of_prod_pow_mul_unit_eq X c.C.xs hXp hnd a b ha hb _ _ (isUnit_of_isUnitIn hw) (isUnit_of_isUnitIn hw') ?_
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, X]
    exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.logCoordsAreSncAt (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LogCoordsAreSncAt Λ p κ red s t φ := by
  intro _ K _ _ _ j F V R D _ _
  obtain ⟨q, hq, hRq⟩ := D.mem
  have hxq : ∀ i ∈ D.c.C.xs, D.c.xA i ∈ q := by
    intro i hi
    by_contra h
    have h1 := isUnitIn_localizationAt_of_not_mem (k := Λ) h
    rw [← hRq] at h1
    exact (D.xsR i hi).2 h1
  have key := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.boundaryMonoid_eq_prod_pow_unique hK D.c hq hxq
  rw [← hRq] at key
  exact key

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
