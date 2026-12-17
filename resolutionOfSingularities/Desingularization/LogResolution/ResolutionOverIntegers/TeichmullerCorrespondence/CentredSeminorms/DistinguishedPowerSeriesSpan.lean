import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerSpanMembership
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPowerSeries NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem mem_span_distinguishedPowerSeries_of_algebraMap_mul_mem (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ d : O) (h f : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1) (hd : d ≠ 0)
    (hf : algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p d) * f ∈ Ideal.span {distinguishedPowerSeries π₀ h}) :
    f ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have key : ∀ N : ℕ, ∀ d : O, d ≠ 0 → V.v π₀ ^ (p ^ N) ≤ V.v d → ∀ f,
      algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p d) * f ∈ Ideal.span {distinguishedPowerSeries π₀ h} →
      f ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
    intro N
    induction N with
    | zero => intro d hd hle f hf; exact gaussQuotTeichmullerTorsionFree V n π₀ d h f hπ hd (by simpa using hle) hf
    | succ N ih =>
      intro d hd hle f hf
      have hep : ((frobeniusEquiv O p).symm d) ^ p = d := frobeniusEquiv_symm_pow_p O p d
      set e := (frobeniusEquiv O p).symm d
      have he0 : e ≠ 0 := by
        intro h0; apply hd; rw [← hep, h0, zero_pow hp0]
      have hle' : V.v π₀ ^ (p ^ N) ≤ V.v e := by
        have : (V.v π₀ ^ (p ^ N)) ^ p ≤ V.v e ^ p :=
          calc (V.v π₀ ^ (p ^ N)) ^ p = V.v π₀ ^ (p ^ (N + 1)) := by rw [← pow_mul, pow_succ]
            _ ≤ V.v d := hle
            _ = V.v e ^ p := by rw [← hep, map_pow]
        exact le_of_pow_le_pow_left₀ hp0 (by positivity) this
      have hk : ∀ k : ℕ, ∀ f, algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
          (WittVector.teichmuller p e) ^ k * f ∈ Ideal.span {distinguishedPowerSeries π₀ h} →
          f ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
        intro k
        induction k with
        | zero => intro f hf; simpa using hf
        | succ k ihk =>
          intro f hf
          exact ih e he0 hle' f (ihk _ (by rw [← mul_assoc, ← pow_succ]; exact hf))
      apply hk p f
      have e1 : algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
          (WittVector.teichmuller p e) ^ p =
          algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
          (WittVector.teichmuller p d) := by
        rw [← map_pow, ← map_pow, hep]
      rw [e1]; exact hf
  have hvd : 0 < V.v d := pos_iff_ne_zero.2 (fun h0 => hd (V.eq_zero _ h0))
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hvd hπ
  have hNp : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  exact key N d hd ((pow_le_pow_of_le_one (by positivity) (V.le_one _) hNp).trans hN.le) f hf

theorem iSup_mem_eq_of_forall_le {ι : Type*} (T : Finset ι) (g : ι → ℝ≥0) (f₀ : ι) (h0 : f₀ ∈ T) (hle : ∀ f ∈ T, g f ≤ g f₀) :
    (⨆ f ∈ T, (g f : ℝ)) = g f₀ := by
  classical
  have e : ∀ f, (⨆ (_ : f ∈ T), (g f : ℝ)) = if f ∈ T then (g f : ℝ) else 0 := by
    intro f
    split_ifs with hf
    · have : Nonempty (f ∈ T) := ⟨hf⟩; exact ciSup_const
    · have : IsEmpty (f ∈ T) := ⟨hf⟩; exact Real.iSup_of_isEmpty _
  simp_rw [e]
  have : Nonempty ι := ⟨f₀⟩
  have hb : ∀ f, (if f ∈ T then (g f : ℝ) else 0) ≤ g f₀ := by
    intro f; split_ifs with hf
    · exact_mod_cast hle f hf
    · positivity
  apply le_antisymm
  · exact ciSup_le hb
  · refine le_trans (le_of_eq ?_) (le_ciSup (f := fun f => if f ∈ T then (g f : ℝ) else 0) ⟨g f₀, ?_⟩ f₀)
    · simp [h0]
    · rintro y ⟨f, rfl⟩; exact hb f

theorem exists_isUnit_prod_eq_map_prod_mul {ι M B : Type*} [CommMonoid M] [CommMonoid B] (T : M →* B) (s : Finset ι) (x : ι → B)
    (c : ι → M) (hx : ∀ i ∈ s, ∃ w, IsUnit w ∧ x i = T (c i) * w) :
    ∃ w, IsUnit w ∧ ∏ i ∈ s, x i = T (∏ i ∈ s, c i) * w := by
  classical
  revert hx
  refine Finset.induction_on s ?_ ?_
  · intro _; exact ⟨1, isUnit_one, by simp⟩
  · intro a s ha ih hx
    obtain ⟨w, hw, e⟩ := hx a (Finset.mem_insert_self a s)
    obtain ⟨w', hw', e'⟩ := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    refine ⟨w * w', hw.mul hw', ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, e, e', map_mul, mul_mul_mul_comm]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan
