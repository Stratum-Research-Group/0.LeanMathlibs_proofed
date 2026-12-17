import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.StabilityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.MultiplicativeNorm
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] (e : S) (j : S →+* WittVector p O)
    (P : Set (S ⧸ Ideal.span {e})) : Set ℝ :=
  {r | ∃ s : S, Ideal.Quotient.mk _ s ∈ P ∧ r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j e) (j s) : ℝ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.untiltNorm_congr_quotient (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] {e : S} (j : S →+* WittVector p O)
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j e)) {s t : S} (h : Ideal.Quotient.mk (Ideal.span {e}) s = Ideal.Quotient.mk _ t) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j e) (j s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j e) (j t) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ).2.2.2.2.2.2.1
  rw [← map_sub, hc, map_mul]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_nonempty (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] (e : S) (j : S →+* WittVector p O)
    (P : Ideal (S ⧸ Ideal.span {e})) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp e j (P : Set _)).Nonempty :=
  ⟨_, 0, by simp, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_bddAbove (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] (e : S) (j : S →+* WittVector p O)
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j e)) (P : Set (S ⧸ Ideal.span {e})) : BddAbove (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp e j P) :=
  ⟨1, by rintro r ⟨s, -, rfl⟩; exact_mod_cast (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ).2.2.2.2.2.1 _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_nonneg (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] (e : S) (j : S →+* WittVector p O)
    (P : Set (S ⧸ Ideal.span {e})) : ∀ r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp e j P, 0 ≤ r := by
  rintro r ⟨s, -, rfl⟩
  exact NNReal.coe_nonneg _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.sSup_nonneg_of_nonempty {A : Set ℝ} (hA : A.Nonempty) (hb : BddAbove A) (h0 : ∀ r ∈ A, 0 ≤ r) : 0 ≤ sSup A := by
  obtain ⟨a, ha⟩ := hA
  exact (h0 a ha).trans (le_csSup hb ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.sSup_mul_sSup_le {A B : Set ℝ} (c : ℝ) (hA : A.Nonempty) (hB : B.Nonempty) (hAb : BddAbove A) (_hBb : BddAbove B)
    (hA0 : ∀ r ∈ A, 0 ≤ r) (hB0 : ∀ r ∈ B, 0 ≤ r) (h : ∀ a ∈ A, ∀ b ∈ B, a * b ≤ c) : sSup A * sSup B ≤ c := by
  have hc : 0 ≤ c := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact (mul_nonneg (hA0 a ha) (hB0 b hb)).trans (h a ha b hb)
  have step : ∀ b ∈ B, sSup A * b ≤ c := by
    intro b hb
    rcases (hB0 b hb).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact hc
    · have : sSup A ≤ c / b := csSup_le hA fun a ha => (le_div_iff₀ hpos).mpr (h a ha b hb)
      exact (le_div_iff₀ hpos).mp this
  rcases (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.sSup_nonneg_of_nonempty hA hAb hA0).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact hc
  · have : sSup B ≤ c / sSup A := csSup_le hB fun b hb => by
      rw [le_div_iff₀ hpos, mul_comm]; exact step b hb
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.untiltNorm_le_of_mem_mul (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] (e : S) (j : S →+* WittVector p O)
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j e)) (A B : Ideal (S ⧸ Ideal.span {e})) {x : S ⧸ Ideal.span {e}} (hx : x ∈ A * B) :
    ∀ s : S, Ideal.Quotient.mk _ s = x →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j e) (j s) : ℝ) ≤ sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp e j (A : Set _)) * sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp e j (B : Set _)) := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  have hA0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.sSup_nonneg_of_nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_nonempty Vp e j A) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_bddAbove Vp e j hξ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_nonneg Vp e j _)
  refine Submodule.mul_induction_on (C := fun x => ∀ s : S, Ideal.Quotient.mk _ s = x →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j e) (j s) : ℝ) ≤ sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp e j (A : Set _)) * sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp e j (B : Set _))) hx ?_ ?_
  · intro m hm n hn s hs
    obtain ⟨sa, rfl⟩ := Ideal.Quotient.mk_surjective m
    obtain ⟨sb, rfl⟩ := Ideal.Quotient.mk_surjective n
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.untiltNorm_congr_quotient Vp j hξ (t := sa * sb) (by rw [hs, map_mul]), map_mul, hN.2.1, NNReal.coe_mul]
    exact mul_le_mul (le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_bddAbove Vp e j hξ _) ⟨sa, hm, rfl⟩)
      (le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_bddAbove Vp e j hξ _) ⟨sb, hn, rfl⟩) (NNReal.coe_nonneg _) hA0
  · intro x y hx hy s hs
    obtain ⟨sx, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨sy, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.untiltNorm_congr_quotient Vp j hξ (t := sx + sy) (by rw [hs, map_add])]
    have h := hN.2.2.1 (j sx) (j sy)
    rw [← map_add] at h
    refine (NNReal.coe_le_coe.mpr h).trans ?_
    rw [NNReal.coe_max]
    exact max_le (hx sx rfl) (hy sy rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.sSup_normSet_mul (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] (e : S) (j : S →+* WittVector p O)
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j e)) (A B : Ideal (S ⧸ Ideal.span {e})) :
    sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp e j ((A * B : Ideal _) : Set _)) =
      sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp e j (A : Set _)) * sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp e j (B : Set _)) := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  apply le_antisymm
  · refine csSup_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_nonempty Vp e j _) ?_
    rintro r ⟨s, hs, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.untiltNorm_le_of_mem_mul Vp e j hξ A B hs s rfl
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.sSup_mul_sSup_le _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_nonempty Vp e j A) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_nonempty Vp e j B) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_bddAbove Vp e j hξ _)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_bddAbove Vp e j hξ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_nonneg Vp e j _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_nonneg Vp e j _) ?_
    rintro a ⟨sa, ha, rfl⟩ b ⟨sb, hb, rfl⟩
    refine le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet_bddAbove Vp e j hξ _) ⟨sa * sb, ?_, ?_⟩
    · rw [map_mul]; exact Ideal.mul_mem_mul ha hb
    · rw [map_mul, hN.2.1, NNReal.coe_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.idealOfSpec_eq_map {R : Type u} [CommRing R] (X : (Spec (CommRingCat.of R)).IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec X = (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (X.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R)) : Set R) := by
  have hs : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom := fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom y, by simp⟩
  ext y
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Ideal.mem_map_of_mem _ hx
  · intro h
    exact (Ideal.mem_map_iff_of_surjective _ hs).mp h

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untiltIdealNorm_multiplicative (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.UntiltIdealNormMultiplicative.{u} p := by
  intro V Ka Kb I2 hI O _ _ _ Vp _ _ χ j hj
  have hI2 : I2 = Ka * Kb := Scheme.IdealSheafData.ext (funext fun W => hI W)
  subst hI2
  have e : ∀ J : V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J = sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.normSet Vp (χ.C.equation p) j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c))) :=
    fun _ => rfl
  rw [e, e, e, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.idealOfSpec_eq_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.idealOfSpec_eq_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.idealOfSpec_eq_map]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  erw [Ideal.map_mul]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.sSup_normSet_mul Vp (χ.C.equation p) j hj.2 _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.MultiplicativeNorm
